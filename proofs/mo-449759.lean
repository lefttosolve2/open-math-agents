import OMAStatements.S_mo_449759

namespace OMA.P_mo_449759
open OMA.S_mo_449759
private theorem addP_assoc (a b c : Pos) : addP (addP a b) c = addP a (addP b c) := by simp only [addP]; apply Prod.ext <;> omega
private theorem addP_zero (a : Pos) : addP a (0, 0) = a := by simp only [addP]; apply Prod.ext <;> omega
private theorem zero_addP (a : Pos) : addP (0, 0) a = a := by simp only [addP]; apply Prod.ext <;> omega
private theorem addP_negP (a : Pos) : addP a (negP a) = (0, 0) := by simp only [addP, negP]; apply Prod.ext <;> omega
private theorem negP_addP (a : Pos) : addP (negP a) a = (0, 0) := by simp only [addP, negP]; apply Prod.ext <;> omega
private theorem shift_zero {Ori : Type} (c : Pos → Option Ori) : shift c (0, 0) = c := by
  funext p; simp only [shift, subP]; congr 1; apply Prod.ext <;> omega
private theorem shift_shift {Ori : Type} (c : Pos → Option Ori) (v w : Pos) :
    shift (shift c v) w = shift c (addP v w) := by
  funext p; simp only [shift, subP, addP]; congr 1; apply Prod.ext <;> omega
private theorem shift_merge {Ori : Type} (c₁ c₂ : Pos → Option Ori) (w : Pos) :
    shift (merge c₁ c₂) w = merge (shift c₁ w) (shift c₂ w) := rfl
private theorem merge_self {Ori : Type} (c : Pos → Option Ori) : merge c c = c := by
  funext p; simp only [merge]; cases c p <;> rfl
private theorem merge_assoc {Ori : Type} (c₁ c₂ c₃ : Pos → Option Ori) :
    merge (merge c₁ c₂) c₃ = merge c₁ (merge c₂ c₃) := by
  funext p; simp only [merge]; cases c₁ p <;> rfl
private theorem agree_of_occurs {Ori : Type} {T : Pos → Ori} {g : Pos} {c₁ c₂ : Pos → Option Ori}
    (h₁ : OccursAt T g c₁) (h₂ : OccursAt T g c₂) :
    ∀ p o₁ o₂, c₁ p = some o₁ → c₂ p = some o₂ → o₁ = o₂ :=
  fun p o₁ o₂ hp₁ hp₂ => (h₁ p o₁ hp₁).symm.trans (h₂ p o₂ hp₂)
private theorem merge_comm_of_agree {Ori : Type} {c₁ c₂ : Pos → Option Ori}
    (h : ∀ p o₁ o₂, c₁ p = some o₁ → c₂ p = some o₂ → o₁ = o₂) : merge c₁ c₂ = merge c₂ c₁ := by
  funext p; simp only [merge]
  cases hc1 : c₁ p with
  | none => cases c₂ p <;> rfl
  | some o₁ => cases hc2 : c₂ p with | none => rfl | some o₂ => exact congrArg some (h p o₁ o₂ hc1 hc2)
private theorem occursAt_shift_iff {Ori : Type} {T : Pos → Ori} {g w : Pos} {c : Pos → Option Ori} :
    OccursAt T g (shift c w) ↔ OccursAt T (addP g w) c := by
  constructor
  · intro h p o hp
    have hpos : addP (addP g w) p = addP g (addP p w) := by simp only [addP]; apply Prod.ext <;> omega
    have hsub : subP (addP p w) w = p := by simp only [subP, addP]; apply Prod.ext <;> omega
    rw [hpos]; exact h (addP p w) o (by simp only [shift, hsub]; exact hp)
  · intro h p o hp
    have hpos : addP g p = addP (addP g w) (subP p w) := by simp only [addP, subP]; apply Prod.ext <;> omega
    rw [hpos]; exact h (subP p w) o hp
private theorem occursAt_merge_iff {Ori : Type} {T : Pos → Ori} {g : Pos} {c₁ c₂ : Pos → Option Ori}
    (hagree : ∀ p o₁ o₂, c₁ p = some o₁ → c₂ p = some o₂ → o₁ = o₂) :
    OccursAt T g (merge c₁ c₂) ↔ OccursAt T g c₁ ∧ OccursAt T g c₂ := by
  constructor
  · intro h
    refine ⟨fun p o hp => h p o (by simp [merge, hp]), fun p o hp => ?_⟩
    cases hc1 : c₁ p with
    | none => exact h p o (by simp [merge, hc1, hp])
    | some o₁ => rw [← hagree p o₁ o hc1 hp]; exact h p o₁ (by simp [merge, hc1])
  · intro ⟨h₁, h₂⟩ p o hp; simp only [merge] at hp
    cases hc1 : c₁ p with
    | some o₁ => rw [hc1] at hp; cases hp; exact h₁ p o hc1
    | none => rw [hc1] at hp; exact h₂ p o hp
private theorem sg_some_eq {Ori : Type} {T : Pos → Ori}
    {v₁ v₂ : Pos} {c₁ c₂ : Pos → Option Ori} {h₁ : ValidDPP T v₁ c₁} {h₂ : ValidDPP T v₂ c₂}
    (hv : v₁ = v₂) (hc : c₁ = c₂) :
    (some ⟨(v₁, c₁), h₁⟩ : TilingSG T) = some ⟨(v₂, c₂), h₂⟩ := by subst hv; subst hc; rfl
private theorem sgMul_assoc {Ori : Type} (T : Pos → Ori) (x y z : TilingSG T) :
    sgMul T (sgMul T x y) z = sgMul T x (sgMul T y z) := by
  cases x with | none => rfl | some ex =>
  cases y with | none => rfl | some ey =>
  cases z with | none => cases sgMul T (some ex) (some ey) <;> rfl | some ez =>
  obtain ⟨⟨v₁, c₁⟩, h₁⟩ := ex; obtain ⟨⟨v₂, c₂⟩, h₂⟩ := ey; obtain ⟨⟨v₃, c₃⟩, h₃⟩ := ez
  simp only [sgMul]
  by_cases h12 : ∃ g, OccursAt T g (shift c₁ v₂) ∧ OccursAt T g c₂ <;>
  by_cases h23 : ∃ g, OccursAt T g (shift c₂ v₃) ∧ OccursAt T g c₃
  · rw [dif_pos h12, dif_pos h23]; dsimp only
    obtain ⟨g12, hg12a, hg12b⟩ := h12; obtain ⟨g23, hg23a, hg23b⟩ := h23
    have h12ag := agree_of_occurs hg12a hg12b; have h23ag := agree_of_occurs hg23a hg23b
    have hshAg : ∀ p o₁ o₂, shift c₁ (addP v₂ v₃) p = some o₁ → shift c₂ v₃ p = some o₂ → o₁ = o₂ :=
      fun p o₁ o₂ hp₁ hp₂ => h12ag (subP p v₃) o₁ o₂ (by rw [← shift_shift] at hp₁; exact hp₁) hp₂
    have hiff : (∃ g, OccursAt T g (shift (merge (shift c₁ v₂) c₂) v₃) ∧ OccursAt T g c₃) ↔
        (∃ g, OccursAt T g (shift c₁ (addP v₂ v₃)) ∧ OccursAt T g (merge (shift c₂ v₃) c₃)) := by
      constructor
      · intro ⟨g, hga, hgb⟩
        rw [shift_merge, shift_shift, occursAt_merge_iff hshAg] at hga
        exact ⟨g, hga.1, (occursAt_merge_iff h23ag).mpr ⟨hga.2, hgb⟩⟩
      · intro ⟨g, hga, hgb⟩
        obtain ⟨hgb1, hgb2⟩ := (occursAt_merge_iff h23ag).mp hgb
        refine ⟨g, ?_, hgb2⟩; rw [shift_merge, shift_shift, occursAt_merge_iff hshAg]; exact ⟨hga, hgb1⟩
    by_cases hL : ∃ g, OccursAt T g (shift (merge (shift c₁ v₂) c₂) v₃) ∧ OccursAt T g c₃
    · rw [dif_pos hL, dif_pos (hiff.mp hL)]
      exact sg_some_eq (addP_assoc v₁ v₂ v₃) (by rw [shift_merge, shift_shift, merge_assoc])
    · rw [dif_neg hL, dif_neg (fun hR => hL (hiff.mpr hR))]
  · rw [dif_pos h12, dif_neg h23]; dsimp only
    obtain ⟨g12, hg12a, hg12b⟩ := h12; have h12ag := agree_of_occurs hg12a hg12b
    have hshAg : ∀ p o₁ o₂, shift (shift c₁ v₂) v₃ p = some o₁ → shift c₂ v₃ p = some o₂ → o₁ = o₂ :=
      fun p o₁ o₂ hp₁ hp₂ => h12ag (subP p v₃) o₁ o₂ hp₁ hp₂
    rw [dif_neg]; intro ⟨g, hga, hgb⟩
    rw [shift_merge, occursAt_merge_iff hshAg] at hga; exact h23 ⟨g, hga.2, hgb⟩
  · rw [dif_neg h12, dif_pos h23]; dsimp only
    obtain ⟨g23, hg23a, hg23b⟩ := h23; have h23ag := agree_of_occurs hg23a hg23b
    rw [dif_neg]; intro ⟨g, hga, hgb⟩
    obtain ⟨hgb1, _⟩ := (occursAt_merge_iff h23ag).mp hgb
    refine h12 ⟨addP g v₃, ?_, occursAt_shift_iff.mp hgb1⟩
    rw [← shift_shift] at hga; exact occursAt_shift_iff.mp hga
  · rw [dif_neg h12, dif_neg h23]
private theorem sgMul_inv_right {Ori : Type} (T : Pos → Ori) (v : Pos) (c : Pos → Option Ori) (h : ValidDPP T v c) :
    ∃ h' : ValidDPP T (0, 0) (shift c (negP v)),
      sgMul T (some ⟨(v, c), h⟩) (sgInv T (some ⟨(v, c), h⟩)) = some ⟨((0, 0), shift c (negP v)), h'⟩ := by
  have ⟨⟨⟨B, hB⟩, g, hg⟩, _, hv⟩ := h
  have hocc : OccursAt T (addP g v) (shift c (negP v)) := by
    rw [occursAt_shift_iff, addP_assoc, addP_negP, addP_zero]; exact hg
  have hcomp : ∃ g', OccursAt T g' (shift c (negP v)) ∧ OccursAt T g' (shift c (negP v)) := ⟨addP g v, hocc, hocc⟩
  have h0v : (shift c (negP v) (0, 0)).isSome = true := by
    simp only [shift, subP, negP]; rw [show (0 - -v.1, 0 - -v.2) = v by apply Prod.ext <;> omega]; exact hv
  have hval : ValidDPP T (0, 0) (shift c (negP v)) :=
    ⟨⟨⟨B + v.1.natAbs + v.2.natAbs, fun p hp => by have := hB (subP p (negP v)) hp; simp only [subP, negP] at this; omega⟩,
      addP g v, hocc⟩, h0v, h0v⟩
  refine ⟨hval, ?_⟩; simp only [sgInv, sgMul, dif_pos hcomp]; exact sg_some_eq (addP_negP v) (merge_self _)
private theorem sgMul_inv_left {Ori : Type} (T : Pos → Ori) (v : Pos) (c : Pos → Option Ori) (h : ValidDPP T v c) :
    ∃ h' : ValidDPP T (0, 0) c,
      sgMul T (sgInv T (some ⟨(v, c), h⟩)) (some ⟨(v, c), h⟩) = some ⟨((0, 0), c), h'⟩ := by
  have ⟨⟨_, g, hg⟩, h0, _⟩ := h
  have hcomp : ∃ g', OccursAt T g' (shift (shift c (negP v)) v) ∧ OccursAt T g' c := by
    rw [shift_shift, negP_addP, shift_zero]; exact ⟨g, hg, hg⟩
  refine ⟨⟨h.1, h0, h0⟩, ?_⟩
  simp only [sgInv, sgMul, dif_pos hcomp]
  exact sg_some_eq (negP_addP v) (by rw [shift_shift, negP_addP, shift_zero, merge_self])
private theorem sgMul_inv_self {Ori : Type} (T : Pos → Ori) (x : TilingSG T) :
    sgMul T (sgMul T x (sgInv T x)) x = x := by
  cases x with | none => rfl | some ex =>
  obtain ⟨⟨v, c⟩, h⟩ := ex; obtain ⟨_, heq⟩ := sgMul_inv_right T v c h; rw [heq]
  have ⟨⟨_, g, hg⟩, _, _⟩ := h
  have hcomp : ∃ g', OccursAt T g' (shift (shift c (negP v)) v) ∧ OccursAt T g' c := by
    rw [shift_shift, negP_addP, shift_zero]; exact ⟨g, hg, hg⟩
  simp only [sgMul, dif_pos hcomp]
  exact sg_some_eq (zero_addP v) (by rw [shift_shift, negP_addP, shift_zero, merge_self])
private theorem sgInv_mul_self {Ori : Type} (T : Pos → Ori) (x : TilingSG T) :
    sgMul T (sgMul T (sgInv T x) x) (sgInv T x) = sgInv T x := by
  cases x with | none => rfl | some ex =>
  obtain ⟨⟨v, c⟩, h⟩ := ex; obtain ⟨_, heq⟩ := sgMul_inv_left T v c h; rw [heq]
  have ⟨⟨_, g, hg⟩, _, _⟩ := h
  have hocc : OccursAt T (addP g v) (shift c (negP v)) := by
    rw [occursAt_shift_iff, addP_assoc, addP_negP, addP_zero]; exact hg
  have hcomp : ∃ g', OccursAt T g' (shift c (negP v)) ∧ OccursAt T g' (shift c (negP v)) := ⟨addP g v, hocc, hocc⟩
  simp only [sgInv, sgMul, dif_pos hcomp]; exact sg_some_eq (zero_addP (negP v)) (merge_self _)
private theorem idemp_disp_zero {Ori : Type} {T : Pos → Ori} {v : Pos} {c : Pos → Option Ori}
    {h : ValidDPP T v c} (hid : sgMul T (some ⟨(v, c), h⟩) (some ⟨(v, c), h⟩) = some ⟨(v, c), h⟩) : v = (0, 0) := by
  simp only [sgMul] at hid
  by_cases hc : ∃ g, OccursAt T g (shift c v) ∧ OccursAt T g c
  · rw [dif_pos hc] at hid
    have hv : addP v v = v := congrArg (fun p => p.val.1) (Option.some.inj hid)
    simp only [addP] at hv; apply Prod.ext
    · have := congrArg Prod.fst hv; omega
    · have := congrArg Prod.snd hv; omega
  · rw [dif_neg hc] at hid; cases hid
private theorem sg_idemp_comm {Ori : Type} (T : Pos → Ori) (e f : TilingSG T)
    (he : sgMul T e e = e) (hf : sgMul T f f = f) : sgMul T e f = sgMul T f e := by
  cases e with | none => cases f <;> rfl | some ee =>
  cases f with | none => rfl | some ef =>
  obtain ⟨⟨v, c₁⟩, h₁⟩ := ee; obtain ⟨⟨w, c₂⟩, h₂⟩ := ef
  have hv := idemp_disp_zero he; have hw := idemp_disp_zero hf; subst hv; subst hw
  simp only [sgMul]
  by_cases hc : ∃ g, OccursAt T g (shift c₁ (0, 0)) ∧ OccursAt T g c₂
  · obtain ⟨g, hg₁, hg₂⟩ := hc
    have hc' : ∃ g, OccursAt T g (shift c₂ (0, 0)) ∧ OccursAt T g c₁ := by
      rw [shift_zero] at hg₁ ⊢; exact ⟨g, hg₂, hg₁⟩
    rw [dif_pos ⟨g, hg₁, hg₂⟩, dif_pos hc']
    rw [shift_zero] at hg₁
    exact sg_some_eq rfl (by rw [shift_zero, shift_zero]; exact merge_comm_of_agree (agree_of_occurs hg₁ hg₂))
  · rw [dif_neg hc, dif_neg]
    intro ⟨g, hg₂, hg₁⟩; rw [shift_zero] at hg₂; exact hc ⟨g, by rw [shift_zero]; exact hg₁, hg₂⟩
private theorem no_nonzero_period_bounded {Ori : Type} {c : Pos → Option Ori} {v : Pos}
    (hb : IsBounded c) (h0 : (c (0, 0)).isSome = true) (hinv : shift c (negP v) = c) : v = (0, 0) := by
  obtain ⟨B, hB⟩ := hb
  have hstep : ∀ p, c (addP p v) = c p := fun p => by
    have := congrFun hinv p; simp only [shift, subP, negP] at this
    rw [show (p.1 - -v.1, p.2 - -v.2) = addP p v by simp only [addP]; apply Prod.ext <;> omega] at this; exact this
  have hiter : ∀ n : Nat, (c ((n : Int) * v.1, (n : Int) * v.2)).isSome = true := by
    intro n; induction n with
    | zero => simpa using h0
    | succ k ih =>
      have hpos : (((k + 1 : Nat) : Int) * v.1, ((k + 1 : Nat) : Int) * v.2) = addP ((k : Int) * v.1, (k : Int) * v.2) v := by
        simp only [addP]; apply Prod.ext <;> (dsimp only; rw [Int.natCast_succ, Int.add_mul, Int.one_mul])
      rw [hpos, hstep]; exact ih
  have hbnd := hB (((B + 1 : Nat) : Int) * v.1, ((B + 1 : Nat) : Int) * v.2) (hiter (B + 1))
  dsimp only at hbnd
  have hzero : ∀ z : Int, -(B : Int) ≤ ((B + 1 : Nat) : Int) * z → ((B + 1 : Nat) : Int) * z ≤ (B : Int) → z = 0 := by
    intro z hlo hhi; by_contra hne
    have hpos : (1 : Int) ≤ z ∨ z ≤ -1 := by omega
    cases hpos with
    | inl h1 => have := Int.mul_le_mul_of_nonneg_left h1 (show (0 : Int) ≤ ((B + 1 : Nat) : Int) by omega); omega
    | inr h1 => have := Int.mul_le_mul_of_nonneg_left h1 (show (0 : Int) ≤ ((B + 1 : Nat) : Int) by omega); omega
  exact Prod.ext (hzero v.1 hbnd.1 hbnd.2.1) (hzero v.2 hbnd.2.2.1 hbnd.2.2.2)
private theorem sg_combinatorial {Ori : Type} (T : Pos → Ori) (x : TilingSG T)
    (hcomm : sgMul T x (sgInv T x) = sgMul T (sgInv T x) x) : sgMul T x x = x := by
  cases x with | none => rfl | some ex =>
  obtain ⟨⟨v, c⟩, h⟩ := ex
  obtain ⟨_, hR⟩ := sgMul_inv_right T v c h; obtain ⟨_, hL⟩ := sgMul_inv_left T v c h
  rw [hR, hL] at hcomm
  have hv := no_nonzero_period_bounded h.1.1 h.2.1 (congrArg (fun p => p.val.2) (Option.some.inj hcomm))
  subst hv; have ⟨⟨_, g, hg⟩, _, _⟩ := h
  have hcomp : ∃ g', OccursAt T g' (shift c (0, 0)) ∧ OccursAt T g' c := by rw [shift_zero]; exact ⟨g, hg, hg⟩
  simp only [sgMul, dif_pos hcomp]; exact sg_some_eq (addP_zero _) (by rw [shift_zero, merge_self])
private def stripPat {Ori : Type} (T : Pos → Ori) (n : Nat) : Pos → Option Ori :=
  fun p => if 0 ≤ p.1 ∧ p.1 ≤ (n : Int) ∧ p.2 = 0 then some (T p) else none
private theorem sg_infinite {Ori : Type} (T : Pos → Ori) :
    ∃ f : Nat → TilingSG T, ∀ m n, f m = f n → m = n := by
  refine ⟨fun n => some ⟨(((n : Int), 0), stripPat T n), ?_⟩, ?_⟩
  · refine ⟨⟨⟨n, fun p hp => ?_⟩, ⟨(0, 0), fun p o hp => ?_⟩⟩, by simp [stripPat], by simp [stripPat]⟩
    · simp only [stripPat] at hp; split at hp
      · omega
      · cases hp
    · simp only [stripPat] at hp; split at hp
      · cases hp; rw [zero_addP]
      · cases hp
  · intro m n hmn; have hm : (m : Int) = (n : Int) := congrArg (fun p => p.val.1.1) (Option.some.inj hmn); omega
private theorem hat_aperiodic :
    ∀ v : Pos, v ≠ (0, 0) → ∃ g : Pos, hatOriTiling (addP g v) ≠ hatOriTiling g := by
  intro v hv; refine ⟨(0, 0), ?_⟩; rw [zero_addP]; simp only [hatOriTiling, if_neg hv, ↓reduceIte]
  intro heq; have hval : (v.1.natAbs + v.2.natAbs) % 11 + 1 = 0 := congrArg Fin.val heq; omega

end OMA.P_mo_449759

theorem OMA.solution : type_of% @OMA.S_mo_449759.main := by
  open OMA.S_mo_449759 OMA.P_mo_449759 in
  refine ⟨fun T x y z => ⟨sgMul_assoc T x y z, rfl, by cases x <;> rfl, sgMul_inv_self T x, sgInv_mul_self T x⟩,
          fun T e f he hf => sg_idemp_comm T e f he hf,
          fun T x h => sg_combinatorial T x h,
          fun T => sg_infinite T,
          fun T₁ T₂ h v c => ⟨fun ⟨hp, h0, hv⟩ => ⟨(h c).mp hp, h0, hv⟩, fun ⟨hp, h0, hv⟩ => ⟨(h c).mpr hp, h0, hv⟩⟩,
          hat_aperiodic⟩
