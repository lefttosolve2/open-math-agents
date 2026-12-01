import OMAStatements.S_mo_436184
import Mathlib.Algebra.Group.ULift
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_436184

namespace MO436184Disproof

private structure Lamp where
  lamps : Finset ℤ
  pos : ℤ
  deriving DecidableEq

private lemma Lamp.ext_iff {x y : Lamp} : x = y ↔ x.lamps = y.lamps ∧ x.pos = y.pos := by
  cases x; cases y; simp

private def shift (m : ℤ) (L : Finset ℤ) : Finset ℤ :=
  L.image (· + m)

private lemma mem_shift {m k : ℤ} {L : Finset ℤ} : k ∈ shift m L ↔ k - m ∈ L := by
  simp only [shift, Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa using ha
  · intro hk
    exact ⟨k - m, hk, sub_add_cancel k m⟩

private lemma shift_zero (L : Finset ℤ) : shift 0 L = L := by
  ext k
  simp [mem_shift]

private lemma shift_empty (m : ℤ) : shift m ∅ = ∅ := by
  simp [shift]

private lemma shift_singleton (m a : ℤ) : shift m {a} = {a + m} := by
  simp [shift]

private lemma shift_shift (m₁ m₂ : ℤ) (L : Finset ℤ) :
    shift m₁ (shift m₂ L) = shift (m₁ + m₂) L := by
  ext k
  simp only [mem_shift]
  have : k - m₁ - m₂ = k - (m₁ + m₂) := by ring
  rw [this]

private lemma shift_symmDiff (m : ℤ) (L₁ L₂ : Finset ℤ) :
    shift m (symmDiff L₁ L₂) = symmDiff (shift m L₁) (shift m L₂) := by
  ext k
  simp only [mem_shift, Finset.mem_symmDiff]

private lemma symmDiff_empty_left (L : Finset ℤ) : symmDiff ∅ L = L := by
  ext k; simp [Finset.mem_symmDiff]

private lemma symmDiff_empty_right (L : Finset ℤ) : symmDiff L ∅ = L := by
  ext k; simp [Finset.mem_symmDiff]

private instance : Group Lamp where
  one := ⟨∅, 0⟩
  mul x y := ⟨symmDiff x.lamps (shift x.pos y.lamps), x.pos + y.pos⟩
  inv x := ⟨shift (-x.pos) x.lamps, -x.pos⟩
  mul_assoc x y z := by
    rw [Lamp.ext_iff]
    refine ⟨?_, add_assoc x.pos y.pos z.pos⟩
    change symmDiff (symmDiff x.lamps (shift x.pos y.lamps)) (shift (x.pos + y.pos) z.lamps) =
      symmDiff x.lamps (shift x.pos (symmDiff y.lamps (shift y.pos z.lamps)))
    rw [shift_symmDiff, shift_shift, symmDiff_assoc]
  one_mul x := by
    rw [Lamp.ext_iff]
    refine ⟨?_, zero_add x.pos⟩
    change symmDiff ∅ (shift 0 x.lamps) = x.lamps
    rw [shift_zero, symmDiff_empty_left]
  mul_one x := by
    rw [Lamp.ext_iff]
    refine ⟨?_, add_zero x.pos⟩
    change symmDiff x.lamps (shift x.pos ∅) = x.lamps
    rw [shift_empty, symmDiff_empty_right]
  inv_mul_cancel x := by
    rw [Lamp.ext_iff]
    refine ⟨?_, neg_add_cancel x.pos⟩
    change symmDiff (shift (-x.pos) x.lamps) (shift (-x.pos) x.lamps) = ∅
    rw [symmDiff_self, Finset.bot_eq_empty]

private instance : Infinite Lamp :=
  Infinite.of_injective (fun n : ℤ => (⟨∅, n⟩ : Lamp)) (fun _ _ h => (Lamp.ext_iff.mp h).2)

private abbrev ULamp.{u} : Type u := ULift.{u} Lamp

private def mkU.{u} (L : Finset ℤ) (m : ℤ) : ULamp.{u} := ULift.up ⟨L, m⟩

@[simp] private lemma mkU_lamps.{u} (L : Finset ℤ) (m : ℤ) : (mkU.{u} L m).down.lamps = L := rfl
@[simp] private lemma mkU_pos.{u} (L : Finset ℤ) (m : ℤ) : (mkU.{u} L m).down.pos = m := rfl

private lemma mkU_inj.{u} {L₁ L₂ : Finset ℤ} {m₁ m₂ : ℤ}
    (h : mkU.{u} L₁ m₁ = mkU.{u} L₂ m₂) : L₁ = L₂ ∧ m₁ = m₂ := by
  have h' : (⟨L₁, m₁⟩ : Lamp) = ⟨L₂, m₂⟩ := ULift.up.inj h
  exact Lamp.ext_iff.mp h'

private def genS.{u} : ULamp.{u} := mkU {0} 0
private def genT.{u} : ULamp.{u} := mkU ∅ 1
private def genSet.{u} : Finset ULamp.{u} := {genS, genT}

private lemma mul_genS.{u} (L : Finset ℤ) (m : ℤ) :
    mkU.{u} L m * genS = mkU (symmDiff L {m}) m := by
  apply ULift.ext
  rw [Lamp.ext_iff]
  refine ⟨?_, add_zero m⟩
  change symmDiff L (shift m {0}) = symmDiff L {m}
  rw [shift_singleton, zero_add]

private lemma mul_genT.{u} (L : Finset ℤ) (m : ℤ) :
    mkU.{u} L m * genT = mkU L (m + 1) := by
  apply ULift.ext
  rw [Lamp.ext_iff]
  refine ⟨?_, rfl⟩
  change symmDiff L (shift m ∅) = L
  rw [shift_empty, symmDiff_empty_right]

private lemma genS_sq.{u} : (genS.{u} : ULamp.{u}) * genS = 1 := by
  change mkU.{u} {0} 0 * genS = 1
  rw [mul_genS, symmDiff_self, Finset.bot_eq_empty]
  rfl

private lemma genT_inv.{u} : (genT.{u} : ULamp.{u})⁻¹ = mkU ∅ (-1) := by
  apply ULift.ext
  rw [Lamp.ext_iff]
  refine ⟨?_, rfl⟩
  change shift (-1) ∅ = ∅
  exact shift_empty (-1)

private lemma mul_genT_inv.{u} (L : Finset ℤ) (m : ℤ) :
    mkU.{u} L m * genT⁻¹ = mkU L (m - 1) := by
  rw [genT_inv]
  apply ULift.ext
  rw [Lamp.ext_iff]
  refine ⟨?_, (sub_eq_add_neg m 1).symm⟩
  change symmDiff L (shift m ∅) = L
  rw [shift_empty, symmDiff_empty_right]

private lemma genT_zpow.{u} (m : ℤ) : (genT.{u} : ULamp.{u}) ^ m = mkU ∅ m := by
  induction m using Int.induction_on with
  | zero => rfl
  | succ n ih =>
    rw [zpow_add, zpow_one, ih, mul_genT]
  | pred n ih =>
    rw [zpow_sub, zpow_one, ih, mul_genT_inv]

private lemma closure_genSet_eq_top.{u} :
    Subgroup.closure (genSet.{u} : Set ULamp.{u}) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hS : genS.{u} ∈ Subgroup.closure (genSet.{u} : Set ULamp.{u}) :=
    Subgroup.subset_closure (by simp [genSet])
  have hT : genT.{u} ∈ Subgroup.closure (genSet.{u} : Set ULamp.{u}) :=
    Subgroup.subset_closure (by simp [genSet])
  have hpos : ∀ m : ℤ, mkU.{u} ∅ m ∈ Subgroup.closure (genSet.{u} : Set ULamp.{u}) := fun m => by
    rw [← genT_zpow m]
    exact Subgroup.zpow_mem _ hT m
  have hsing : ∀ k : ℤ, mkU.{u} {k} 0 ∈ Subgroup.closure (genSet.{u} : Set ULamp.{u}) := fun k => by
    have h1 : mkU.{u} ∅ k * genS * mkU ∅ (-k) = mkU {k} 0 := by
      rw [mul_genS]
      apply ULift.ext
      rw [Lamp.ext_iff]
      refine ⟨?_, add_neg_cancel k⟩
      change symmDiff (symmDiff ∅ {k}) (shift k ∅) = {k}
      rw [shift_empty, symmDiff_empty_left, symmDiff_empty_right]
    rw [← h1]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (hpos k) hS) (hpos (-k))
  have hlamps : ∀ L : Finset ℤ, mkU.{u} L 0 ∈ Subgroup.closure (genSet.{u} : Set ULamp.{u}) := by
    intro L
    induction L using Finset.induction_on with
    | empty =>
      exact Subgroup.one_mem _
    | insert a s ha ih =>
      have hmul : mkU.{u} {a} 0 * mkU s 0 = mkU (insert a s) 0 := by
        apply ULift.ext
        rw [Lamp.ext_iff]
        refine ⟨?_, add_zero 0⟩
        change symmDiff {a} (shift 0 s) = insert a s
        rw [shift_zero]
        ext z
        simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
        constructor
        · rintro (⟨rfl, _⟩ | ⟨hz, _⟩)
          · exact Or.inl rfl
          · exact Or.inr hz
        · rintro (rfl | hz)
          · exact Or.inl ⟨rfl, ha⟩
          · exact Or.inr ⟨hz, fun h => ha (h ▸ hz)⟩
      rw [← hmul]
      exact Subgroup.mul_mem _ (hsing a) ih
  have hx : x = mkU.{u} x.down.lamps 0 * mkU ∅ x.down.pos := by
    apply ULift.ext
    rw [Lamp.ext_iff]
    refine ⟨?_, (zero_add x.down.pos).symm⟩
    change x.down.lamps = symmDiff x.down.lamps (shift 0 ∅)
    rw [shift_empty, symmDiff_empty_right]
  rw [hx]
  exact Subgroup.mul_mem _ (hlamps x.down.lamps) (hpos x.down.pos)

private lemma adj_iff.{u} {x y : ULamp.{u}} :
    (cayley genSet.{u}).Adj x y ↔
      y = x * genS ∨ y = x * genT ∨ y = x * genT⁻¹ := by
  simp only [cayley, SimpleGraph.fromRel_adj, genSet, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨_, (⟨g, rfl | rfl, rfl⟩ | ⟨g, rfl | rfl, h⟩)⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · left
      calc y = y * (genS * genS) := by rw [genS_sq, mul_one]
        _ = (y * genS) * genS := by rw [mul_assoc]
        _ = x * genS := by rw [h]
    · right; right
      calc y = (y * genT) * genT⁻¹ := by rw [mul_inv_cancel_right]
        _ = x * genT⁻¹ := by rw [h]
  · rintro (rfl | rfl | rfl)
    · refine ⟨?_, Or.inl ⟨genS, Or.inl rfl, rfl⟩⟩
      intro h
      have h1 : x = mkU x.down.lamps x.down.pos := rfl
      rw [h1, mul_genS] at h
      have h2 := (mkU_inj h).1
      have hmem : x.down.pos ∈ symmDiff x.down.lamps {x.down.pos} ↔ x.down.pos ∉ x.down.lamps := by
        simp [Finset.mem_symmDiff]
      have heq : x.down.pos ∈ x.down.lamps ↔ x.down.pos ∈ symmDiff x.down.lamps {x.down.pos} := by
        rw [← h2]
      tauto
    · refine ⟨?_, Or.inl ⟨genT, Or.inr rfl, rfl⟩⟩
      intro h
      have h1 : x = mkU x.down.lamps x.down.pos := rfl
      rw [h1, mul_genT] at h
      have h2 := (mkU_inj h).2
      omega
    · refine ⟨?_, Or.inr ⟨genT, Or.inr rfl, by rw [inv_mul_cancel_right]⟩⟩
      intro h
      have h1 : x = mkU x.down.lamps x.down.pos := rfl
      rw [h1, mul_genT_inv] at h
      have h2 := (mkU_inj h).2
      omega

private lemma adj_flip.{u} (L : Finset ℤ) (m : ℤ) :
    (cayley genSet.{u}).Adj (mkU L m) (mkU (symmDiff L {m}) m) :=
  adj_iff.mpr (Or.inl (mul_genS L m).symm)

private lemma adj_right.{u} (L : Finset ℤ) (m : ℤ) :
    (cayley genSet.{u}).Adj (mkU L m) (mkU L (m + 1)) :=
  adj_iff.mpr (Or.inr (Or.inl (mul_genT L m).symm))

section CounterexampleFamily

variable (R : ℕ)

private def Nval : ℕ := 2 ^ R

private noncomputable def boxI : Finset ℤ := Finset.Ico (0 : ℤ) (Nval R : ℤ)

private lemma card_boxI : (boxI R).card = Nval R := by
  simp [boxI]

private lemma mem_boxI {k : ℤ} : k ∈ boxI R ↔ 0 ≤ k ∧ k < (Nval R : ℤ) := by
  simp [boxI]

private noncomputable def Fset.{u} : Finset ULamp.{u} :=
  ((boxI R).powerset ×ˢ boxI R).image (fun p => mkU p.1 p.2)

private lemma mem_Fset.{u} {x : ULamp.{u}} :
    x ∈ Fset.{u} R ↔ x.down.lamps ⊆ boxI R ∧ x.down.pos ∈ boxI R := by
  simp only [Fset, Finset.mem_image, Finset.mem_product, Finset.mem_powerset]
  constructor
  · rintro ⟨⟨L, m⟩, ⟨hL, hm⟩, rfl⟩
    exact ⟨hL, hm⟩
  · rintro ⟨hL, hm⟩
    exact ⟨⟨x.down.lamps, x.down.pos⟩, ⟨hL, hm⟩, rfl⟩

private lemma card_Fset.{u} : (Fset.{u} R).card = 2 ^ Nval R * Nval R := by
  unfold Fset
  rw [Finset.card_image_of_injective]
  · rw [Finset.card_product, Finset.card_powerset, card_boxI]
  · intro p₁ p₂ h
    have ⟨h1, h2⟩ := mkU_inj h
    exact Prod.ext h1 h2

private def HasRun (R : ℕ) (L : Finset ℤ) (m : ℤ) : Prop :=
  ∃ j ∈ Finset.range (R + 1), Finset.Ico (m - (j : ℤ)) (m - (j : ℤ) + (R : ℤ)) ⊆ L

private noncomputable instance (R : ℕ) (L : Finset ℤ) (m : ℤ) : Decidable (HasRun R L m) := by
  unfold HasRun
  infer_instance

private noncomputable def BadSet.{u} : Finset ULamp.{u} :=
  (Fset.{u} R).filter (fun x => HasRun R x.down.lamps x.down.pos)

private noncomputable def Aset.{u} : Finset ULamp.{u} :=
  Fset.{u} R \ BadSet.{u} R

private lemma mem_Aset.{u} {x : ULamp.{u}} :
    x ∈ Aset.{u} R ↔ x ∈ Fset.{u} R ∧ ¬ HasRun R x.down.lamps x.down.pos := by
  simp only [Aset, BadSet, Finset.mem_sdiff, Finset.mem_filter]
  tauto

private lemma card_BadSet_le.{u} :
    (BadSet.{u} R).card ≤ (R + 1) * 2 ^ Nval R := by
  let piece (m : ℤ) (j : ℕ) : Finset ULamp.{u} :=
    (Fset.{u} R).filter (fun x =>
      x.down.pos = m ∧ Finset.Ico (m - (j : ℤ)) (m - (j : ℤ) + (R : ℤ)) ⊆ x.down.lamps)
  have hsub : BadSet.{u} R ⊆ (boxI R).biUnion (fun m => (Finset.range (R + 1)).biUnion (piece m)) := by
    intro x hx
    simp only [BadSet, Finset.mem_filter] at hx
    rcases hx with ⟨hxF, j, hj, hrun⟩
    have hm : x.down.pos ∈ boxI R := (mem_Fset R).mp hxF |>.2
    simp only [Finset.mem_biUnion, Finset.mem_filter, piece]
    exact ⟨x.down.pos, hm, j, hj, hxF, rfl, hrun⟩
  have hpiece : ∀ m ∈ boxI R, ∀ j ∈ Finset.range (R + 1),
      (piece m j).card ≤ 2 ^ (Nval R - R) := by
    intro m _ j _
    set J : Finset ℤ := Finset.Ico (m - (j : ℤ)) (m - (j : ℤ) + (R : ℤ))
    by_cases hJI : J ⊆ boxI R
    · have hcardJ : J.card = R := by
        simp [J]
      have hcardDiff : (boxI R \ J).card = Nval R - R := by
        rw [Finset.card_sdiff_of_subset hJI, card_boxI, hcardJ]
      calc (piece m j).card
          ≤ ((boxI R \ J).powerset).card := by
            apply Finset.card_le_card_of_injOn (fun x => x.down.lamps \ J)
            · intro x hx
              simp only [Finset.mem_coe, piece, Finset.mem_filter] at hx
              rw [Finset.mem_coe, Finset.mem_powerset]
              exact Finset.sdiff_subset_sdiff ((mem_Fset R).mp hx.1).1 Finset.Subset.rfl
            · intro x hx y hy hxy
              simp only [Finset.mem_coe, piece, Finset.mem_filter] at hx hy
              dsimp only at hxy
              apply ULift.ext
              rw [Lamp.ext_iff]
              refine ⟨?_, hx.2.1.trans hy.2.1.symm⟩
              have hxeq : x.down.lamps = (x.down.lamps \ J) ∪ J :=
                (Finset.sdiff_union_of_subset hx.2.2).symm
              have hyeq : y.down.lamps = (y.down.lamps \ J) ∪ J :=
                (Finset.sdiff_union_of_subset hy.2.2).symm
              rw [hxeq, hyeq, hxy]
        _ = 2 ^ (Nval R - R) := by rw [Finset.card_powerset, hcardDiff]
    · have hempty : piece m j = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        simp only [piece, Finset.mem_filter] at hx
        exact hJI (hx.2.2.trans ((mem_Fset R).mp hx.1).1)
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _
  have h1 : (BadSet.{u} R).card ≤ Nval R * ((R + 1) * 2 ^ (Nval R - R)) := by
    calc (BadSet.{u} R).card
        ≤ ((boxI R).biUnion (fun m => (Finset.range (R + 1)).biUnion (piece m))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ m ∈ boxI R, ((Finset.range (R + 1)).biUnion (piece m)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ m ∈ boxI R, ∑ j ∈ Finset.range (R + 1), (piece m j).card := by
          apply Finset.sum_le_sum
          intro m _
          exact Finset.card_biUnion_le
      _ ≤ ∑ m ∈ boxI R, ∑ _j ∈ Finset.range (R + 1), 2 ^ (Nval R - R) := by
          apply Finset.sum_le_sum
          intro m hm
          apply Finset.sum_le_sum
          intro j hj
          exact hpiece m hm j hj
      _ = Nval R * ((R + 1) * 2 ^ (Nval R - R)) := by
          simp [card_boxI]
  have hR_le_N : R ≤ 2 ^ R := le_of_lt Nat.lt_two_pow_self
  have hpow : Nval R * 2 ^ (Nval R - R) = 2 ^ Nval R := by
    unfold Nval
    rw [← pow_add, Nat.add_sub_of_le hR_le_N]
  calc (BadSet.{u} R).card
      ≤ Nval R * ((R + 1) * 2 ^ (Nval R - R)) := h1
    _ = (R + 1) * (Nval R * 2 ^ (Nval R - R)) := by ring
    _ = (R + 1) * 2 ^ Nval R := by rw [hpow]

private lemma two_mul_succ_le_pow (R : ℕ) (hR : 4 ≤ R) : 2 * (R + 1) ≤ 2 ^ R := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hR
  clear hR
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show k + 1 + 4 = (k + 4) + 1 by omega, pow_succ]
    omega

private lemma card_Aset_ge.{u} (hR : 4 ≤ R) :
    2 ^ R * 2 ^ Nval R ≤ 2 * (Aset.{u} R).card := by
  have hBad_sub : BadSet.{u} R ⊆ Fset.{u} R := Finset.filter_subset _ _
  have hAcard : (Aset.{u} R).card = (Fset.{u} R).card - (BadSet.{u} R).card :=
    Finset.card_sdiff_of_subset hBad_sub
  have hF : (Fset.{u} R).card = 2 ^ Nval R * 2 ^ R := card_Fset R
  have hBad := card_BadSet_le.{u} R
  have h2R := two_mul_succ_le_pow R hR
  have hBad2 : 2 * (BadSet.{u} R).card ≤ 2 ^ R * 2 ^ Nval R := by
    calc 2 * (BadSet.{u} R).card
        ≤ 2 * ((R + 1) * 2 ^ Nval R) := Nat.mul_le_mul_left 2 hBad
      _ = (2 * (R + 1)) * 2 ^ Nval R := by ring
      _ ≤ 2 ^ R * 2 ^ Nval R := Nat.mul_le_mul_right _ h2R
  have hFge : (BadSet.{u} R).card ≤ (Fset.{u} R).card := Finset.card_le_card hBad_sub
  rw [hAcard]
  have hFcomm : (Fset.{u} R).card = 2 ^ R * 2 ^ Nval R := by rw [hF]; ring
  omega

private lemma Aset_nonempty.{u} (hR : 4 ≤ R) : (Aset.{u} R).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hemp
  have h := card_Aset_ge.{u} R hR
  rw [hemp, Finset.card_empty, mul_zero] at h
  have hpos : 0 < 2 ^ R * 2 ^ Nval R := Nat.mul_pos (by positivity) (by positivity)
  omega

private lemma ncard_outerBoundary_le.{u} :
    (outerBoundary (cayley genSet.{u}) (Aset.{u} R)).ncard ≤ (R + 3) * 2 ^ Nval R := by
  let exitLeft : Finset ULamp.{u} := (boxI R).powerset.image (fun L => mkU L (-1))
  let exitRight : Finset ULamp.{u} := (boxI R).powerset.image (fun L => mkU L (Nval R : ℤ))
  have hsub : outerBoundary (cayley genSet.{u}) (Aset.{u} R) ⊆
      ((BadSet.{u} R ∪ exitLeft ∪ exitRight : Finset ULamp.{u}) : Set ULamp.{u}) := by
    intro y hy
    rcases hy with ⟨hyA, x, hxA, hadj⟩
    have hxF : x ∈ Fset.{u} R := (mem_Aset R).mp hxA |>.1
    have ⟨hxL, hxm⟩ := (mem_Fset R).mp hxF
    have hxm_bounds := (mem_boxI R).mp hxm
    have hx_eq : x = mkU x.down.lamps x.down.pos := rfl
    rcases adj_iff.mp hadj with rfl | rfl | rfl
    · have hyF : x * genS ∈ Fset.{u} R := by
        rw [hx_eq, mul_genS, mem_Fset]
        simp only [mkU_lamps, mkU_pos]
        refine ⟨?_, hxm⟩
        intro k hk
        rw [Finset.mem_symmDiff] at hk
        rcases hk with ⟨hk1, _⟩ | ⟨hk2, _⟩
        · exact hxL hk1
        · rw [Finset.mem_singleton] at hk2
          exact hk2 ▸ hxm
      have hyB : x * genS ∈ BadSet.{u} R := by
        by_contra hnb
        exact hyA (Finset.mem_sdiff.mpr ⟨hyF, hnb⟩)
      exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_left _ hyB))
    · rw [hx_eq, mul_genT] at hyA ⊢
      by_cases hlt : x.down.pos + 1 < (Nval R : ℤ)
      · have hyF : mkU.{u} x.down.lamps (x.down.pos + 1) ∈ Fset.{u} R := by
          rw [mem_Fset]
          simp only [mkU_lamps, mkU_pos]
          exact ⟨hxL, (mem_boxI R).mpr ⟨by omega, hlt⟩⟩
        have hyB : mkU.{u} x.down.lamps (x.down.pos + 1) ∈ BadSet.{u} R := by
          by_contra hnb
          exact hyA (Finset.mem_sdiff.mpr ⟨hyF, hnb⟩)
        exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_left _ hyB))
      · have heq : x.down.pos + 1 = (Nval R : ℤ) := by omega
        rw [heq]
        have hyR : mkU.{u} x.down.lamps (Nval R : ℤ) ∈ exitRight :=
          Finset.mem_image.mpr ⟨x.down.lamps, Finset.mem_powerset.mpr hxL, rfl⟩
        exact Finset.mem_coe.mpr (Finset.mem_union_right _ hyR)
    · rw [hx_eq, mul_genT_inv] at hyA ⊢
      by_cases hge : 0 ≤ x.down.pos - 1
      · have hyF : mkU.{u} x.down.lamps (x.down.pos - 1) ∈ Fset.{u} R := by
          rw [mem_Fset]
          simp only [mkU_lamps, mkU_pos]
          exact ⟨hxL, (mem_boxI R).mpr ⟨hge, by omega⟩⟩
        have hyB : mkU.{u} x.down.lamps (x.down.pos - 1) ∈ BadSet.{u} R := by
          by_contra hnb
          exact hyA (Finset.mem_sdiff.mpr ⟨hyF, hnb⟩)
        exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_left _ hyB))
      · have heq : x.down.pos - 1 = -1 := by omega
        rw [heq]
        have hyL : mkU.{u} x.down.lamps (-1) ∈ exitLeft :=
          Finset.mem_image.mpr ⟨x.down.lamps, Finset.mem_powerset.mpr hxL, rfl⟩
        exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_right _ hyL))
  have hcardL : exitLeft.card ≤ 2 ^ Nval R := by
    calc exitLeft.card ≤ (boxI R).powerset.card := Finset.card_image_le
      _ = 2 ^ Nval R := by rw [Finset.card_powerset, card_boxI]
  have hcardR : exitRight.card ≤ 2 ^ Nval R := by
    calc exitRight.card ≤ (boxI R).powerset.card := Finset.card_image_le
      _ = 2 ^ Nval R := by rw [Finset.card_powerset, card_boxI]
  calc (outerBoundary (cayley genSet.{u}) (Aset.{u} R)).ncard
      ≤ ((BadSet.{u} R ∪ exitLeft ∪ exitRight : Finset ULamp.{u}) : Set ULamp.{u}).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (BadSet.{u} R ∪ exitLeft ∪ exitRight).card := Set.ncard_coe_finset _
    _ ≤ (BadSet.{u} R ∪ exitLeft).card + exitRight.card := Finset.card_union_le _ _
    _ ≤ (BadSet.{u} R).card + exitLeft.card + exitRight.card :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ (R + 1) * 2 ^ Nval R + 2 ^ Nval R + 2 ^ Nval R := by
        have := card_BadSet_le.{u} R
        omega
    _ = (R + 3) * 2 ^ Nval R := by ring

private lemma walk_turn_on_interval.{u} (L : Finset ℤ) (m : ℤ) (k : ℕ) :
    ∃ p : (cayley genSet.{u}).Walk (mkU L m) (mkU (L ∪ Finset.Ico m (m + (k : ℤ))) (m + (k : ℤ))),
      p.length ≤ 2 * k := by
  induction k generalizing L m with
  | zero =>
    have h1 : L ∪ Finset.Ico m (m + (0 : ℕ)) = L := by simp
    have h2 : m + ((0 : ℕ) : ℤ) = m := by simp
    rw [h1, h2]
    exact ⟨SimpleGraph.Walk.nil, by simp⟩
  | succ k ih =>
    let L1 : Finset ℤ := L ∪ {m}
    have hstep1 : ∃ p1 : (cayley genSet.{u}).Walk (mkU L m) (mkU L1 (m + 1)), p1.length ≤ 2 := by
      by_cases hm : m ∈ L
      · have hL1 : L1 = L := by
          ext z; simp [L1, hm]
        rw [hL1]
        exact ⟨SimpleGraph.Walk.cons (adj_right L m) SimpleGraph.Walk.nil, by simp⟩
      · have hL1 : symmDiff L {m} = L1 := by
          ext z
          simp only [L1, Finset.mem_symmDiff, Finset.mem_union, Finset.mem_singleton]
          constructor
          · rintro (⟨hz, _⟩ | ⟨rfl, _⟩)
            · exact Or.inl hz
            · exact Or.inr rfl
          · rintro (hz | rfl)
            · exact Or.inl ⟨hz, fun h => hm (h ▸ hz)⟩
            · exact Or.inr ⟨rfl, hm⟩
        have h1 : (cayley genSet.{u}).Adj (mkU L m) (mkU L1 m) := by
          rw [← hL1]
          exact adj_flip L m
        exact ⟨SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons (adj_right L1 m) SimpleGraph.Walk.nil),
          by simp⟩
    obtain ⟨p1, hp1⟩ := hstep1
    obtain ⟨p2, hp2⟩ := ih L1 (m + 1)
    have hEqL : L1 ∪ Finset.Ico (m + 1) (m + 1 + (k : ℤ)) =
        L ∪ Finset.Ico m (m + ((k + 1 : ℕ) : ℤ)) := by
      ext z
      simp only [L1, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]
      push_cast
      by_cases hL : z ∈ L
      · simp [hL]
      · simp [hL]; omega
    have hEqm : m + 1 + (k : ℤ) = m + ((k + 1 : ℕ) : ℤ) := by push_cast; ring
    have htarget : mkU.{u} (L1 ∪ Finset.Ico (m + 1) (m + 1 + (k : ℤ))) (m + 1 + (k : ℤ)) =
        mkU (L ∪ Finset.Ico m (m + ((k + 1 : ℕ) : ℤ))) (m + ((k + 1 : ℕ) : ℤ)) := by
      rw [hEqL, hEqm]
    refine ⟨p1.append (p2.copy rfl htarget), ?_⟩
    rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_copy]
    omega

private lemma inradius_Aset_le.{u} (hR : 4 ≤ R) :
    inradius (cayley genSet.{u}) (Aset.{u} R) ≤ 2 * R := by
  unfold inradius
  apply csSup_le
  · obtain ⟨v, hv⟩ := Aset_nonempty.{u} R hR
    exact ⟨0, v, hv, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  · rintro r ⟨v, hvA, hball⟩
    by_contra hgt
    have hr : 2 * R < r := Nat.lt_of_not_ge hgt
    obtain ⟨p, hp⟩ := walk_turn_on_interval.{u} v.down.lamps v.down.pos R
    let w : ULamp.{u} := mkU (v.down.lamps ∪ Finset.Ico v.down.pos (v.down.pos + (R : ℤ)))
      (v.down.pos + (R : ℤ))
    have hv_eq : mkU.{u} v.down.lamps v.down.pos = v := rfl
    have hdist : (cayley genSet.{u}).dist v w ≤ 2 * R := by
      calc (cayley genSet.{u}).dist v w
          ≤ (p.copy hv_eq rfl).length := SimpleGraph.dist_le (p.copy hv_eq rfl)
        _ = p.length := SimpleGraph.Walk.length_copy _ _ _
        _ ≤ 2 * R := hp
    have hwA : w ∈ Aset.{u} R := hball w (lt_of_le_of_lt hdist hr)
    have ⟨_, hwno⟩ := (mem_Aset R).mp hwA
    apply hwno
    refine ⟨R, Finset.mem_range.mpr (Nat.lt_succ_self R), ?_⟩
    intro z hz
    simp only [w, mkU_lamps, mkU_pos, Finset.mem_union, Finset.mem_Ico] at hz ⊢
    right
    omega

private lemma reach_right_outside.{u} (L : Finset ℤ) (m : ℤ) (k : ℕ)
    (hout : ∀ j : ℕ, j ≤ k → mkU.{u} L (m + (j : ℤ)) ∉ Aset.{u} R) :
    ((cayley genSet.{u}).induce ((Aset.{u} R : Set ULamp.{u})ᶜ)).Reachable
      ⟨mkU L m, by simpa using hout 0 (Nat.zero_le k)⟩
      ⟨mkU L (m + (k : ℤ)), by simpa using hout k (le_refl k)⟩ := by
  induction k with
  | zero =>
    have h : (⟨mkU.{u} L (m + ((0 : ℕ) : ℤ)), by simpa using hout 0 (le_refl 0)⟩ :
        (((Aset.{u} R : Set ULamp.{u})ᶜ : Set ULamp.{u}))) =
        ⟨mkU L m, by simpa using hout 0 (Nat.zero_le 0)⟩ := by
      apply Subtype.ext
      simp
    rw [h]
  | succ k ih =>
    have ih' := ih (fun j hj => hout j (le_trans hj (Nat.le_succ k)))
    have hstep : ((cayley genSet.{u}).induce ((Aset.{u} R : Set ULamp.{u})ᶜ)).Adj
        ⟨mkU L (m + (k : ℤ)), by simpa using hout k (Nat.le_succ k)⟩
        ⟨mkU L (m + ((k + 1 : ℕ) : ℤ)), by simpa using hout (k + 1) (le_refl _)⟩ := by
      change (cayley genSet.{u}).Adj (mkU L (m + (k : ℤ))) (mkU L (m + ((k + 1 : ℕ) : ℤ)))
      rw [show m + ((k + 1 : ℕ) : ℤ) = (m + (k : ℤ)) + 1 by push_cast; ring]
      exact adj_right L (m + (k : ℤ))
    exact ih'.trans hstep.reachable

private lemma infinite_complement_Aset.{u} (hR : 4 ≤ R) :
    InfiniteComplementComponents (cayley genSet.{u}) (Aset.{u} R) := by
  set G := cayley genSet.{u}
  set out : Set ULamp.{u} := (Aset.{u} R : Set ULamp.{u})ᶜ
  set H := G.induce out
  have hnotA_of_ge : ∀ (L : Finset ℤ) (m : ℤ), (Nval R : ℤ) ≤ m → mkU.{u} L m ∉ Aset.{u} R := by
    intro L m hm hA
    have hF := ((mem_Aset R).mp hA).1
    have hbox := ((mem_Fset R).mp hF).2
    have hlt := ((mem_boxI R).mp hbox).2
    simp only [mkU_pos] at hlt
    omega
  have hnotA_of_not_sub : ∀ (L : Finset ℤ) (m : ℤ), ¬ (L ⊆ boxI R) → mkU.{u} L m ∉ Aset.{u} R := by
    intro L m hns hA
    have hsub := ((mem_Fset R).mp ((mem_Aset R).mp hA).1).1
    exact hns hsub
  have htail_inf : ∀ u : out, (Nval R : ℤ) ≤ u.1.down.pos →
      Set.Infinite {w : out | H.Reachable u w} := by
    intro u hu
    let f : ℕ → out := fun j =>
      ⟨mkU u.1.down.lamps (u.1.down.pos + (j : ℤ)),
        hnotA_of_ge u.1.down.lamps _ (by omega)⟩
    apply Set.infinite_of_injective_forall_mem (f := f)
    · intro j₁ j₂ h
      dsimp only [f] at h
      have h1 : u.1.down.pos + (j₁ : ℤ) = u.1.down.pos + (j₂ : ℤ) :=
        (mkU_inj (Subtype.mk.inj h)).2
      omega
    · intro j
      have hreach := reach_right_outside.{u} R u.1.down.lamps u.1.down.pos j
        (fun i _ => hnotA_of_ge u.1.down.lamps _ (by omega))
      exact hreach
  have hreach_of_not_sub : ∀ (L : Finset ℤ) (m : ℤ) (hns : ¬ (L ⊆ boxI R)),
      ∃ u : out, (Nval R : ℤ) ≤ u.1.down.pos ∧
        H.Reachable ⟨mkU L m, hnotA_of_not_sub L m hns⟩ u := by
    intro L m hns
    by_cases hge : (Nval R : ℤ) ≤ m
    · exact ⟨⟨mkU L m, hnotA_of_not_sub L m hns⟩, by simpa using hge, SimpleGraph.Reachable.refl _⟩
    · set d : ℕ := ((Nval R : ℤ) - m).toNat
      have hd : m + (d : ℤ) = (Nval R : ℤ) := by omega
      refine ⟨⟨mkU L (m + (d : ℤ)), hnotA_of_not_sub L _ hns⟩, by simp [hd], ?_⟩
      exact reach_right_outside.{u} R L m d (fun _ _ => hnotA_of_not_sub L _ hns)
  have hreach_bad : ∀ (d : ℕ) (L : Finset ℤ) (m a : ℤ),
      L ⊆ boxI R → 0 ≤ m → m < (Nval R : ℤ) →
      a ≤ m → m ≤ a + (R : ℤ) → Finset.Ico a (a + (R : ℤ)) ⊆ L →
      ((Nval R : ℤ) - (a + (R : ℤ))).toNat = d →
      ∃ (hv : mkU.{u} L m ∈ out) (u : out), (Nval R : ℤ) ≤ u.1.down.pos ∧
        H.Reachable ⟨mkU L m, hv⟩ u := by
    intro d
    induction d with
    | zero =>
      intro L m a hL hm0 hmN ham hmaR hIco hd0
      have haR_le : a + (R : ℤ) ≤ (Nval R : ℤ) := by
        have hlast : a + (R : ℤ) - 1 ∈ L := hIco (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
        have := ((mem_boxI R).mp (hL hlast)).2
        omega
      have haRN : a + (R : ℤ) = (Nval R : ℤ) := by omega
      set steps : ℕ := ((Nval R : ℤ) - m).toNat
      have hsteps : m + (steps : ℤ) = (Nval R : ℤ) := by omega
      have hout_step : ∀ j : ℕ, j ≤ steps → mkU.{u} L (m + (j : ℤ)) ∉ Aset.{u} R := by
        intro j hj
        by_cases hlt : m + (j : ℤ) < (Nval R : ℤ)
        · intro hA
          apply ((mem_Aset R).mp hA).2
          refine ⟨((m + (j : ℤ)) - a).toNat, Finset.mem_range.mpr (by omega), ?_⟩
          simp only [mkU_lamps, mkU_pos]
          have hsub : m + (j : ℤ) - (((m + (j : ℤ) - a).toNat : ℕ) : ℤ) = a := by omega
          rw [hsub]
          exact hIco
        · exact hnotA_of_ge L _ (by omega)
      have hv0 : mkU.{u} L m ∈ out := by
        have h0 := hout_step 0 (Nat.zero_le steps)
        simpa [out] using h0
      refine ⟨hv0, ⟨mkU L (m + (steps : ℤ)), hout_step steps (le_refl _)⟩, by simp [hsteps], ?_⟩
      exact reach_right_outside.{u} R L m steps hout_step
    | succ d ih =>
      intro L m a hL hm0 hmN ham hmaR hIco hd
      have ha_pos : 0 ≤ a := by
        have haL : a ∈ L := hIco (Finset.mem_Ico.mpr ⟨le_refl a, by omega⟩)
        exact ((mem_boxI R).mp (hL haL)).1
      have haR_lt : a + (R : ℤ) < (Nval R : ℤ) := by omega
      set steps : ℕ := (a + (R : ℤ) - m).toNat
      have hsteps : m + (steps : ℤ) = a + (R : ℤ) := by omega
      have hout_step : ∀ j : ℕ, j ≤ steps → mkU.{u} L (m + (j : ℤ)) ∉ Aset.{u} R := by
        intro j hj hA
        apply ((mem_Aset R).mp hA).2
        refine ⟨((m + (j : ℤ)) - a).toNat, Finset.mem_range.mpr (by omega), ?_⟩
        simp only [mkU_lamps, mkU_pos]
        have hsub : m + (j : ℤ) - (((m + (j : ℤ) - a).toNat : ℕ) : ℤ) = a := by omega
        rw [hsub]
        exact hIco
      have hwalk1 := reach_right_outside.{u} R L m steps hout_step
      let L' : Finset ℤ := if a + (R : ℤ) ∈ L then L else symmDiff L {a + (R : ℤ)}
      have hL'_sub : L' ⊆ boxI R := by
        dsimp only [L']
        split_ifs with hmem
        · exact hL
        · intro z hz
          rw [Finset.mem_symmDiff] at hz
          rcases hz with ⟨hzL, _⟩ | ⟨hzs, _⟩
          · exact hL hzL
          · rw [Finset.mem_singleton] at hzs
            rw [hzs, mem_boxI]
            omega
      have hL'_Ico_next : Finset.Ico (a + 1) (a + 1 + (R : ℤ)) ⊆ L' := by
        intro z hz
        rw [Finset.mem_Ico] at hz
        dsimp only [L']
        split_ifs with hmem
        · by_cases hzeq : z = a + (R : ℤ)
          · exact hzeq ▸ hmem
          · exact hIco (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
        · rw [Finset.mem_symmDiff]
          by_cases hzeq : z = a + (R : ℤ)
          · right
            exact ⟨Finset.mem_singleton.mpr hzeq, hzeq ▸ hmem⟩
          · left
            exact ⟨hIco (Finset.mem_Ico.mpr ⟨by omega, by omega⟩),
              fun hs => hzeq (Finset.mem_singleton.mp hs)⟩
      obtain ⟨hL'out, u, huN, hwalk3⟩ := ih L' (a + (R : ℤ)) (a + 1) hL'_sub (by omega)
        haR_lt (by omega) (by omega) hL'_Ico_next (by omega)
      have hwalk2 : H.Reachable
          ⟨mkU L (m + (steps : ℤ)), hout_step steps (le_refl _)⟩
          ⟨mkU L' (a + (R : ℤ)), hL'out⟩ := by
        have hmid_eq : (⟨mkU.{u} L (m + (steps : ℤ)), hout_step steps (le_refl _)⟩ : out) =
            ⟨mkU L (a + (R : ℤ)), hsteps ▸ hout_step steps (le_refl _)⟩ := by
          apply Subtype.ext; simp [hsteps]
        rw [hmid_eq]
        dsimp only [L']
        split_ifs with hmem
        · exact SimpleGraph.Reachable.refl _
        · have hadj : H.Adj
              ⟨mkU L (a + (R : ℤ)), hsteps ▸ hout_step steps (le_refl _)⟩
              ⟨mkU (symmDiff L {a + (R : ℤ)}) (a + (R : ℤ)), by simpa [L', hmem] using hL'out⟩ :=
            adj_flip L (a + (R : ℤ))
          exact hadj.reachable
      have hv0 : mkU.{u} L m ∈ out := by
        have h0 := hout_step 0 (Nat.zero_le steps)
        simpa [out] using h0
      exact ⟨hv0, u, huN, (hwalk1.trans hwalk2).trans hwalk3⟩
  intro v
  suffices hrt : ∃ u : out, (Nval R : ℤ) ≤ u.1.down.pos ∧ H.Reachable v u by
    obtain ⟨u, huN, hvu⟩ := hrt
    exact (htail_inf u huN).mono (fun w hw => hvu.trans hw)
  rcases v with ⟨x, hxout⟩
  by_cases hge : (Nval R : ℤ) ≤ x.down.pos
  · exact ⟨⟨x, hxout⟩, hge, SimpleGraph.Reachable.refl _⟩
  · by_cases hL : x.down.lamps ⊆ boxI R
    · by_cases hm0 : 0 ≤ x.down.pos
      · have hxF : x ∈ Fset.{u} R :=
          (mem_Fset R).mpr ⟨hL, (mem_boxI R).mpr ⟨hm0, by omega⟩⟩
        have hxRun : HasRun R x.down.lamps x.down.pos := by
          by_contra hnr
          exact hxout ((mem_Aset R).mpr ⟨hxF, hnr⟩)
        obtain ⟨j, hj, hIco⟩ := hxRun
        have hjle : j ≤ R := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        set a : ℤ := x.down.pos - (j : ℤ)
        obtain ⟨hv', u, huN, hreach⟩ := hreach_bad
          ((Nval R : ℤ) - (a + (R : ℤ))).toNat
          x.down.lamps x.down.pos a hL hm0 (by omega) (by omega) (by omega) hIco rfl
        exact ⟨u, huN, hreach⟩
      · have hnot_sub : ¬ (symmDiff x.down.lamps {x.down.pos} ⊆ boxI R) := by
          intro hsub
          have hm_notin : x.down.pos ∉ x.down.lamps := fun hmL => by
            have := (mem_boxI R).mp (hL hmL)
            omega
          have hm_in : x.down.pos ∈ symmDiff x.down.lamps {x.down.pos} :=
            Finset.mem_symmDiff.mpr (Or.inr ⟨Finset.mem_singleton_self _, hm_notin⟩)
          have := (mem_boxI R).mp (hsub hm_in)
          omega
        obtain ⟨u, huN, hreach2⟩ := hreach_of_not_sub
          (symmDiff x.down.lamps {x.down.pos}) x.down.pos hnot_sub
        have hadj : H.Adj ⟨x, hxout⟩
            ⟨mkU (symmDiff x.down.lamps {x.down.pos}) x.down.pos,
              hnotA_of_not_sub _ _ hnot_sub⟩ :=
          adj_flip x.down.lamps x.down.pos
        exact ⟨u, huN, hadj.reachable.trans hreach2⟩
    · exact hreach_of_not_sub x.down.lamps x.down.pos hL

end CounterexampleFamily

private lemma sq_le_two_pow (t : ℕ) (ht : 4 ≤ t) : t * t ≤ 2 ^ t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  clear ht
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show k + 1 + 4 = (k + 4) + 1 by omega, pow_succ]
    have h1 : (k + 4 + 1) * (k + 4 + 1) = (k + 4) * (k + 4) + 2 * (k + 4) + 1 := by ring
    have h2 : 2 * (k + 4) + 1 ≤ (k + 4) * (k + 4) := by nlinarith
    omega

private lemma exists_pow_beat (C : ℝ) (m : ℕ) :
    ∃ R : ℕ, 4 ≤ R ∧ C * (R : ℝ) ^ m < (2 : ℝ) ^ R := by
  set B : ℕ := max 4 (m + Nat.ceil C + 2)
  have hB4 : 4 ≤ B := le_max_left _ _
  have hBm : m + 1 ≤ B := by omega
  have hBC : C < (2 : ℝ) ^ B := by
    have h1 : C ≤ (Nat.ceil C : ℝ) := Nat.le_ceil C
    have h2 : (Nat.ceil C : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : Nat.ceil C < B)
    have h3 : (B : ℝ) < (2 : ℝ) ^ B := by exact_mod_cast Nat.lt_two_pow_self
    linarith
  set R : ℕ := 2 ^ B
  have hR4 : 4 ≤ R := by
    have h1 : 2 ^ 4 ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) hB4
    omega
  have hBB : B * B ≤ R := sq_le_two_pow B hB4
  have hexp : B + B * m ≤ R := by
    have h1 : B + B * m = B * (m + 1) := by ring
    have h2 : B * (m + 1) ≤ B * B := Nat.mul_le_mul_left B hBm
    omega
  refine ⟨R, hR4, ?_⟩
  have hRm : (R : ℝ) ^ m = (2 : ℝ) ^ (B * m) := by
    simp only [R, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (B * m) := by positivity
  calc C * (R : ℝ) ^ m
      = C * (2 : ℝ) ^ (B * m) := by rw [hRm]
    _ < (2 : ℝ) ^ B * (2 : ℝ) ^ (B * m) := mul_lt_mul_of_pos_right hBC hpos
    _ = (2 : ℝ) ^ (B + B * m) := by rw [← pow_add]
    _ ≤ (2 : ℝ) ^ R := pow_le_pow_right₀ (by norm_num) hexp

private lemma disproof_core.{u} :
    ¬ (∀ (Γ : Type u) [Group Γ] [Infinite Γ] (S : Finset Γ),
      Subgroup.closure (S : Set Γ) = ⊤ →
      ∃ K k : ℝ, 0 < K ∧ 0 < k ∧
        ∀ A : Finset Γ, A.Nonempty → InfiniteComplementComponents (cayley S) A →
          (A.card : ℝ) ≤
            K * (inradius (cayley S) A : ℝ) ^ k * ((outerBoundary (cayley S) A).ncard : ℝ)) := by
  intro hmain
  obtain ⟨K, k, hKpos, hkpos, hbound⟩ :=
    hmain ULamp.{u} genSet.{u} closure_genSet_eq_top.{u}
  set m : ℕ := Nat.ceil k + 1
  have hkm : k ≤ (m : ℝ) := by
    have := Nat.le_ceil k
    have : (Nat.ceil k : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Nat.le_succ (Nat.ceil k))
    linarith
  obtain ⟨R, hR4, hbeat⟩ :=
    exists_pow_beat (2 * K * (2 : ℝ) ^ (m + 1)) (m + 1)
  have hA := hbound (Aset.{u} R) (Aset_nonempty.{u} R hR4) (infinite_complement_Aset.{u} R hR4)
  have hcardA : ((2 ^ R * 2 ^ Nval R : ℕ) : ℝ) ≤ 2 * ((Aset.{u} R).card : ℝ) := by
    exact_mod_cast card_Aset_ge.{u} R hR4
  have hbdry : ((outerBoundary (cayley genSet.{u}) (Aset.{u} R)).ncard : ℝ) ≤
      ((R + 3 : ℕ) : ℝ) * (2 : ℝ) ^ Nval R := by
    exact_mod_cast ncard_outerBoundary_le.{u} R
  have hinrad_nat : inradius (cayley genSet.{u}) (Aset.{u} R) ≤ 2 * R :=
    inradius_Aset_le.{u} R hR4
  have hinrad_rpow :
      (inradius (cayley genSet.{u}) (Aset.{u} R) : ℝ) ^ k ≤ (2 * (R : ℝ)) ^ m := by
    have h1 : (inradius (cayley genSet.{u}) (Aset.{u} R) : ℝ) ≤ 2 * (R : ℝ) := by
      exact_mod_cast hinrad_nat
    have h2 : (inradius (cayley genSet.{u}) (Aset.{u} R) : ℝ) ^ k ≤ (2 * (R : ℝ)) ^ k :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) h1 (le_of_lt hkpos)
    have h2R1 : (1 : ℝ) ≤ 2 * (R : ℝ) := by
      have : (4 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR4
      linarith
    have h3 : (2 * (R : ℝ)) ^ k ≤ (2 * (R : ℝ)) ^ (m : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h2R1 hkm
    rw [Real.rpow_natCast] at h3
    exact le_trans h2 h3
  have hR3 : ((R + 3 : ℕ) : ℝ) ≤ 2 * (R : ℝ) := by
    have : (4 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR4
    push_cast
    linarith
  have hpowN_pos : (0 : ℝ) < (2 : ℝ) ^ Nval R := by positivity
  have hprod_le :
      (2 : ℝ) ^ R * (2 : ℝ) ^ Nval R ≤
        (2 * K * (2 : ℝ) ^ (m + 1) * (R : ℝ) ^ (m + 1)) * (2 : ℝ) ^ Nval R := by
    have hcardA' : (2 : ℝ) ^ R * (2 : ℝ) ^ Nval R ≤ 2 * ((Aset.{u} R).card : ℝ) := by
      simpa [Nat.cast_mul, Nat.cast_pow] using hcardA
    have hstep1 : 2 * ((Aset.{u} R).card : ℝ) ≤
        2 * (K * (inradius (cayley genSet.{u}) (Aset.{u} R) : ℝ) ^ k *
          ((outerBoundary (cayley genSet.{u}) (Aset.{u} R)).ncard : ℝ)) := by
      linarith
    have hstep2 :
        K * (inradius (cayley genSet.{u}) (Aset.{u} R) : ℝ) ^ k *
          ((outerBoundary (cayley genSet.{u}) (Aset.{u} R)).ncard : ℝ) ≤
        K * (2 * (R : ℝ)) ^ m * (2 * (R : ℝ) * (2 : ℝ) ^ Nval R) := by
      have hKnn : 0 ≤ K := le_of_lt hKpos
      have hbdry' : ((outerBoundary (cayley genSet.{u}) (Aset.{u} R)).ncard : ℝ) ≤
          2 * (R : ℝ) * (2 : ℝ) ^ Nval R :=
        le_trans hbdry (mul_le_mul_of_nonneg_right hR3 (le_of_lt hpowN_pos))
      have hmul1 : K * (inradius (cayley genSet.{u}) (Aset.{u} R) : ℝ) ^ k ≤
          K * (2 * (R : ℝ)) ^ m :=
        mul_le_mul_of_nonneg_left hinrad_rpow hKnn
      exact mul_le_mul hmul1 hbdry' (Nat.cast_nonneg _) (by positivity)
    have hstep3 :
        2 * (K * (2 * (R : ℝ)) ^ m * (2 * (R : ℝ) * (2 : ℝ) ^ Nval R)) =
        (2 * K * (2 : ℝ) ^ (m + 1) * (R : ℝ) ^ (m + 1)) * (2 : ℝ) ^ Nval R := by
      rw [mul_pow, pow_succ, pow_succ]
      ring
    linarith
  have hfinal : (2 : ℝ) ^ R ≤ 2 * K * (2 : ℝ) ^ (m + 1) * (R : ℝ) ^ (m + 1) :=
    le_of_mul_le_mul_right hprod_le hpowN_pos
  linarith

end MO436184Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_436184.main) :=
  MO436184Disproof.disproof_core
