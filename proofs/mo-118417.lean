import OMAStatements.S_mo_118417
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

namespace OMA_Proof_118417

abbrev V := Fin 4 → ZMod 2
abbrev FanoOp := Fin 7 → Fin 7 → Fin 7

def toFin16 (v : V) : Fin 16 :=
  ⟨(v 0).val + 2 * (v 1).val + 4 * (v 2).val + 8 * (v 3).val, by
    have h0 := (v 0).val_lt
    have h1 := (v 1).val_lt
    have h2 := (v 2).val_lt
    have h3 := (v 3).val_lt
    omega⟩

def xor16 (a b : Fin 16) : Fin 16 :=
  ⟨a.val ^^^ b.val, by
    have ha := a.isLt
    have hb := b.isLt
    have h : a.val ^^^ b.val < 2 ^ 4 := Nat.xor_lt_two_pow (by omega) (by omega)
    omega⟩

lemma toFin16_inj : Function.Injective toFin16 := by decide

lemma toFin16_zero : toFin16 0 = 0 := by decide

lemma toFin16_add (u v : V) : toFin16 (u + v) = xor16 (toFin16 u) (toFin16 v) := by
  have hbit : ∀ a b : ZMod 2, (a + b).val = a.val ^^^ b.val := by decide
  have h0 := hbit (u 0) (v 0)
  have h1 := hbit (u 1) (v 1)
  have h2 := hbit (u 2) (v 2)
  have h3 := hbit (u 3) (v 3)
  ext
  simp only [toFin16, xor16, Pi.add_apply, h0, h1, h2, h3]
  have u0 := (u 0).val_lt; have v0 := (v 0).val_lt
  have u1 := (u 1).val_lt; have v1 := (v 1).val_lt
  have u2 := (u 2).val_lt; have v2 := (v 2).val_lt
  have u3 := (u 3).val_lt; have v3 := (v 3).val_lt
  revert u0 v0 u1 v1 u2 v2 u3 v3
  generalize (u 0).val = a0; generalize (v 0).val = b0
  generalize (u 1).val = a1; generalize (v 1).val = b1
  generalize (u 2).val = a2; generalize (v 2).val = b2
  generalize (u 3).val = a3; generalize (v 3).val = b3
  intros
  interval_cases a0 <;> interval_cases b0 <;> interval_cases a1 <;> interval_cases b1 <;>
    interval_cases a2 <;> interval_cases b2 <;> interval_cases a3 <;> interval_cases b3 <;> rfl

def fanoTab (i : Fin 16) : FanoOp :=
  match i.val with
  | 1 => ![![0, 4, 5, 6, 1, 2, 3], ![4, 1, 6, 5, 0, 3, 2], ![5, 6, 2, 4, 3, 0, 1], ![6, 5, 4, 3, 2, 1, 0], ![1, 0, 3, 2, 4, 6, 5], ![2, 3, 0, 1, 6, 5, 4], ![3, 2, 1, 0, 5, 4, 6]]
  | 2 => ![![0, 6, 5, 4, 3, 2, 1], ![6, 1, 3, 2, 5, 4, 0], ![5, 3, 2, 1, 6, 0, 4], ![4, 2, 1, 3, 0, 6, 5], ![3, 5, 6, 0, 4, 1, 2], ![2, 4, 0, 6, 1, 5, 3], ![1, 0, 4, 5, 2, 3, 6]]
  | 3 => ![![0, 3, 5, 1, 6, 2, 4], ![3, 1, 4, 0, 2, 6, 5], ![5, 4, 2, 6, 1, 0, 3], ![1, 0, 6, 3, 5, 4, 2], ![6, 2, 1, 5, 4, 3, 0], ![2, 6, 0, 4, 3, 5, 1], ![4, 5, 3, 2, 0, 1, 6]]
  | 4 => ![![0, 2, 1, 5, 6, 3, 4], ![2, 1, 0, 6, 5, 4, 3], ![1, 0, 2, 4, 3, 6, 5], ![5, 6, 4, 3, 2, 0, 1], ![6, 5, 3, 2, 4, 1, 0], ![3, 4, 6, 0, 1, 5, 2], ![4, 3, 5, 1, 0, 2, 6]]
  | 5 => ![![0, 3, 6, 1, 5, 4, 2], ![3, 1, 5, 0, 6, 2, 4], ![6, 5, 2, 4, 3, 1, 0], ![1, 0, 4, 3, 2, 6, 5], ![5, 6, 3, 2, 4, 0, 1], ![4, 2, 1, 6, 0, 5, 3], ![2, 4, 0, 5, 1, 3, 6]]
  | 6 => ![![0, 3, 4, 1, 2, 6, 5], ![3, 1, 6, 0, 5, 4, 2], ![4, 6, 2, 5, 0, 3, 1], ![1, 0, 5, 3, 6, 2, 4], ![2, 5, 0, 6, 4, 1, 3], ![6, 4, 3, 2, 1, 5, 0], ![5, 2, 1, 4, 3, 0, 6]]
  | 7 => ![![0, 5, 3, 2, 6, 1, 4], ![5, 1, 6, 4, 3, 0, 2], ![3, 6, 2, 0, 5, 4, 1], ![2, 4, 0, 3, 1, 6, 5], ![6, 3, 5, 1, 4, 2, 0], ![1, 0, 4, 6, 2, 5, 3], ![4, 2, 1, 5, 0, 3, 6]]
  | 8 => ![![0, 2, 1, 6, 5, 4, 3], ![2, 1, 0, 4, 3, 6, 5], ![1, 0, 2, 5, 6, 3, 4], ![6, 4, 5, 3, 1, 2, 0], ![5, 3, 6, 1, 4, 0, 2], ![4, 6, 3, 2, 0, 5, 1], ![3, 5, 4, 0, 2, 1, 6]]
  | 9 => ![![0, 5, 4, 6, 2, 1, 3], ![5, 1, 3, 2, 6, 0, 4], ![4, 3, 2, 1, 0, 6, 5], ![6, 2, 1, 3, 5, 4, 0], ![2, 6, 0, 5, 4, 3, 1], ![1, 0, 6, 4, 3, 5, 2], ![3, 4, 5, 0, 1, 2, 6]]
  | 10 => ![![0, 4, 3, 2, 1, 6, 5], ![4, 1, 5, 6, 0, 2, 3], ![3, 5, 2, 0, 6, 1, 4], ![2, 6, 0, 3, 5, 4, 1], ![1, 0, 6, 5, 4, 3, 2], ![6, 2, 1, 4, 3, 5, 0], ![5, 3, 4, 1, 2, 0, 6]]
  | 11 => ![![0, 4, 6, 5, 1, 3, 2], ![4, 1, 3, 2, 0, 6, 5], ![6, 3, 2, 1, 5, 4, 0], ![5, 2, 1, 3, 6, 0, 4], ![1, 0, 5, 6, 4, 2, 3], ![3, 6, 4, 0, 2, 5, 1], ![2, 5, 0, 4, 3, 1, 6]]
  | 12 => ![![0, 2, 1, 4, 3, 6, 5], ![2, 1, 0, 5, 6, 3, 4], ![1, 0, 2, 6, 5, 4, 3], ![4, 5, 6, 3, 0, 1, 2], ![3, 6, 5, 0, 4, 2, 1], ![6, 3, 4, 1, 2, 5, 0], ![5, 4, 3, 2, 1, 0, 6]]
  | 13 => ![![0, 6, 3, 2, 5, 4, 1], ![6, 1, 4, 5, 2, 3, 0], ![3, 4, 2, 0, 1, 6, 5], ![2, 5, 0, 3, 6, 1, 4], ![5, 2, 1, 6, 4, 0, 3], ![4, 3, 6, 1, 0, 5, 2], ![1, 0, 5, 4, 3, 2, 6]]
  | 14 => ![![0, 5, 6, 4, 3, 1, 2], ![5, 1, 4, 6, 2, 0, 3], ![6, 4, 2, 5, 1, 3, 0], ![4, 6, 5, 3, 0, 2, 1], ![3, 2, 1, 0, 4, 6, 5], ![1, 0, 3, 2, 6, 5, 4], ![2, 3, 0, 1, 5, 4, 6]]
  | 15 => ![![0, 6, 4, 5, 2, 3, 1], ![6, 1, 5, 4, 3, 2, 0], ![4, 5, 2, 6, 0, 1, 3], ![5, 4, 6, 3, 1, 0, 2], ![2, 3, 0, 1, 4, 6, 5], ![3, 2, 1, 0, 6, 5, 4], ![1, 0, 3, 2, 5, 4, 6]]
  | _ => fun a _ => a

def fano (v : V) : FanoOp := fanoTab (toFin16 v)

def act (σ : Equiv.Perm (Fin 7)) (op : FanoOp) : FanoOp :=
  fun a b => σ (op (σ⁻¹ a) (σ⁻¹ b))

lemma act_one (op : FanoOp) : act 1 op = op := by
  funext a b; rfl

lemma act_mul (σ τ : Equiv.Perm (Fin 7)) (op : FanoOp) :
    act (σ * τ) op = act σ (act τ op) := by
  funext a b
  simp [act, Equiv.Perm.mul_apply]

lemma act_inj (σ : Equiv.Perm (Fin 7)) : Function.Injective (act σ) := by
  intro op1 op2 h
  have h1 := congrArg (act σ⁻¹) h
  rw [← act_mul, ← act_mul, inv_mul_cancel, act_one, act_one] at h1
  exact h1

lemma fanoTab_inj : Function.Injective fanoTab := by decide

lemma fano_inj : Function.Injective fano :=
  fanoTab_inj.comp toFin16_inj

lemma fanoTab_share_add :
    ∀ u v : Fin 16, u ≠ 0 → v ≠ 0 → u ≠ v →
      ∃ a b : Fin 7, a ≠ b ∧ fanoTab u a b = fanoTab v a b ∧
        fanoTab u a b = fanoTab (xor16 u v) a b := by
  decide

lemma fano_share_add (u v : V) (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) :
    ∃ a b : Fin 7, a ≠ b ∧ fano u a b = fano v a b ∧ fano u a b = fano (u + v) a b := by
  have hu' : toFin16 u ≠ 0 := fun h => hu (toFin16_inj (h.trans toFin16_zero.symm))
  have hv' : toFin16 v ≠ 0 := fun h => hv (toFin16_inj (h.trans toFin16_zero.symm))
  have huv' : toFin16 u ≠ toFin16 v := fun h => huv (toFin16_inj h)
  simpa [fano, toFin16_add] using fanoTab_share_add (toFin16 u) (toFin16 v) hu' hv' huv'

def checkListXor (a b c : Fin 7) : Bool :=
  if a == b then true
  else
    match (List.finRange 16).filter (fun u => u != 0 && fanoTab u a b == c) with
    | [] => true
    | [u1, u2, u3] => u3 == xor16 u1 u2 && u2 == xor16 u1 u3 && u1 == xor16 u2 u3
    | _ => false

lemma listOf_xor : ∀ a b c : Fin 7, checkListXor a b c = true := by decide

lemma xor16_comm (x y : Fin 16) : xor16 x y = xor16 y x := by
  ext; simp [xor16, Nat.xor_comm]

lemma fanoTab_unique_third (u v w : Fin 16) (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (a b : Fin 7) (hab : a ≠ b)
    (h1 : fanoTab u a b = fanoTab v a b) (h2 : fanoTab u a b = fanoTab w a b) :
    w = xor16 u v := by
  set c := fanoTab u a b
  have hmem : ∀ z : Fin 16, z ≠ 0 → fanoTab z a b = c →
      z ∈ (List.finRange 16).filter (fun x => x != 0 && fanoTab x a b == c) := by
    intro z hz hzc
    rw [List.mem_filter]
    refine ⟨List.mem_finRange z, ?_⟩
    simp [hz, hzc]
  have hmu := hmem u hu rfl
  have hmv := hmem v hv h1.symm
  have hmw := hmem w hw h2.symm
  have hl := listOf_xor a b c
  unfold checkListXor at hl
  have hab_b : (a == b) = false := beq_false_of_ne hab
  simp only [hab_b, Bool.false_eq_true, ↓reduceIte] at hl
  generalize hL : (List.finRange 16).filter (fun x => x != 0 && fanoTab x a b == c) = L at hmu hmv hmw hl
  rcases L with _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | _⟩⟩⟩
  · simp at hmu
  · simp at hl
  · simp at hl
  · simp only [Bool.and_eq_true, beq_iff_eq] at hl
    obtain ⟨⟨h3, h2'⟩, h1'⟩ := hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmu hmv hmw
    rcases hmu with rfl | rfl | rfl <;>
    rcases hmv with rfl | rfl | rfl <;>
    rcases hmw with rfl | rfl | rfl <;>
    first | contradiction | exact h3 | exact h2' | exact h1' |
      (rw [xor16_comm]; first | exact h3 | exact h2' | exact h1')
  · simp at hl

lemma fano_unique_third (u v w : V) (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (a b : Fin 7) (hab : a ≠ b)
    (h1 : fano u a b = fano v a b) (h2 : fano u a b = fano w a b) :
    w = u + v := by
  apply toFin16_inj
  rw [toFin16_add]
  exact fanoTab_unique_third (toFin16 u) (toFin16 v) (toFin16 w)
    (fun h => hu (toFin16_inj (h.trans toFin16_zero.symm)))
    (fun h => hv (toFin16_inj (h.trans toFin16_zero.symm)))
    (fun h => hw (toFin16_inj (h.trans toFin16_zero.symm)))
    (fun h => huv (toFin16_inj h))
    (fun h => huw (toFin16_inj h))
    (fun h => hvw (toFin16_inj h))
    a b hab h1 h2

lemma fano_triple_sep :
    ∀ a b c : Fin 7, a ≠ b → b ≠ c → a ≠ c →
      ∃ u v : V, u ≠ 0 ∧ v ≠ 0 ∧ fano u a b = c ∧ fano v a b = c ∧
        ∀ x y : Fin 7, x ≠ y → fano u x y = fano v x y → x = a ∨ x = b ∨ x = c := by
  decide

def genFive (i : Fin 5) : Equiv.Perm (Fin 7) :=
  Equiv.swap (0 : Fin 7) 1 * Equiv.swap (0 : Fin 7) ⟨i.val + 2, by omega⟩

lemma genFive_preserves :
    ∀ i : Fin 5, ∀ u : V, u ≠ 0 → ∃ v : V, v ≠ 0 ∧ act (genFive i) (fano u) = fano v := by
  decide

def stabS : Subgroup (Equiv.Perm (Fin 7)) where
  carrier := {σ | ∀ u : V, u ≠ 0 → ∃ v : V, v ≠ 0 ∧ act σ (fano u) = fano v}
  one_mem' := fun u hu => ⟨u, hu, act_one _⟩
  mul_mem' := by
    intro σ τ hσ hτ u hu
    obtain ⟨v, hv, h1⟩ := hτ u hu
    obtain ⟨w, hw, h2⟩ := hσ v hv
    exact ⟨w, hw, by rw [act_mul, h1, h2]⟩
  inv_mem' := by
    intro σ hσ u hu
    let F : {v : V // v ≠ 0} → {v : V // v ≠ 0} :=
      fun x => ⟨(hσ x.1 x.2).choose, (hσ x.1 x.2).choose_spec.1⟩
    have hF_inj : Function.Injective F := by
      intro x y hxy
      have hx := (hσ x.1 x.2).choose_spec.2
      have hy := (hσ y.1 y.2).choose_spec.2
      have heq : (hσ x.1 x.2).choose = (hσ y.1 y.2).choose := congrArg Subtype.val hxy
      have hact : act σ (fano x.1) = act σ (fano y.1) := by rw [hx, hy, heq]
      exact Subtype.ext (fano_inj (act_inj σ hact))
    have hF_surj : Function.Surjective F := Finite.surjective_of_injective hF_inj
    obtain ⟨x, hx⟩ := hF_surj ⟨u, hu⟩
    refine ⟨x.1, x.2, ?_⟩
    have h1 := (hσ x.1 x.2).choose_spec.2
    have heq : (hσ x.1 x.2).choose = u := congrArg Subtype.val hx
    rw [heq] at h1
    have h2 := congrArg (act σ⁻¹) h1
    rw [← act_mul, inv_mul_cancel, act_one] at h2
    exact h2.symm

lemma swap_zero_mul_mem (x y : Fin 7) (hx : x ≠ 0) (hy : y ≠ 0) :
    Equiv.swap (0 : Fin 7) x * Equiv.swap (0 : Fin 7) y ∈ stabS := by
  have h1 : ∀ z : Fin 7, z ≠ 0 → Equiv.swap (0 : Fin 7) 1 * Equiv.swap (0 : Fin 7) z ∈ stabS := by
    intro z hz
    by_cases hz1 : z = 1
    · subst hz1
      simp only [Equiv.swap_mul_self]
      exact stabS.one_mem
    · have hlt : z.val - 2 < 5 := by omega
      have hge : 2 ≤ z.val := by
        have h0 : z.val ≠ 0 := fun h => hz (Fin.ext h)
        have h1' : z.val ≠ 1 := fun h => hz1 (Fin.ext h)
        omega
      have hz_eq : (⟨(⟨z.val - 2, hlt⟩ : Fin 5).val + 2, by omega⟩ : Fin 7) = z := by
        ext; dsimp; omega
      have hmem : genFive ⟨z.val - 2, hlt⟩ ∈ stabS := genFive_preserves ⟨z.val - 2, hlt⟩
      simpa [genFive, hz_eq] using hmem
  have hx' := h1 x hx
  have hy' := h1 y hy
  have hprod := stabS.mul_mem (stabS.inv_mem hx') hy'
  simpa [mul_assoc, Equiv.swap_inv, Equiv.swap_mul_self] using hprod

lemma swap_eq_triple (a b : Fin 7) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    Equiv.swap a b = Equiv.swap 0 a * Equiv.swap 0 b * Equiv.swap 0 a := by
  ext x
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  split_ifs <;> simp_all

lemma swap_mul_swap_mem (a b c : Fin 7) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    Equiv.swap a b * Equiv.swap b c ∈ stabS := by
  by_cases ha : a = 0
  · subst ha
    rw [swap_eq_triple b c hab.symm hac.symm hbc]
    have : Equiv.swap 0 b * (Equiv.swap 0 b * Equiv.swap 0 c * Equiv.swap 0 b) =
        Equiv.swap 0 c * Equiv.swap 0 b := by
      simp only [← mul_assoc, Equiv.swap_mul_self, one_mul]
    rw [this]
    exact swap_zero_mul_mem c b hac.symm hab.symm
  · by_cases hb : b = 0
    · subst hb
      rw [Equiv.swap_comm a 0]
      exact swap_zero_mul_mem a c ha hbc.symm
    · by_cases hc : c = 0
      · subst hc
        rw [swap_eq_triple a b ha hb hab, Equiv.swap_comm b 0]
        have : Equiv.swap 0 a * Equiv.swap 0 b * Equiv.swap 0 a * Equiv.swap 0 b =
            (Equiv.swap 0 a * Equiv.swap 0 b) * (Equiv.swap 0 a * Equiv.swap 0 b) := by
          simp [mul_assoc]
        rw [this]
        exact stabS.mul_mem (swap_zero_mul_mem a b ha hb) (swap_zero_mul_mem a b ha hb)
      · rw [swap_eq_triple a b ha hb hab, swap_eq_triple b c hb hc hbc]
        have : (Equiv.swap 0 a * Equiv.swap 0 b * Equiv.swap 0 a) *
            (Equiv.swap 0 b * Equiv.swap 0 c * Equiv.swap 0 b) =
            (Equiv.swap 0 a * Equiv.swap 0 b) * (Equiv.swap 0 a * Equiv.swap 0 b) *
            (Equiv.swap 0 c * Equiv.swap 0 b) := by
          simp [mul_assoc]
        rw [this]
        exact stabS.mul_mem
          (stabS.mul_mem (swap_zero_mul_mem a b ha hb) (swap_zero_mul_mem a b ha hb))
          (swap_zero_mul_mem c b hc hb)

lemma three_cycle_mem (σ : Equiv.Perm (Fin 7)) (hσ : σ.IsThreeCycle) : σ ∈ stabS := by
  have hne : σ.support.Nonempty := by
    rw [← Finset.card_pos, hσ.card_support]
    omega
  obtain ⟨a, ha⟩ := hne
  have ha' : σ a ≠ a := Equiv.Perm.mem_support.mp ha
  set b := σ a with hb_def
  set c := σ b with hc_def
  have hab : a ≠ b := ha'.symm
  have hbc : b ≠ c := by
    intro h
    exact ha' (σ.injective h.symm)
  have hca : c ≠ a := by
    intro h
    have hsub : σ.support ⊆ {a, b} := by
      intro x hx
      by_contra hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have hcard : ({a, b, x} : Finset (Fin 7)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [Ne.symm hnot.2]
        · simp [hab, Ne.symm hnot.1]
      have hsub3 : ({a, b, x} : Finset (Fin 7)) ⊆ σ.support := by
        intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · exact ha
        · exact Equiv.Perm.mem_support.mpr (by rw [← hc_def, h]; exact hab)
        · exact hx
      have heq3 := Finset.eq_of_subset_of_card_le hsub3 (by rw [hσ.card_support, hcard])
      have hσx : σ x ∈ σ.support := Equiv.Perm.apply_mem_support.mpr hx
      rw [← heq3] at hσx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hσx
      rcases hσx with h1 | h1 | h1
      · exact hnot.2 (σ.injective (h1.trans (h.symm.trans hc_def)))
      · exact hnot.1 (σ.injective (h1.trans hb_def))
      · exact (Equiv.Perm.mem_support.mp hx) h1
    have hle1 := Finset.card_le_card hsub
    rw [hσ.card_support] at hle1
    have hle2 := Finset.card_le_two (a := a) (b := b)
    omega
  have hsub3 : ({a, b, c} : Finset (Fin 7)) ⊆ σ.support := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact ha
    · exact Equiv.Perm.mem_support.mpr hbc.symm
    · exact Equiv.Perm.mem_support.mpr (fun h => hbc (σ.injective h.symm))
  have hcard3 : ({a, b, c} : Finset (Fin 7)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hbc]
    · simp [hab, hca.symm]
  have hsupp : σ.support = {a, b, c} :=
    (Finset.eq_of_subset_of_card_le hsub3 (by rw [hσ.card_support, hcard3])).symm
  have hσc : σ c = a := by
    have hmem : σ c ∈ σ.support :=
      Equiv.Perm.apply_mem_support.mpr (Equiv.Perm.mem_support.mpr (fun h => hbc (σ.injective h.symm)))
    rw [hsupp] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h1 | h1
    · exact h1
    · exact absurd (σ.injective (h1.trans hb_def)) hca
    · exact absurd (σ.injective (h1.trans hc_def)) hbc.symm
  have hσa : σ a = b := hb_def.symm
  have hσb : σ b = c := hc_def.symm
  have hσ_eq : σ = Equiv.swap a b * Equiv.swap b c := by
    apply Equiv.ext
    intro x
    by_cases hx : x ∈ σ.support
    · rw [hsupp] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · rw [hσa, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hab hca.symm, Equiv.swap_apply_left]
      · rw [hσb, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hca hbc.symm]
      · rw [hσc, Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_right]
    · have hnot : x ≠ a ∧ x ≠ b ∧ x ≠ c := by
        rw [hsupp] at hx
        simpa [not_or] using hx
      have hfix : σ x = x := Equiv.Perm.notMem_support.mp hx
      rw [hfix, Equiv.Perm.mul_apply,
        Equiv.swap_apply_of_ne_of_ne hnot.2.1 hnot.2.2,
        Equiv.swap_apply_of_ne_of_ne hnot.1 hnot.2.1]
  rw [hσ_eq]
  exact swap_mul_swap_mem a b c hab hbc hca.symm

lemma alt_le_stabS : alternatingGroup (Fin 7) ≤ stabS := by
  rw [← Equiv.Perm.closure_three_cycles_eq_alternating]
  rw [Subgroup.closure_le]
  intro σ hσ
  exact three_cycle_mem σ hσ

noncomputable def Lfun (g : alternatingGroup (Fin 7)) (u : V) : V :=
  if hu : u = 0 then 0 else (alt_le_stabS g.2 u hu).choose

lemma Lfun_zero (g : alternatingGroup (Fin 7)) : Lfun g 0 = 0 := by
  simp [Lfun]

lemma Lfun_ne_zero (g : alternatingGroup (Fin 7)) {u : V} (hu : u ≠ 0) :
    Lfun g u ≠ 0 := by
  simp only [Lfun, dif_neg hu]
  exact (alt_le_stabS g.2 u hu).choose_spec.1

lemma act_fano_eq (g : alternatingGroup (Fin 7)) {u : V} (hu : u ≠ 0) :
    act g.1 (fano u) = fano (Lfun g u) := by
  simp only [Lfun, dif_neg hu]
  exact (alt_le_stabS g.2 u hu).choose_spec.2

lemma Lfun_inj (g : alternatingGroup (Fin 7)) : Function.Injective (Lfun g) := by
  intro u v huv
  by_cases hu : u = 0
  · subst hu
    by_contra hv
    exact Lfun_ne_zero g (Ne.symm hv) (by rw [← huv, Lfun_zero])
  · by_cases hv : v = 0
    · subst hv
      exact absurd (by rw [huv, Lfun_zero]) (Lfun_ne_zero g hu)
    · have h1 := act_fano_eq g hu
      have h2 := act_fano_eq g hv
      rw [huv] at h1
      exact fano_inj (act_inj g.1 (h1.trans h2.symm))

lemma Lfun_add (g : alternatingGroup (Fin 7)) (u v : V) :
    Lfun g (u + v) = Lfun g u + Lfun g v := by
  by_cases hu : u = 0
  · subst hu; simp [Lfun_zero]
  · by_cases hv : v = 0
    · subst hv; simp [Lfun_zero]
    · by_cases huv : u = v
      · subst huv
        have h2 : u + u = 0 := by ext i; exact CharTwo.add_self_eq_zero (u i)
        have h2' : Lfun g u + Lfun g u = 0 := by ext i; exact CharTwo.add_self_eq_zero (Lfun g u i)
        rw [h2, h2', Lfun_zero]
      · have huv0 : u + v ≠ 0 := by
          intro h
          apply huv
          ext i
          have hi : u i + v i = 0 := congrFun h i
          exact CharTwo.add_eq_zero.mp hi
        obtain ⟨a, b, hab, h1, h2⟩ := fano_share_add u v hu hv huv
        have hab' : g.1 a ≠ g.1 b := fun h => hab (g.1.injective h)
        have heq1 : fano (Lfun g u) (g.1 a) (g.1 b) = fano (Lfun g v) (g.1 a) (g.1 b) := by
          rw [← act_fano_eq g hu, ← act_fano_eq g hv]
          simp [act, h1]
        have heq2 : fano (Lfun g u) (g.1 a) (g.1 b) = fano (Lfun g (u + v)) (g.1 a) (g.1 b) := by
          rw [← act_fano_eq g hu, ← act_fano_eq g huv0]
          simp [act, h2]
        exact fano_unique_third (Lfun g u) (Lfun g v) (Lfun g (u + v))
          (Lfun_ne_zero g hu) (Lfun_ne_zero g hv) (Lfun_ne_zero g huv0)
          (fun h => huv (Lfun_inj g h))
          (fun h => hv (by
            have h' := (Lfun_inj g h).symm
            ext i
            have hi : u i + v i = u i := congrFun h' i
            exact add_eq_left.mp hi))
          (fun h => hu (by
            have h' := (Lfun_inj g h).symm
            ext i
            have hi : u i + v i = v i := congrFun h' i
            exact add_eq_right.mp hi))
          (g.1 a) (g.1 b) hab' heq1 heq2

noncomputable def Llin (g : alternatingGroup (Fin 7)) : V →ₗ[ZMod 2] V where
  toFun := Lfun g
  map_add' := Lfun_add g
  map_smul' := by
    intro c u
    fin_cases c
    · change Lfun g ((0 : ZMod 2) • u) = (0 : ZMod 2) • Lfun g u
      rw [zero_smul, zero_smul, Lfun_zero]
    · change Lfun g ((1 : ZMod 2) • u) = (1 : ZMod 2) • Lfun g u
      rw [one_smul, one_smul]

lemma Lfun_one (u : V) : Lfun 1 u = u := by
  by_cases hu : u = 0
  · subst hu; exact Lfun_zero 1
  · apply fano_inj
    rw [← act_fano_eq 1 hu]
    exact act_one _

lemma Lfun_mul (g h : alternatingGroup (Fin 7)) (u : V) :
    Lfun (g * h) u = Lfun g (Lfun h u) := by
  by_cases hu : u = 0
  · subst hu; simp [Lfun_zero]
  · apply fano_inj
    rw [← act_fano_eq (g * h) hu, ← act_fano_eq g (Lfun_ne_zero h hu), ← act_fano_eq h hu]
    exact act_mul g.1 h.1 (fano u)

noncomputable def Lmat (g : alternatingGroup (Fin 7)) : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  LinearMap.toMatrix' (Llin g)

lemma Lmat_one : Lmat 1 = 1 := by
  rw [Lmat, ← LinearMap.toMatrix'_id]
  congr 1
  apply LinearMap.ext
  intro u
  exact Lfun_one u

lemma Lmat_mul (g h : alternatingGroup (Fin 7)) : Lmat (g * h) = Lmat g * Lmat h := by
  rw [Lmat, Lmat, Lmat, ← LinearMap.toMatrix'_comp]
  congr 1
  apply LinearMap.ext
  intro u
  exact Lfun_mul g h u

lemma Lmat_det (g : alternatingGroup (Fin 7)) : (Lmat g).det = 1 := by
  have hmul : (Lmat g).det * (Lmat g⁻¹).det = 1 := by
    rw [← Matrix.det_mul, ← Lmat_mul, mul_inv_cancel, Lmat_one, Matrix.det_one]
  have hz : ∀ x y : ZMod 2, x * y = 1 → x = 1 := by decide
  exact hz _ _ hmul

noncomputable def phi : alternatingGroup (Fin 7) →* Matrix.SpecialLinearGroup (Fin 4) (ZMod 2) where
  toFun g := ⟨Lmat g, Lmat_det g⟩
  map_one' := Subtype.ext Lmat_one
  map_mul' g h := Subtype.ext (Lmat_mul g h)

lemma phi_inj : Function.Injective phi := by
  intro g h hgh
  have h1 : phi (g⁻¹ * h) = 1 := by rw [map_mul, map_inv, hgh, inv_mul_cancel]
  suffices hsuff : g⁻¹ * h = 1 by
    exact inv_mul_eq_one.mp hsuff
  set k := g⁻¹ * h
  have hk_id : ∀ u : V, Lfun k u = u := by
    intro u
    have hmat : Lmat k = 1 := congrArg Subtype.val h1
    have hlin : Llin k = LinearMap.id := LinearMap.toMatrix'.injective (by rw [← Lmat, hmat, LinearMap.toMatrix'_id])
    exact congrFun (congrArg DFunLike.coe hlin) u
  have hk_fix : ∀ u : V, u ≠ 0 → act k.1 (fano u) = fano u := by
    intro u hu
    rw [act_fano_eq k hu, hk_id u]
  apply Subtype.ext
  ext a
  change (k.1 a).val = a.val
  by_contra hne_val
  have hne : k.1 a ≠ a := fun h => hne_val (congrArg Fin.val h)
  have hex : ∃ b c : Fin 7, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ k.1 a ≠ b ∧ k.1 a ≠ c := by
    have h : ∀ x y : Fin 7, x ≠ y → ∃ b c : Fin 7, x ≠ b ∧ b ≠ c ∧ x ≠ c ∧ y ≠ b ∧ y ≠ c := by decide
    exact h a (k.1 a) hne.symm
  obtain ⟨b, c, hab, hbc, hac, hkb, hkc⟩ := hex
  obtain ⟨u, v, hu, hv, huc, hvc, huniq⟩ := fano_triple_sep a b c hab hbc hac
  have hku : fano u (k.1 a) (k.1 b) = k.1 (fano u a b) := by
    have := congrFun (congrFun (hk_fix u hu) (k.1 a)) (k.1 b)
    simpa [act] using this.symm
  have hkv : fano v (k.1 a) (k.1 b) = k.1 (fano v a b) := by
    have := congrFun (congrFun (hk_fix v hv) (k.1 a)) (k.1 b)
    simpa [act] using this.symm
  have hka_mem := huniq (k.1 a) (k.1 b) (fun h => hab (k.1.injective h)) (by rw [hku, hkv, huc, hvc])
  rcases hka_mem with h0 | h0 | h0
  · exact hne h0
  · exact hkb h0
  · exact hkc h0

lemma card_alt7 : Nat.card (alternatingGroup (Fin 7)) = 2520 := by
  have hidx : (alternatingGroup (Fin 7)).index = 2 := by
    have hker : (Equiv.Perm.sign : Equiv.Perm (Fin 7) →* ℤˣ).ker = alternatingGroup (Fin 7) := rfl
    rw [← hker]
    have hsurj : Function.Surjective (Equiv.Perm.sign : Equiv.Perm (Fin 7) →* ℤˣ) := by
      intro x
      rcases Int.units_eq_one_or x with rfl | rfl
      · exact ⟨1, map_one _⟩
      · exact ⟨Equiv.swap 0 1, Equiv.Perm.sign_swap (by decide)⟩
    have h := Subgroup.index_ker (Equiv.Perm.sign : Equiv.Perm (Fin 7) →* ℤˣ)
    rw [MonoidHom.range_eq_top.mpr hsurj] at h
    have hcard_top : Nat.card (⊤ : Subgroup ℤˣ) = 2 := by
      rw [Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card]
      decide
    omega
  have hmul := Subgroup.index_mul_card (alternatingGroup (Fin 7))
  have h7 : Nat.card (Equiv.Perm (Fin 7)) = 5040 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    rfl
  rw [hidx, h7] at hmul
  omega

lemma card_compl_span {k : ℕ} (f : Fin k → V) (hf : LinearIndependent (ZMod 2) f) :
    Nat.card {w : V // w ∉ Submodule.span (ZMod 2) (Set.range f)} = 16 - 2 ^ k := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let S : Finset V := Finset.univ.image (fun c : Fin k → ZMod 2 => ∑ i, c i • f i)
  have hScard : S.card = 2 ^ k := by
    rw [Finset.card_image_of_injective]
    · simp [ZMod.card]
    · intro c₁ c₂ h
      have hsub : ∑ i, (c₁ i - c₂ i) • f i = 0 := by
        simp only [sub_smul, Finset.sum_sub_distrib, h, sub_self]
      have h0 := Fintype.linearIndependent_iff.mp hf (fun i => c₁ i - c₂ i) hsub
      ext i
      exact sub_eq_zero.mp (h0 i)
  have hmem : ∀ w : V, w ∈ Submodule.span (ZMod 2) (Set.range f) ↔ w ∈ S := by
    intro w
    rw [Submodule.mem_span_range_iff_exists_fun]
    simp [S]
  have hfilt : Finset.univ.filter (fun w : V => w ∉ Submodule.span (ZMod 2) (Set.range f)) =
      Finset.univ \ S := by
    ext w
    simp [hmem]
  rw [hfilt, Finset.card_sdiff, Finset.inter_univ]
  have huniv : (Finset.univ : Finset V).card = 16 := by decide
  rw [huniv, hScard]

lemma det_one_iff_li (M : Matrix (Fin 4) (Fin 4) (ZMod 2)) :
    M.det = 1 ↔ LinearIndependent (ZMod 2) (fun i => M i) := by
  constructor
  · intro hdet
    have hMN : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (by rw [hdet]; exact isUnit_one)
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmul : Matrix.vecMul c M = 0 := by
      ext j
      have hj := congrFun hc j
      simpa [Matrix.vecMul, dotProduct, smul_eq_mul] using hj
    have hmulN := congrArg (fun v => Matrix.vecMul v M⁻¹) hmul
    rw [Matrix.vecMul_vecMul, hMN, Matrix.vecMul_one, Matrix.zero_vecMul] at hmulN
    intro i
    exact congrFun hmulN i
  · intro hli
    have hinj : Function.Injective (fun c : V => Matrix.vecMul c M) := by
      intro c₁ c₂ h
      have hsub : ∑ i : Fin 4, (c₁ i - c₂ i) • M i = 0 := by
        ext j
        have hj := congrFun h j
        simp only [Matrix.vecMul, dotProduct] at hj
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
          Pi.zero_apply, sub_eq_zero]
        exact hj
      have h0 := Fintype.linearIndependent_iff.mp hli (fun i => c₁ i - c₂ i) hsub
      ext i
      exact sub_eq_zero.mp (h0 i)
    have hsurj : Function.Surjective (fun c : V => Matrix.vecMul c M) :=
      Finite.surjective_of_injective hinj
    let N : Matrix (Fin 4) (Fin 4) (ZMod 2) := fun i => (hsurj (Pi.single i 1)).choose
    have hNM : N * M = 1 := by
      ext i j
      have hi := (hsurj (Pi.single i 1)).choose_spec
      have hij := congrFun hi j
      rw [Matrix.mul_apply, Matrix.one_apply]
      simpa [N, Matrix.vecMul, dotProduct, Pi.single_apply, eq_comm] using hij
    have hdet : N.det * M.det = 1 := by rw [← Matrix.det_mul, hNM, Matrix.det_one]
    have hz : ∀ x y : ZMod 2, x * y = 1 → y = 1 := by decide
    exact hz _ _ hdet

lemma card_sl4 : Nat.card (Matrix.SpecialLinearGroup (Fin 4) (ZMod 2)) = 20160 := by
  classical
  let e1 : Matrix.SpecialLinearGroup (Fin 4) (ZMod 2) ≃
      {M : Fin 4 → V // LinearIndependent (ZMod 2) M} :=
    { toFun := fun M => ⟨fun i => M.1 i, (det_one_iff_li M.1).mp M.2⟩
      invFun := fun M => ⟨M.1, (det_one_iff_li M.1).mpr M.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e1]
  let T0 := {w : V // w ∉ Submodule.span (ZMod 2) (Set.range (Fin.elim0 : Fin 0 → V))}
  let T1 (v0 : T0) := {w : V // w ∉ Submodule.span (ZMod 2) (Set.range ![v0.1])}
  let T2 (v0 : T0) (v1 : T1 v0) := {w : V // w ∉ Submodule.span (ZMod 2) (Set.range ![v0.1, v1.1])}
  let T3 (v0 : T0) (v1 : T1 v0) (v2 : T2 v0 v1) :=
    {w : V // w ∉ Submodule.span (ZMod 2) (Set.range ![v0.1, v1.1, v2.1])}
  let T := Σ (v0 : T0), Σ (v1 : T1 v0), Σ (v2 : T2 v0 v1), T3 v0 v1 v2
  have hli_step : ∀ {k : ℕ} (f : Fin k → V) (w : V),
      LinearIndependent (ZMod 2) f →
      (w ∉ Submodule.span (ZMod 2) (Set.range f) ↔
        LinearIndependent (ZMod 2) (Fin.snoc (α := fun _ => V) f w)) := by
    intro k f w hf
    constructor
    · intro hw
      rw [Fintype.linearIndependent_iff]
      intro c hc
      by_cases hlast : c (Fin.last k) = 0
      · have hc' : ∑ i : Fin k, c i.castSucc • f i = 0 := by
          rw [Fin.sum_univ_castSucc] at hc
          simpa [Fin.snoc_castSucc, Fin.snoc_last, hlast] using hc
        have h0 := Fintype.linearIndependent_iff.mp hf (fun i => c i.castSucc) hc'
        intro j
        refine Fin.lastCases hlast (fun i => h0 i) j
      · have h1 : c (Fin.last k) = 1 := by
          have : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
          exact this _ hlast
        exfalso
        apply hw
        rw [Fin.sum_univ_castSucc] at hc
        simp only [Fin.snoc_castSucc, Fin.snoc_last, h1, one_smul] at hc
        rw [Submodule.mem_span_range_iff_exists_fun]
        refine ⟨fun i => c i.castSucc, ?_⟩
        ext j
        have hj := congrFun hc j
        dsimp at hj
        exact CharTwo.add_eq_zero.mp hj
    · intro hsnoc hw
      rw [Submodule.mem_span_range_iff_exists_fun] at hw
      obtain ⟨c, hc⟩ := hw
      let c' : Fin (k + 1) → ZMod 2 := Fin.snoc (α := fun _ => ZMod 2) c 1
      have hsum : ∑ i : Fin (k + 1), c' i • Fin.snoc (α := fun _ => V) f w i = 0 := by
        rw [Fin.sum_univ_castSucc]
        simp only [c', Fin.snoc_castSucc, Fin.snoc_last, one_smul, hc]
        ext j
        exact CharTwo.add_self_eq_zero (w j)
      have h0 := Fintype.linearIndependent_iff.mp hsnoc c' hsum (Fin.last k)
      simp [c'] at h0
  have h0_li : LinearIndependent (ZMod 2) (Fin.elim0 : Fin 0 → V) := linearIndependent_empty_type
  have hT_equiv : {M : Fin 4 → V // LinearIndependent (ZMod 2) M} ≃ T := by
    refine
      { toFun := fun M =>
          have h1 : LinearIndependent (ZMod 2) ![M.1 0] := by
            have := M.2.comp (fun _ : Fin 1 => (0 : Fin 4)) (by intro a b _; fin_cases a; fin_cases b; rfl)
            convert this using 1; ext i; fin_cases i; rfl
          have h2 : LinearIndependent (ZMod 2) ![M.1 0, M.1 1] := by
            have := M.2.comp (fun i : Fin 2 => ⟨i.val, by omega⟩) (by intro a b h; fin_cases a <;> fin_cases b <;> simp_all)
            convert this using 1; ext i; fin_cases i <;> rfl
          have h3 : LinearIndependent (ZMod 2) ![M.1 0, M.1 1, M.1 2] := by
            have := M.2.comp (fun i : Fin 3 => ⟨i.val, by omega⟩) (by intro a b h; fin_cases a <;> fin_cases b <;> simp_all)
            convert this using 1; ext i; fin_cases i <;> rfl
          ⟨⟨M.1 0, (hli_step Fin.elim0 (M.1 0) h0_li).mpr (by convert h1 using 1; ext i; fin_cases i; rfl)⟩,
           ⟨M.1 1, (hli_step ![M.1 0] (M.1 1) h1).mpr (by convert h2 using 1; ext i; fin_cases i <;> rfl)⟩,
           ⟨M.1 2, (hli_step ![M.1 0, M.1 1] (M.1 2) h2).mpr (by convert h3 using 1; ext i; fin_cases i <;> rfl)⟩,
           ⟨M.1 3, (hli_step ![M.1 0, M.1 1, M.1 2] (M.1 3) h3).mpr (by convert M.2 using 1; ext i; fin_cases i <;> rfl)⟩⟩
        invFun := fun ⟨v0, v1, v2, v3⟩ =>
          have h1 : LinearIndependent (ZMod 2) ![v0.1] := by
            convert (hli_step Fin.elim0 v0.1 h0_li).mp v0.2 using 1; ext i; fin_cases i; rfl
          have h2 : LinearIndependent (ZMod 2) ![v0.1, v1.1] := by
            convert (hli_step ![v0.1] v1.1 h1).mp v1.2 using 1; ext i; fin_cases i <;> rfl
          have h3 : LinearIndependent (ZMod 2) ![v0.1, v1.1, v2.1] := by
            convert (hli_step ![v0.1, v1.1] v2.1 h2).mp v2.2 using 1; ext i; fin_cases i <;> rfl
          have h4 : LinearIndependent (ZMod 2) ![v0.1, v1.1, v2.1, v3.1] := by
            convert (hli_step ![v0.1, v1.1, v2.1] v3.1 h3).mp v3.2 using 1; ext i; fin_cases i <;> rfl
          ⟨![v0.1, v1.1, v2.1, v3.1], h4⟩
        left_inv := fun M => by ext i; fin_cases i <;> rfl
        right_inv := fun ⟨v0, v1, v2, v3⟩ => rfl }
  rw [Nat.card_congr hT_equiv, Nat.card_eq_fintype_card]
  simp only [T, Fintype.card_sigma]
  have hc3 : ∀ (v0 : T0) (v1 : T1 v0) (v2 : T2 v0 v1), Fintype.card (T3 v0 v1 v2) = 8 := by
    intro v0 v1 v2
    have h1 : LinearIndependent (ZMod 2) ![v0.1] := by
      convert (hli_step Fin.elim0 v0.1 h0_li).mp v0.2 using 1; ext i; fin_cases i; rfl
    have h2 : LinearIndependent (ZMod 2) ![v0.1, v1.1] := by
      convert (hli_step ![v0.1] v1.1 h1).mp v1.2 using 1; ext i; fin_cases i <;> rfl
    have h3 : LinearIndependent (ZMod 2) ![v0.1, v1.1, v2.1] := by
      convert (hli_step ![v0.1, v1.1] v2.1 h2).mp v2.2 using 1; ext i; fin_cases i <;> rfl
    have := card_compl_span ![v0.1, v1.1, v2.1] h3
    rw [Nat.card_eq_fintype_card] at this
    omega
  have hc2 : ∀ (v0 : T0) (v1 : T1 v0), Fintype.card (T2 v0 v1) = 12 := by
    intro v0 v1
    have h1 : LinearIndependent (ZMod 2) ![v0.1] := by
      convert (hli_step Fin.elim0 v0.1 h0_li).mp v0.2 using 1; ext i; fin_cases i; rfl
    have h2 : LinearIndependent (ZMod 2) ![v0.1, v1.1] := by
      convert (hli_step ![v0.1] v1.1 h1).mp v1.2 using 1; ext i; fin_cases i <;> rfl
    have := card_compl_span ![v0.1, v1.1] h2
    rw [Nat.card_eq_fintype_card] at this
    omega
  have hc1 : ∀ (v0 : T0), Fintype.card (T1 v0) = 14 := by
    intro v0
    have h1 : LinearIndependent (ZMod 2) ![v0.1] := by
      convert (hli_step Fin.elim0 v0.1 h0_li).mp v0.2 using 1; ext i; fin_cases i; rfl
    have := card_compl_span ![v0.1] h1
    rw [Nat.card_eq_fintype_card] at this
    omega
  have hc0 : Fintype.card T0 = 15 := by
    have := card_compl_span (Fin.elim0 : Fin 0 → V) h0_li
    rw [Nat.card_eq_fintype_card] at this
    omega
  have s3 : ∀ (v0 : T0) (v1 : T1 v0), ∑ v2 : T2 v0 v1, Fintype.card (T3 v0 v1 v2) = 96 := by
    intro v0 v1
    rw [Finset.sum_congr rfl (fun v2 _ => hc3 v0 v1 v2), Finset.sum_const, Finset.card_univ, smul_eq_mul, hc2 v0 v1]
  have s2 : ∀ (v0 : T0), ∑ v1 : T1 v0, ∑ v2 : T2 v0 v1, Fintype.card (T3 v0 v1 v2) = 1344 := by
    intro v0
    rw [Finset.sum_congr rfl (fun v1 _ => s3 v0 v1), Finset.sum_const, Finset.card_univ, smul_eq_mul, hc1 v0]
  rw [Finset.sum_congr rfl (fun v0 _ => s2 v0), Finset.sum_const, Finset.card_univ, smul_eq_mul, hc0]

theorem w_main :
    ∃ H : Subgroup (Matrix.SpecialLinearGroup (Fin 4) (ZMod 2)), H.index = 8 := by
  refine ⟨phi.range, ?_⟩
  have hcard : Nat.card phi.range = 2520 := by
    have e := Equiv.ofBijective (fun g : alternatingGroup (Fin 7) => (⟨phi g, ⟨g, rfl⟩⟩ : phi.range))
      ⟨fun a b h => phi_inj (congrArg Subtype.val h), fun ⟨y, g, hg⟩ => ⟨g, Subtype.ext hg⟩⟩
    rw [← Nat.card_congr e, card_alt7]
  have hmul := Subgroup.index_mul_card phi.range
  rw [hcard, card_sl4] at hmul
  exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2520) hmul

end OMA_Proof_118417

theorem OMA.solution : type_of% @OMA.S_mo_118417.main := OMA_Proof_118417.w_main

