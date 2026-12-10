import OMAStatements.S_mo_57828
import Mathlib

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace OMA.Aux57828
open OMA.S_mo_57828

lemma encodeBits_lt : ∀ (k : ℕ) (v : Fin k → Bool), encodeBits v < 2 ^ k := by
  intro k
  induction k with
  | zero => intro v; simp [encodeBits]
  | succ k ih =>
    intro v
    have h1 := ih (fun i : Fin k => v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    have hb : (v ⟨0, Nat.zero_lt_succ k⟩).toNat ≤ 1 := by cases v ⟨0, Nat.zero_lt_succ k⟩ <;> decide
    simp only [encodeBits]
    rw [pow_succ]
    omega

lemma decode_encode : ∀ (k : ℕ) (v : Fin k → Bool), decodeBits (encodeBits v) = v := by
  intro k
  induction k with
  | zero => intro v; funext i; exact Fin.elim0 i
  | succ k ih =>
    intro v
    funext i
    rcases i with ⟨_ | j, hj⟩
    · simp only [decodeBits, encodeBits]
      have key : ∀ (b : Bool) (E : ℕ), decide ((b.toNat + 2 * E) % 2 = 1) = b := by
        intro b E; cases b <;> simp [Bool.toNat] <;> omega
      exact key _ _
    · simp only [decodeBits, encodeBits]
      have e : ((v ⟨0, Nat.zero_lt_succ k⟩).toNat +
          2 * encodeBits (fun i : Fin k => v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) / 2 =
          encodeBits (fun i : Fin k => v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := by
        have hb : (v ⟨0, Nat.zero_lt_succ k⟩).toNat ≤ 1 := by
          cases v ⟨0, Nat.zero_lt_succ k⟩ <;> decide
        omega
      rw [e, ih]

lemma encode_decode : ∀ (k m : ℕ), m < 2 ^ k → encodeBits (decodeBits (k := k) m) = m := by
  intro k
  induction k with
  | zero => intro m hm; simp [encodeBits]; omega
  | succ k ih =>
    intro m hm
    simp only [encodeBits]
    have e : (fun i : Fin k => decodeBits (k := k + 1) m ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) =
        decodeBits (k := k) (m / 2) := by
      funext i; simp only [decodeBits]
    rw [e, ih (m / 2) (by rw [pow_succ] at hm; omega)]
    simp only [decodeBits]
    rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h, Bool.toNat] <;> omega

lemma part1 (n : ℕ) (f : TruthTable n) :
    encodeTruthTable f < 2 ^ (2 ^ n) ∧ decodeTruthTable (encodeTruthTable f) = f := by
  refine ⟨encodeBits_lt _ _, ?_⟩
  funext x
  simp only [decodeTruthTable, encodeTruthTable]
  rw [decode_encode]
  simp only
  rw [decode_encode]

lemma part1b (n m : ℕ) (hm : m < 2 ^ (2 ^ n)) :
    encodeTruthTable (decodeTruthTable (n := n) m) = m := by
  simp only [encodeTruthTable, decodeTruthTable]
  have e : (fun idx : Fin (2 ^ n) => decodeBits (k := 2 ^ n) m
      ⟨encodeBits (decodeBits (k := n) idx.val), by
        exact (encodeBits_lt _ _)⟩) = decodeBits (k := 2 ^ n) m := by
    funext idx
    congr 1
    apply Fin.ext
    exact encode_decode n idx.val idx.isLt
  rw [e]
  exact encode_decode _ _ hm

-- counting
def gToSum {k : ℕ} : Gate k → Bool ⊕ Fin k ⊕ (Fin k × Fin k) ⊕ (Fin k × Fin k)
  | .const b => .inl b
  | .not i => .inr (.inl i)
  | .and i j => .inr (.inr (.inl (i, j)))
  | .or i j => .inr (.inr (.inr (i, j)))

def gOfSum {k : ℕ} : Bool ⊕ Fin k ⊕ (Fin k × Fin k) ⊕ (Fin k × Fin k) → Gate k
  | .inl b => .const b
  | .inr (.inl i) => .not i
  | .inr (.inr (.inl (i, j))) => .and i j
  | .inr (.inr (.inr (i, j))) => .or i j

def gEquiv (k : ℕ) : Gate k ≃ Bool ⊕ Fin k ⊕ (Fin k × Fin k) ⊕ (Fin k × Fin k) where
  toFun := gToSum
  invFun := gOfSum
  left_inv g := by cases g <;> rfl
  right_inv s := by rcases s with b | i | ⟨i, j⟩ | ⟨i, j⟩ <;> rfl

instance gFin (k : ℕ) : Fintype (Gate k) := Fintype.ofEquiv _ (gEquiv k).symm

lemma card_gate (k : ℕ) : Fintype.card (Gate k) = gateBound k := by
  rw [Fintype.card_congr (gEquiv k)]
  simp [Fintype.card_sum, Fintype.card_prod, gateBound]
  ring

def cEquiv (n s : ℕ) : Circuit n s ≃ ((t : Fin s) → Gate (n + t.val)) × Fin (n + s) where
  toFun c := (c.gates, c.out)
  invFun p := ⟨p.1, p.2⟩
  left_inv c := rfl
  right_inv p := rfl

instance cFin (n s : ℕ) : Fintype (Circuit n s) := Fintype.ofEquiv _ (cEquiv n s).symm

lemma prod_bounds (n : ℕ) : ∀ s : ℕ, (∏ t : Fin s, gateBound (n + t.val)) = prodGateBounds n s := by
  intro s
  induction s with
  | zero => simp [prodGateBounds]
  | succ s ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, prodGateBounds, ih]

lemma card_circuit (n s : ℕ) : Fintype.card (Circuit n s) = circuitBound n s := by
  rw [Fintype.card_congr (cEquiv n s), Fintype.card_prod, Fintype.card_pi]
  simp only [card_gate, Fintype.card_fin, prod_bounds, circuitBound]
  ring

lemma part2 (n s : ℕ) (h : circuitBound n s < 2 ^ (2 ^ n)) :
    ∃ f : TruthTable n, ¬ HasCircuitSizeLE f s := by
  by_contra hc
  push Not at hc
  choose c hcf using hc
  have hinj : Function.Injective c := by
    intro f g hfg
    funext x
    rw [← hcf f x, ← hcf g x, hfg]
  have := Fintype.card_le_of_injective c hinj
  rw [card_circuit] at this
  have hT : Fintype.card (TruthTable n) = 2 ^ (2 ^ n) := by
    simp [TruthTable, Fintype.card_fun]
  omega

lemma part3 (oracle : ℕ → Bool) (anti : ∀ a b, a ≤ b → oracle b = true → oracle a = true) :
    ∀ (fuel lo hi : ℕ), lo ≤ hi → hi < lo + 2 ^ fuel → oracle lo = true → oracle (hi + 1) = false →
      lo ≤ binSearchMaxStep oracle fuel lo hi ∧ binSearchMaxStep oracle fuel lo hi ≤ hi ∧
        oracle (binSearchMaxStep oracle fuel lo hi) = true ∧
        oracle (binSearchMaxStep oracle fuel lo hi + 1) = false := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi h1 h2 h3 h4
    simp only [binSearchMaxStep]
    have : hi = lo := by simp at h2; omega
    subst this
    exact ⟨le_rfl, le_rfl, h3, h4⟩
  | succ fuel ih =>
    intro lo hi h1 h2 h3 h4
    rw [pow_succ] at h2
    simp only [binSearchMaxStep]
    split_ifs with hle hmid
    · have : hi = lo := by omega
      subst this
      exact ⟨le_rfl, le_rfl, h3, h4⟩
    · have r := ih ((lo + hi + 1) / 2) hi (by omega) (by omega) hmid h4
      exact ⟨by omega, r.2.1, r.2.2.1, r.2.2.2⟩
    · simp only [Bool.not_eq_true] at hmid
      have hm1 : (lo + hi + 1) / 2 - 1 + 1 = (lo + hi + 1) / 2 := by omega
      have r := ih lo ((lo + hi + 1) / 2 - 1) (by omega) (by omega) h3 (by rw [hm1]; exact hmid)
      exact ⟨r.1, by omega, r.2.2.1, r.2.2.2⟩

lemma part4 (oracle : ℕ → Bool) (mono : ∀ a b, a ≤ b → oracle a = true → oracle b = true) :
    ∀ (fuel lo hi : ℕ), lo ≤ hi → hi < lo + 2 ^ fuel → oracle hi = true →
      (∀ x, x < lo → oracle x = false) →
      lo ≤ binSearchMinStep oracle fuel lo hi ∧ binSearchMinStep oracle fuel lo hi ≤ hi ∧
        oracle (binSearchMinStep oracle fuel lo hi) = true ∧
        (∀ x, x < binSearchMinStep oracle fuel lo hi → oracle x = false) := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi h1 h2 h3 h4
    simp only [binSearchMinStep]
    have : hi = lo := by simp at h2; omega
    subst this
    exact ⟨le_rfl, le_rfl, h3, h4⟩
  | succ fuel ih =>
    intro lo hi h1 h2 h3 h4
    rw [pow_succ] at h2
    simp only [binSearchMinStep]
    split_ifs with hle hmid
    · have : hi = lo := by omega
      subst this
      exact ⟨le_rfl, le_rfl, h3, h4⟩
    · have r := ih lo ((lo + hi) / 2) (by omega) (by omega) hmid h4
      exact ⟨r.1, by omega, r.2.2.1, r.2.2.2⟩
    · simp only [Bool.not_eq_true] at hmid
      have h4' : ∀ x, x < (lo + hi) / 2 + 1 → oracle x = false := by
        intro x hx
        cases hox : oracle x
        · rfl
        · have := mono x ((lo + hi) / 2) (by omega) hox
          rw [this] at hmid; exact absurd hmid (by decide)
      have r := ih ((lo + hi) / 2 + 1) hi (by omega) (by omega) h3 h4'
      exact ⟨by omega, r.2.1, r.2.2.1, r.2.2.2⟩

end OMA.Aux57828

open OMA.S_mo_57828 OMA.Aux57828 in
/-- Binary encoding round-trips by induction; Shannon counting via an explicit Fintype structure on circuits with card = circuitBound; binary search correctness by induction on fuel; the end-to-end synthesis combines these; xor is not a projection. -/
theorem OMA.solution : type_of% @OMA.S_mo_57828.main := by
  refine ⟨part1, part1b, part2, fun oracle fuel lo hi anti h1 h2 h3 h4 => part3 oracle anti fuel lo hi h1 h2 h3 h4,
    fun oracle fuel lo hi mono h1 h2 h3 h4 => part4 oracle mono fuel lo hi h1 h2 h3 h4, ?_, ?_⟩
  · intro n U fuelU comp oracleHard oracleLex hU hfuel hH hL
    intro sMax idxStar fStar
    have s3 := part3 oracleHard (fun a b hab hb => by
        rw [hH] at hb ⊢; obtain ⟨g, hg⟩ := hb; exact ⟨g, le_trans hab hg⟩)
      fuelU 0 U (Nat.zero_le _) (by omega) ((hH 0).mpr ⟨fun _ => false, Nat.zero_le _⟩)
      (by
        cases h : oracleHard (U + 1)
        · rfl
        · obtain ⟨g, hg⟩ := (hH _).mp h
          have := hU g
          omega)
    obtain ⟨_, _, hs1, hs2⟩ := s3
    obtain ⟨g0, hg0⟩ := (hH _).mp hs1
    have hmax : ∀ g : TruthTable n, comp g ≤ sMax := by
      intro g
      by_contra hc
      push Not at hc
      have : oracleHard (sMax + 1) = true := (hH _).mpr ⟨g, hc⟩
      rw [hs2] at this; exact absurd this (by decide)
    have hpos : 0 < 2 ^ (2 ^ n) := by positivity
    have s4 := part4 (oracleLex sMax) (fun a b hab ha => by
        rw [hL] at ha ⊢; obtain ⟨g, hg1, hg2⟩ := ha; exact ⟨g, le_trans hg1 hab, hg2⟩)
      (2 ^ n) 0 (2 ^ (2 ^ n) - 1) (Nat.zero_le _) (by omega)
      ((hL _ _).mpr ⟨g0, by have := (part1 n g0).1; omega, hg0⟩)
      (fun x hx => absurd hx (Nat.not_lt_zero _))
    obtain ⟨_, _, hi1, hi2⟩ := s4
    obtain ⟨g1, hg1e, hg1c⟩ := (hL _ _).mp hi1
    have henc : encodeTruthTable g1 = idxStar := by
      by_contra hne
      have hlt : encodeTruthTable g1 < idxStar := lt_of_le_of_ne hg1e hne
      have := hi2 _ hlt
      rw [(hL _ _).mpr ⟨g1, le_rfl, hg1c⟩] at this
      exact absurd this (by decide)
    have hf : fStar = g1 := by
      show decodeTruthTable idxStar = g1
      rw [← henc]; exact (part1 n g1).2
    have hcomp : comp fStar = sMax := by
      rw [hf]; exact le_antisymm (hmax g1) hg1c
    refine ⟨hcomp, hmax, fun g hg => ?_, fun s hs hb => ?_⟩
    · rw [hf, henc]
      by_contra hc
      push Not at hc
      have := hi2 _ hc
      rw [(hL _ _).mpr ⟨g, le_rfl, le_of_eq hg.symm⟩] at this
      exact absurd this (by decide)
    · intro hfs
      obtain ⟨f, hf'⟩ := part2 n s hb
      have h1 : ¬ comp f ≤ s := fun h => hf' ((hs f).mp h)
      have h2 : comp fStar ≤ s := (hs fStar).mpr hfs
      have := hmax f
      omega
  · refine ⟨?_, ?_⟩
    · rintro ⟨c, hc⟩
      have := hc (fun _ => true)
      change true = false at this
      exact Bool.noConfusion this
    · intro x
      obtain ⟨a, b, rfl⟩ : ∃ a b : Bool, x = ![a, b] :=
        ⟨x 0, x 1, by funext i; fin_cases i <;> rfl⟩
      cases a <;> cases b <;> rfl
