import OMAStatements.S_mo_97152
import Mathlib

open Nat.Partrec (Code)
open Nat.Partrec.Code

namespace OMAaux97152

def hlt (t : Code) (c : Code) (j : ℕ) : Bool :=
  decide (evaln j t (Encodable.encode c) = some 0)

theorem hlt_primrec (t : Code) : Primrec₂ (hlt t) := by
  have h1 : Primrec fun p : Code × ℕ => evaln p.2 t (Encodable.encode p.1) :=
    primrec_evaln.comp ((Primrec.snd.pair (Primrec.const t)).pair (Primrec.encode.comp Primrec.fst))
  exact Primrec.eq.decide.comp h1 (Primrec.const (some 0))

def g (t : Code) (c : Code) (n : ℕ) : ℕ :=
  Nat.pair (Encodable.encode (if hlt t c n.unpair.2 = true then (1 : ℤ) else 0))
    (Nat.findGreatest (fun j => hlt t c j = false) n.unpair.2)

theorem g_primrec (t : Code) : Primrec₂ (g t) := by
  have hk : Primrec fun p : Code × ℕ => p.2.unpair.2 :=
    Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)
  have h1 : Primrec fun p : Code × ℕ => hlt t p.1 p.2.unpair.2 :=
    (hlt_primrec t).comp Primrec.fst hk
  have h2 : Primrec fun p : Code × ℕ =>
      (if hlt t p.1 p.2.unpair.2 = true then (1 : ℤ) else 0) :=
    Primrec.ite (Primrec.eq.comp h1 (Primrec.const true)) (Primrec.const 1) (Primrec.const 0)
  have h3 : PrimrecRel fun (p : Code × ℕ) (j : ℕ) => hlt t p.1 j = false :=
    Primrec.eq.comp ((hlt_primrec t).comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      (Primrec.const false)
  have h4 : Primrec fun p : Code × ℕ =>
      Nat.findGreatest (fun j => hlt t p.1 j = false) p.2.unpair.2 :=
    Primrec.nat_findGreatest hk h3
  exact Primrec₂.natPair.comp (Primrec.encode.comp h2) h4

theorem fg_stable (h : ℕ → Bool) (s : ℕ) (hs : ∀ j, s ≤ j → h j = true) (k : ℕ) (hk : s ≤ k) :
    Nat.findGreatest (fun j => h j = false) k = Nat.findGreatest (fun j => h j = false) s := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [Nat.findGreatest_of_not, ih]
    simp [hs (k + 1) (by omega)]

theorem rv_pair (z : ℤ) (d : ℕ) :
    OMA.S_mo_97152.rationalValue (Nat.pair (Encodable.encode z) d) = (z : ℝ) / ((d : ℝ) + 1) := by
  unfold OMA.S_mo_97152.rationalValue
  rw [Nat.unpair_pair]
  simp only [Denumerable.ofNat_encode]

end OMAaux97152

open OMAaux97152

theorem OMA.solution : type_of% @OMA.S_mo_97152.main := by
  rintro ⟨t, ht⟩
  obtain ⟨c, hc⟩ := fixed_point₂ (f := fun c n => Part.some (g t c n))
    (g_primrec t).to_comp.partrec₂
  have hmono : ∀ i j, i ≤ j → hlt t c i = true → hlt t c j = true := by
    intro i j hij hi
    simp only [hlt, decide_eq_true_eq] at hi ⊢
    exact evaln_mono hij hi
  have hmem : ∀ (x : ℚ) (k : ℕ), g t c (Nat.pair (Encodable.encode x) k) ∈
      c.eval (Nat.pair (Encodable.encode x) k) := by
    intro x k
    rw [hc]
    exact Part.mem_some _
  by_cases hex : ∃ j, hlt t c j = true
  · obtain ⟨s, hs1, hsmin⟩ : ∃ s, hlt t c s = true ∧ ∀ j, hlt t c j = true → s ≤ j := by
      classical
      exact ⟨Nat.find hex, Nat.find_spec hex, fun j hj => Nat.find_min' hex hj⟩
    have h0 : (0 : ℕ) ∈ t.eval (Encodable.encode c) := by
      apply evaln_sound (k := s)
      simpa [hlt] using hs1
    have hrep : OMA.S_mo_97152.Represents c
        (fun _ => 1 / ((Nat.findGreatest (fun j => hlt t c j = false) s : ℝ) + 1)) := by
      intro x k _
      refine ⟨_, hmem x k, ?_⟩
      unfold g
      rw [rv_pair, Nat.unpair_pair]
      by_cases hk : hlt t c k = true
      · have hsk : s ≤ k := hsmin k hk
        have hfg := fg_stable (hlt t c) s (fun j hj => hmono s j hj hs1) k hsk
        rw [if_pos hk, hfg]
        simp
        positivity
      · have hkD : k ≤ Nat.findGreatest (fun j => hlt t c j = false) s :=
          Nat.le_findGreatest (by by_contra hh; exact hk (hmono s k (by omega) hs1))
            (by simpa using hk)
        rw [if_neg hk]
        simp only [Int.cast_zero, zero_div, zero_sub, abs_neg]
        rw [abs_of_nonneg (by positivity)]
        apply one_div_le_one_div_of_le (by positivity)
        have : (k : ℝ) ≤ (Nat.findGreatest (fun j => hlt t c j = false) s : ℝ) := by
          exact_mod_cast hkD
        linarith
    rcases ht c _ continuousOn_const hrep with ⟨h1, _⟩ | ⟨_, hneg⟩
    · exact absurd (Part.mem_unique h1 h0) (by norm_num)
    · exact hneg (fun x _ => by positivity)
  · have hrep : OMA.S_mo_97152.Represents c (fun _ => 0) := by
      intro x k _
      refine ⟨_, hmem x k, ?_⟩
      have hk : ¬ hlt t c k = true := fun h => hex ⟨k, h⟩
      unfold g
      rw [rv_pair, Nat.unpair_pair]
      rw [if_neg hk]
      simp
      positivity
    rcases ht c _ continuousOn_const hrep with ⟨_, hpos⟩ | ⟨h0, _⟩
    · exact absurd (hpos 0 ⟨le_rfl, zero_le_one⟩) (lt_irrefl _)
    · obtain ⟨j, hj⟩ := evaln_complete.1 h0
      exact hex ⟨j, by simpa [hlt] using hj⟩
