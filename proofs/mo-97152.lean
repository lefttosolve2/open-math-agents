import OMAStatements.S_mo_97152

open Nat.Partrec (Code)
open Nat.Partrec.Code

namespace OMA.S_mo_97152

lemma rv (z : ℤ) (N : ℕ) : rationalValue (Nat.pair (Encodable.encode z) N) = (z : ℝ) / (N + 1) := by
  rw [rationalValue, Nat.unpair_pair, Denumerable.ofNat_encode]

def g (t : Code) (p : Code × ℕ) : ℕ :=
  Option.casesOn (evaln p.2.unpair.2 t (Encodable.encode p.1)) (Nat.pair (Encodable.encode (0:ℤ)) 0)
    (fun r => Nat.pair (if r = 1 then Encodable.encode (-1:ℤ) else Encodable.encode (1:ℤ))
      (Nat.findGreatest (fun j => evaln j t (Encodable.encode p.1) = none) p.2.unpair.2))

lemma ev_prim (t : Code) {α : Type*} [Primcodable α] {k : α → ℕ} {c : α → Code}
    (hk : Primrec k) (hc : Primrec c) :
    Primrec fun a => evaln (k a) t (Encodable.encode (c a)) :=
  primrec_evaln.comp ((hk.pair (Primrec.const t)).pair (Primrec.encode.comp hc))

lemma g_prim (t : Code) : Primrec (g t) := by
  unfold g
  have hk : Primrec fun p : Code × ℕ => p.2.unpair.2 :=
    Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)
  refine Primrec.option_casesOn (ev_prim t hk Primrec.fst) (Primrec.const _) ?_
  refine Primrec₂.natPair.comp ?_ ?_
  · refine Primrec.ite ?_ (Primrec.const _) (Primrec.const _)
    exact Primrec.eq.comp Primrec.snd (Primrec.const 1)
  · refine Primrec.nat_findGreatest (hk.comp Primrec.fst) ?_
    refine Primrec.eq.comp ?_ (Primrec.const none)
    exact ev_prim t (c := fun a : ((Code × ℕ) × ℕ) × ℕ => a.1.1.1) Primrec.snd (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))

lemma exists_code (t : Code) : ∃ c : Code, c.eval = fun m => Part.some (g t (c, m)) := by
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.fixed_point₂
    (f := fun c m => Part.some (g t (c, m))) (g_prim t).to_comp.partrec
  exact ⟨c, hc⟩

end OMA.S_mo_97152

lemma evaln_zero' (t : Code) (e : ℕ) : evaln 0 t e = none := by
  cases h : evaln 0 t e with
  | none => rfl
  | some x => exact absurd (evaln_bound h) (Nat.not_lt_zero _)

theorem OMA.solution : type_of% @OMA.S_mo_97152.main := by
  open OMA.S_mo_97152 in
  rintro ⟨t, ht⟩
  obtain ⟨c, hc⟩ := exists_code t
  have key : ∀ (f : ℝ → ℝ), (∀ x : ℚ, ∀ k : ℕ,
      |rationalValue (g t (c, Nat.pair (Encodable.encode x) k)) - f x| ≤ 1 / ((k : ℝ) + 1)) →
      Represents c f := by
    intro f hf x k _
    refine ⟨g t (c, Nat.pair (Encodable.encode x) k), ?_, hf x k⟩
    rw [hc]; exact Part.mem_some _
  by_cases H : ∃ k, (evaln k t (Encodable.encode c)).isSome
  · classical
    let n := Nat.find H
    have hnspec : (evaln n t (Encodable.encode c)).isSome := Nat.find_spec H
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hnspec
    have hn0 : n ≠ 0 := by
      intro h0; rw [h0, evaln_zero'] at hr; cases hr
    obtain ⟨N, hN⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
    have hlt : ∀ k < n, evaln k t (Encodable.encode c) = none := by
      intro k hk
      have := Nat.find_min H hk
      simpa using this
    have hge : ∀ k, n ≤ k → evaln k t (Encodable.encode c) = some r := by
      intro k hk; exact evaln_mono hk hr
    have hfg : ∀ k, n ≤ k →
        Nat.findGreatest (fun j => evaln j t (Encodable.encode c) = none) k = N := by
      intro k hk
      rw [Nat.findGreatest_eq_iff]
      refine ⟨by omega, fun _ => hlt N (by omega), ?_⟩
      intro j hj hjk hjn
      rw [hge j (by omega)] at hjn; cases hjn
    have hreval : r ∈ t.eval (Encodable.encode c) := evaln_sound hr
    set s : ℤ := if r = 1 then -1 else 1 with hs
    have hrep : Represents c (fun _ => (s : ℝ) / ((N : ℝ) + 1)) := by
      apply key
      intro x k
      by_cases hk : k < n
      · have : g t (c, Nat.pair (Encodable.encode x) k) = Nat.pair (Encodable.encode (0:ℤ)) 0 := by
          simp only [g, Nat.unpair_pair, hlt k hk]
        rw [this, rv]
        have hkN : (k : ℝ) + 1 ≤ (N : ℝ) + 1 := by
          have : k ≤ N := by omega
          exact_mod_cast Nat.succ_le_succ this
        have hpos : (0:ℝ) < (k:ℝ) + 1 := by positivity
        have : |(s:ℝ)| = 1 := by
          rw [hs]; split_ifs <;> simp
        simp only [Int.cast_zero, zero_div, zero_sub, abs_neg, abs_div, this]
        rw [abs_of_pos (by positivity : (0:ℝ) < (N:ℝ) + 1)]
        exact one_div_le_one_div_of_le hpos hkN
      · have hk' : n ≤ k := by omega
        have : g t (c, Nat.pair (Encodable.encode x) k) = Nat.pair (Encodable.encode s) N := by
          simp only [g, Nat.unpair_pair, hge k hk', hfg k hk', hs]
          split_ifs <;> rfl
        rw [this, rv]
        simp only [sub_self, abs_zero]
        positivity
    rcases ht c _ continuousOn_const hrep with ⟨h1, hpos⟩ | ⟨h0, hnpos⟩
    · have : (1:ℕ) = r := Part.mem_unique h1 hreval
      have hp := hpos 0 (by simp)
      rw [hs, if_pos this.symm] at hp
      have : (0:ℝ) < (N:ℝ) + 1 := by positivity
      simp only [Int.cast_neg, Int.cast_one] at hp
      have := div_neg_of_neg_of_pos (by norm_num : (-1:ℝ) < 0) this
      linarith
    · have : (0:ℕ) = r := Part.mem_unique h0 hreval
      apply hnpos
      intro x _
      rw [hs, if_neg (by omega)]
      simp only [Int.cast_one]
      positivity
  · simp only [not_exists] at H
    have hnone : ∀ k, evaln k t (Encodable.encode c) = none := by
      intro k; simpa using H k
    have hrep : Represents c (fun _ => 0) := by
      apply key
      intro x k
      have : g t (c, Nat.pair (Encodable.encode x) k) = Nat.pair (Encodable.encode (0:ℤ)) 0 := by
        simp only [g, Nat.unpair_pair, hnone k]
      rw [this, rv]
      simp only [Int.cast_zero, zero_div, sub_zero, abs_zero]
      positivity
    have hmem : ∀ r, r ∈ t.eval (Encodable.encode c) → False := by
      intro r hr
      obtain ⟨k, hk⟩ := evaln_complete.mp hr
      rw [hnone k] at hk; cases hk
    rcases ht c _ continuousOn_const hrep with ⟨h1, _⟩ | ⟨h0, _⟩
    · exact hmem _ h1
    · exact hmem _ h0
