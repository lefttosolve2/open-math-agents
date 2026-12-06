import OMAStatements.S_mo_97152

namespace OMA.X_mo_97152

open OMA.S_mo_97152 Nat.Partrec Nat.Partrec.Code Encodable

def P (c : Code) (t : ℕ) : Bool := (evaln t c 0).isSome

def found (c : Code) (k : ℕ) : ℕ := (List.range (k + 1)).findIdx (P c)

def G (c : Code) (n : ℕ) : ℕ :=
  Nat.pair (bif P c n.unpair.2 then encode (1 : ℤ) else encode (0 : ℤ)) (found c n.unpair.2)

lemma G_prim : Primrec₂ G := by
  have hk : Primrec (fun p : Code × ℕ => p.2.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)
  have hP : Primrec₂ P := by
    unfold P
    exact Primrec.option_isSome.comp
      (primrec_evaln.comp (Primrec.pair (Primrec.pair Primrec.snd Primrec.fst) (Primrec.const 0)))
  have hb : Primrec (fun p : Code × ℕ => P p.1 p.2.unpair.2) := hP.comp Primrec.fst hk
  have hf : Primrec (fun p : Code × ℕ => found p.1 p.2.unpair.2) := by
    unfold found
    exact Primrec.list_findIdx (Primrec.list_range.comp (Primrec.succ.comp hk))
      (hP.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
  unfold G
  exact Primrec₂.natPair.comp (Primrec.cond hb (Primrec.const _) (Primrec.const _)) hf

lemma exists_g : ∃ g : Code, ∀ c : Code, ∀ n, eval (curry g (encode c)) n = Part.some (G c n) := by
  have hF : Primrec (fun n : ℕ => G (Denumerable.ofNat Code n.unpair.1) n.unpair.2) :=
    G_prim.comp ((Primrec.ofNat Code).comp (Primrec.fst.comp Primrec.unpair))
      (Primrec.snd.comp Primrec.unpair)
  have hP : Nat.Partrec (fun n : ℕ => Part.some (G (Denumerable.ofNat Code n.unpair.1) n.unpair.2)) :=
    Partrec.nat_iff.1 hF.to_comp.partrec
  obtain ⟨g, hg⟩ := Code.exists_code.1 hP
  refine ⟨g, fun c n => ?_⟩
  rw [eval_curry, hg]
  simp

lemma halts_iff (c : Code) : (eval c 0).Dom ↔ ∃ t, P c t = true := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := evaln_complete.1 (Part.get_mem h)
    exact ⟨k, Option.isSome_iff_exists.2 ⟨_, hk⟩⟩
  · rintro ⟨t, ht⟩
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 ht
    exact Part.dom_iff_mem.2 ⟨x, evaln_sound hx⟩

lemma P_mono (c : Code) {t k : ℕ} (htk : t ≤ k) (h : P c t = true) : P c k = true := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h
  exact Option.isSome_iff_exists.2 ⟨x, evaln_mono htk hx⟩

open Classical in
noncomputable def val (c : Code) : ℝ :=
  if h : ∃ t, P c t = true then 1 / ((Nat.find h : ℝ) + 1) else 0

lemma found_eq (c : Code) (h : ∃ t, P c t = true) (k : ℕ) (hk : Nat.find h ≤ k) :
    found c k = Nat.find h := by
  unfold found
  rw [List.findIdx_eq (by simp only [List.length_range]; omega)]
  simp only [List.getElem_range]
  refine ⟨Nat.find_spec h, fun j hj => ?_⟩
  simpa using Nat.find_min h hj

lemma approx (c : Code) (k : ℕ) (n : ℕ) (hn : n.unpair.2 = k) :
    |rationalValue (G c n) - val c| ≤ 1 / ((k : ℝ) + 1) := by
  unfold rationalValue G
  rw [Nat.unpair_pair, hn]
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  by_cases hPk : P c k = true
  · have h : ∃ t, P c t = true := ⟨k, hPk⟩
    have hle : Nat.find h ≤ k := Nat.find_min' h hPk
    simp only [hPk, cond_true, Denumerable.ofNat_encode, found_eq c h k hle, val, dif_pos h]
    simp only [Int.cast_one, sub_self, abs_zero]
    positivity
  · have hPk' : P c k = false := by simpa using hPk
    simp only [hPk', cond_false, Denumerable.ofNat_encode, Int.cast_zero, zero_div, zero_sub, abs_neg]
    unfold val
    split_ifs with h
    · have hgt : k < Nat.find h := by
        by_contra hcon
        exact hPk (P_mono c (not_lt.1 hcon) (Nat.find_spec h))
      rw [abs_of_pos (by positivity)]
      apply one_div_le_one_div_of_le hk1
      have : (k : ℝ) + 1 ≤ (Nat.find h : ℝ) := by exact_mod_cast hgt
      linarith
    · simp only [abs_zero]; positivity

lemma represents (g : Code) (hg : ∀ c : Code, ∀ n, eval (curry g (encode c)) n = Part.some (G c n))
    (c : Code) : Represents (curry g (encode c)) (fun _ => val c) := by
  intro x k _
  refine ⟨G c (Nat.pair (encode x) k), by rw [hg]; exact Part.mem_some _, ?_⟩
  exact approx c k _ (by simp)

lemma val_pos_iff (c : Code) : (0 < val c) ↔ (eval c 0).Dom := by
  rw [halts_iff]
  unfold val
  split_ifs with h
  · simp only [h, iff_true]; positivity
  · simp [h]

end OMA.X_mo_97152

open OMA.S_mo_97152 OMA.X_mo_97152 Nat.Partrec Nat.Partrec.Code Encodable in
theorem OMA.solution : type_of% @OMA.S_mo_97152.main := by
  rintro ⟨tester, ht⟩
  obtain ⟨g, hg⟩ := exists_g
  classical
  let φ : Code →. ℕ := fun c => eval tester (encode (curry g (encode c)))
  have hφ : Partrec φ :=
    eval_part.comp (Computable.const tester)
      (Computable.encode.comp ((primrec₂_curry.comp (Primrec.const g) Primrec.encode).to_comp))
  let gg : Code → ℕ := fun c => if (eval c 0).Dom then 1 else 0
  have hmem : ∀ c, gg c ∈ φ c := by
    intro c
    have := ht (curry g (encode c)) (fun _ => val c) continuousOn_const (represents g hg c)
    by_cases hc : (eval c 0).Dom
    · simp only [gg, if_pos hc]
      rcases this with h1 | h2
      · exact h1.1
      · exact absurd (fun x _ => (val_pos_iff c).2 hc) h2.2
    · simp only [gg, if_neg hc]
      rcases this with h1 | h2
      · exact absurd ((val_pos_iff c).1 (h1.2 0 (by simp))) hc
      · exact h2.1
  have hgg : Computable gg := Partrec.of_eq_tot hφ hmem
  apply ComputablePred.halting_problem 0
  refine ComputablePred.computable_iff.2 ⟨fun c => decide (gg c = 1), ?_, ?_⟩
  · exact (Primrec.eq.decide.to_comp).comp hgg (Computable.const 1)
  · funext c
    by_cases hc : (eval c 0).Dom <;> simp [gg, hc]
