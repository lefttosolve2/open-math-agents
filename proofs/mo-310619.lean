import OMAStatements.S_mo_310619

open OMA.S_mo_310619

namespace OMA.P_mo_310619

section StrongExchange

variable {S W : Type*} [Group W] {M : CoxeterMatrix S} (cs : CoxeterSystem M W)

private noncomputable def permSimple (i : S) : Equiv.Perm (W × ZMod 2) := by
  classical
  exact
    { toFun := fun p => (cs.simple i * p.1 * cs.simple i, p.2 + if p.1 = cs.simple i then 1 else 0)
      invFun := fun p => (cs.simple i * p.1 * cs.simple i, p.2 + if p.1 = cs.simple i then 1 else 0)
      left_inv := fun ⟨t, e⟩ => by
        have h1 : cs.simple i * (cs.simple i * t * cs.simple i) * cs.simple i = t := by
          simp [mul_assoc]
        have h2 : (cs.simple i * t * cs.simple i = cs.simple i) ↔ t = cs.simple i := by
          constructor
          · intro h
            calc t = cs.simple i * (cs.simple i * t * cs.simple i) * cs.simple i := h1.symm
              _ = cs.simple i * cs.simple i * cs.simple i := by rw [h]
              _ = cs.simple i := by simp [mul_assoc]
          · rintro rfl
            simp [mul_assoc]
        ext
        · exact h1
        · simp only [h2, add_assoc]
          split_ifs <;> simp [CharTwo.add_self_eq_zero]
      right_inv := fun ⟨t, e⟩ => by
        have h1 : cs.simple i * (cs.simple i * t * cs.simple i) * cs.simple i = t := by
          simp [mul_assoc]
        have h2 : (cs.simple i * t * cs.simple i = cs.simple i) ↔ t = cs.simple i := by
          constructor
          · intro h
            calc t = cs.simple i * (cs.simple i * t * cs.simple i) * cs.simple i := h1.symm
              _ = cs.simple i * cs.simple i * cs.simple i := by rw [h]
              _ = cs.simple i := by simp [mul_assoc]
          · rintro rfl
            simp [mul_assoc]
        ext
        · exact h1
        · simp only [h2, add_assoc]
          split_ifs <;> simp [CharTwo.add_self_eq_zero] }

private noncomputable def permWord : List S → Equiv.Perm (W × ZMod 2)
  | [] => 1
  | i :: ω => permSimple cs i * permWord ω

private lemma permWord_apply [DecidableEq W] (ω : List S) (t : W) (e : ZMod 2) :
    permWord cs ω (t, e) =
      (cs.wordProd ω * t * (cs.wordProd ω)⁻¹, e + ((cs.rightInvSeq ω).count t : ZMod 2)) := by
  induction ω generalizing t e with
  | nil =>
    simp [permWord, CoxeterSystem.wordProd_nil, CoxeterSystem.rightInvSeq_nil]
  | cons i ω ih =>
    simp only [permWord, Equiv.Perm.coe_mul, Function.comp_apply, ih, permSimple,
      Equiv.coe_fn_mk, CoxeterSystem.wordProd_cons, CoxeterSystem.rightInvSeq,
      List.count_cons, mul_inv_rev, CoxeterSystem.inv_simple]
    have hconj : cs.wordProd ω * t * (cs.wordProd ω)⁻¹ = cs.simple i ↔
        t = (cs.wordProd ω)⁻¹ * cs.simple i * cs.wordProd ω := by
      constructor
      · intro h
        calc t = (cs.wordProd ω)⁻¹ * (cs.wordProd ω * t * (cs.wordProd ω)⁻¹) * cs.wordProd ω := by
              group
          _ = (cs.wordProd ω)⁻¹ * cs.simple i * cs.wordProd ω := by rw [h]
      · rintro rfl
        group
    ext
    · group
    · simp only [beq_iff_eq, eq_comm (a := (cs.wordProd ω)⁻¹ * cs.simple i * cs.wordProd ω),
        ← hconj]
      split_ifs <;> push_cast <;> ring

private lemma alternatingWord_two_mul_add_one (i j : S) (m k : ℕ) :
    cs.wordProd (CoxeterSystem.alternatingWord i j (2 * (k + m) + 1)) =
      cs.wordProd (CoxeterSystem.alternatingWord i j (2 * k + 1)) *
        (cs.simple i * cs.simple j) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : 2 * (k + (m + 1)) + 1 = (2 * (k + m) + 1) + 1 + 1 := by omega
    rw [h1, CoxeterSystem.alternatingWord_succ, CoxeterSystem.wordProd_concat,
      CoxeterSystem.alternatingWord_succ, CoxeterSystem.wordProd_concat]
    rw [ih, pow_succ]
    simp only [mul_assoc]

private lemma permSimple_pow_eq_permWord (i j : S) (m : ℕ) :
    (permSimple cs i * permSimple cs j) ^ m =
      permWord cs (CoxeterSystem.alternatingWord i j (2 * m)) := by
  induction m with
  | zero =>
    simp [permWord, CoxeterSystem.alternatingWord]
  | succ m ih =>
    have h1 : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    rw [pow_succ', ih, h1, CoxeterSystem.alternatingWord_succ',
      CoxeterSystem.alternatingWord_succ']
    have hev : Even (2 * m) := even_two_mul m
    have hodd : ¬ Even (2 * m + 1) := by
      rw [Nat.even_add_one]
      exact not_not.mpr hev
    simp only [hodd, hev, ↓reduceIte, permWord, mul_assoc]

private lemma wordProd_alternatingWord_two_mul (i j : S) (m : ℕ) :
    cs.wordProd (CoxeterSystem.alternatingWord i j (2 * m)) = (cs.simple i * cs.simple j) ^ m := by
  induction m with
  | zero => simp [CoxeterSystem.alternatingWord]
  | succ m ih =>
    have h1 : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    rw [h1, CoxeterSystem.alternatingWord_succ', CoxeterSystem.alternatingWord_succ']
    have hev : Even (2 * m) := even_two_mul m
    have hodd : ¬ Even (2 * m + 1) := by
      rw [Nat.even_add_one]
      exact not_not.mpr hev
    simp only [hodd, hev, ↓reduceIte, CoxeterSystem.wordProd_cons, ih, pow_succ', mul_assoc]

private lemma reverse_alternatingWord_two_mul (i j : S) (m : ℕ) :
    (CoxeterSystem.alternatingWord i j (2 * m)).reverse =
      CoxeterSystem.alternatingWord j i (2 * m) := by
  induction m with
  | zero => simp [CoxeterSystem.alternatingWord]
  | succ m ih =>
    have h1 : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    rw [h1]
    have hev : Even (2 * m) := even_two_mul m
    have hodd : ¬ Even (2 * m + 1) := by
      rw [Nat.even_add_one]
      exact not_not.mpr hev
    rw [CoxeterSystem.alternatingWord_succ', CoxeterSystem.alternatingWord_succ']
    simp only [hodd, hev, ↓reduceIte, List.reverse_cons, ih]
    rw [CoxeterSystem.alternatingWord_succ, CoxeterSystem.alternatingWord_succ]
    simp [List.concat_eq_append, List.append_assoc]

private lemma isLiftable_permSimple : CoxeterMatrix.IsLiftable M (permSimple cs) := by
  classical
  intro i j
  rw [permSimple_pow_eq_permWord]
  apply Equiv.Perm.ext
  rintro ⟨t, e⟩
  apply Prod.ext
  · simp only [permWord_apply, wordProd_alternatingWord_two_mul,
      cs.simple_mul_simple_pow, one_mul, inv_one, mul_one, Equiv.Perm.one_apply]
  · simp only [permWord_apply, Equiv.Perm.one_apply]
    set m := M i j
    set ω := CoxeterSystem.alternatingWord i j (2 * m)
    have hrev : cs.rightInvSeq ω = (cs.leftInvSeq (CoxeterSystem.alternatingWord j i (2 * m))).reverse := by
      rw [← reverse_alternatingWord_two_mul i j m, ← cs.rightInvSeq_reverse, List.reverse_reverse]
    set L := cs.leftInvSeq (CoxeterSystem.alternatingWord j i (2 * m))
    have hLlen : L.length = 2 * m := by
      simp [L, cs.length_leftInvSeq, CoxeterSystem.length_alternatingWord]
    have hsplit : L.take m = L.drop m := by
      apply List.ext_getElem
      · simp [hLlen]; omega
      · intro k hk1 hk2
        have hk : k < m := by simp [hLlen] at hk1; omega
        rw [List.getElem_take, List.getElem_drop]
        have hlt1 : k < 2 * m := by omega
        have hlt2 : m + k < 2 * m := by omega
        have h1 := cs.getElem_leftInvSeq_alternatingWord j i m k hlt1
        have h2 := cs.getElem_leftInvSeq_alternatingWord j i m (m + k) hlt2
        dsimp only [L]
        rw [h1, h2]
        have hcomm : m + k = k + m := Nat.add_comm m k
        rw [hcomm, alternatingWord_two_mul_add_one cs i j m k]
        dsimp only [m]
        rw [cs.simple_mul_simple_pow, mul_one]
    have hcount : L.count t = 2 * (L.take m).count t := by
      conv_lhs => rw [← List.take_append_drop m L, ← hsplit, List.count_append]
      omega
    have hrcount : (cs.rightInvSeq ω).count t = 2 * (L.take m).count t := by
      rw [hrev, List.count_reverse, hcount]
    rw [hrcount]
    have htwo : (2 : ZMod 2) = 0 := rfl
    push_cast
    simp [htwo]

private noncomputable def invAction : W →* Equiv.Perm (W × ZMod 2) :=
  cs.lift ⟨permSimple cs, isLiftable_permSimple cs⟩

private lemma invAction_simple (i : S) : invAction cs (cs.simple i) = permSimple cs i :=
  cs.lift_apply_simple (isLiftable_permSimple cs) i

private lemma invAction_wordProd (ω : List S) :
    invAction cs (cs.wordProd ω) = permWord cs ω := by
  induction ω with
  | nil => simp [permWord, CoxeterSystem.wordProd_nil]
  | cons i ω ih =>
    simp [permWord, CoxeterSystem.wordProd_cons, map_mul, invAction_simple, ih]

private lemma invAction_fst (w t : W) (e : ZMod 2) :
    (invAction cs w (t, e)).1 = w * t * w⁻¹ := by
  classical
  obtain ⟨ω, _, rfl⟩ := cs.exists_isReduced w
  rw [invAction_wordProd, permWord_apply]

private lemma invAction_snd_add (w t : W) (e : ZMod 2) :
    (invAction cs w (t, e)).2 = e + (invAction cs w (t, 0)).2 := by
  classical
  obtain ⟨ω, _, rfl⟩ := cs.exists_isReduced w
  simp [invAction_wordProd, permWord_apply]

private lemma invAction_wordProd_snd [DecidableEq W] (ω : List S) (t : W) :
    (invAction cs (cs.wordProd ω) (t, 0)).2 = ((cs.rightInvSeq ω).count t : ZMod 2) := by
  simp [invAction_wordProd, permWord_apply]

private lemma invAction_reflection {t : W} (ht : cs.IsReflection t) :
    invAction cs t (t, 0) = (t, 1) := by
  rcases ht with ⟨w, i, rfl⟩
  have h1 : invAction cs (w⁻¹) (w * cs.simple i * w⁻¹, 0) =
      (cs.simple i, (invAction cs (w⁻¹) (w * cs.simple i * w⁻¹, 0)).2) := by
    ext
    · rw [invAction_fst]; group
    · rfl
  set c := (invAction cs (w⁻¹) (w * cs.simple i * w⁻¹, 0)).2
  have h2 : invAction cs w (cs.simple i, c) = (w * cs.simple i * w⁻¹, 0) := by
    calc invAction cs w (cs.simple i, c)
        = invAction cs w (invAction cs w⁻¹ (w * cs.simple i * w⁻¹, 0)) := by rw [← h1]
      _ = (invAction cs w * invAction cs w⁻¹) (w * cs.simple i * w⁻¹, 0) := rfl
      _ = invAction cs (w * w⁻¹) (w * cs.simple i * w⁻¹, 0) := by rw [← map_mul]
      _ = (w * cs.simple i * w⁻¹, 0) := by simp
  have h3 : (invAction cs w (cs.simple i, 0)).2 + c = 0 := by
    have := congrArg Prod.snd h2
    rw [invAction_snd_add] at this
    simpa [add_comm] using this
  have hstep : invAction cs (w * cs.simple i * w⁻¹) (w * cs.simple i * w⁻¹, 0) =
      invAction cs w (invAction cs (cs.simple i) (invAction cs w⁻¹ (w * cs.simple i * w⁻¹, 0))) := by
    simp [map_mul, Equiv.Perm.coe_mul]
  rw [hstep, h1, invAction_simple]
  have hsim : permSimple cs i (cs.simple i, c) = (cs.simple i, c + 1) := by
    simp [permSimple, mul_assoc]
  rw [hsim]
  ext
  · rw [invAction_fst]
  · rw [invAction_snd_add]
    calc c + 1 + (invAction cs w (cs.simple i, 0)).2
        = ((invAction cs w (cs.simple i, 0)).2 + c) + 1 := by ring
      _ = 1 := by rw [h3, zero_add]

private lemma isRightInversion_of_invAction_eq_one {w t : W}
    (h : (invAction cs w (t, 0)).2 = 1) : cs.IsRightInversion w t := by
  classical
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  rw [invAction_wordProd_snd] at h
  have hne : (cs.rightInvSeq ω).count t ≠ 0 := by
    intro h0
    rw [h0] at h
    exact (zero_ne_one (α := ZMod 2)) (by simpa using h)
  have hmem : t ∈ cs.rightInvSeq ω := List.count_pos_iff.mp (Nat.pos_of_ne_zero hne)
  exact cs.isRightInversion_of_mem_rightInvSeq hω hmem

private lemma invAction_eq_one_iff_isRightInversion {w t : W} (ht : cs.IsReflection t) :
    (invAction cs w (t, 0)).2 = 1 ↔ cs.IsRightInversion w t := by
  constructor
  · exact isRightInversion_of_invAction_eq_one cs
  · intro hinv
    by_contra hne
    have h0 : (invAction cs w (t, 0)).2 = 0 := by
      generalize hx : (invAction cs w (t, 0)).2 = x at hne ⊢
      fin_cases x
      · rfl
      · exact absurd rfl hne
    have hwt : (invAction cs (w * t) (t, 0)).2 = 1 := by
      rw [map_mul, Equiv.Perm.coe_mul, Function.comp_apply, invAction_reflection cs ht,
        invAction_snd_add, h0, add_zero]
    have hinv2 : cs.IsRightInversion (w * t) t := isRightInversion_of_invAction_eq_one cs hwt
    have hlt1 : cs.length (w * t) < cs.length w := hinv.2
    have hlt2 : cs.length (w * t * t) < cs.length (w * t) := hinv2.2
    rw [mul_assoc, ht.mul_self, mul_one] at hlt2
    omega

lemma strong_exchange_right {ω : List S} {t : W}
    (h : cs.IsRightInversion (cs.wordProd ω) t) :
    ∃ j < ω.length, cs.wordProd (ω.eraseIdx j) = cs.wordProd ω * t := by
  classical
  have h1 : (invAction cs (cs.wordProd ω) (t, 0)).2 = 1 :=
    (invAction_eq_one_iff_isRightInversion cs h.1).mpr h
  rw [invAction_wordProd_snd] at h1
  have hne : (cs.rightInvSeq ω).count t ≠ 0 := by
    intro h0
    rw [h0] at h1
    exact (zero_ne_one (α := ZMod 2)) (by simpa using h1)
  have hmem : t ∈ cs.rightInvSeq ω := List.count_pos_iff.mp (Nat.pos_of_ne_zero hne)
  rw [List.mem_iff_getElem] at hmem
  rcases hmem with ⟨j, hj, hget⟩
  have hj' : j < ω.length := by simpa [cs.length_rightInvSeq] using hj
  refine ⟨j, hj', ?_⟩
  have hgd : (cs.rightInvSeq ω).getD j 1 = t := by
    rw [List.getD_eq_getElem (cs.rightInvSeq ω) 1 hj, hget]
  rw [← hgd, cs.wordProd_mul_getD_rightInvSeq]

lemma strong_exchange_left {ω : List S} {t : W}
    (h : cs.IsLeftInversion (cs.wordProd ω) t) :
    ∃ j < ω.length, cs.wordProd (ω.eraseIdx j) = t * cs.wordProd ω := by
  have hinv : cs.IsRightInversion (cs.wordProd ω.reverse) t := by
    rw [cs.wordProd_reverse]
    exact cs.isRightInversion_inv_iff.mpr h
  obtain ⟨j, hj, heq⟩ := strong_exchange_right cs hinv
  have hj' : j < ω.length := by simpa using hj
  refine ⟨ω.length - 1 - j, by omega, ?_⟩
  have hrev_erase : (ω.reverse.eraseIdx j).reverse = ω.eraseIdx (ω.length - 1 - j) := by
    apply List.ext_getElem
    · rw [List.length_reverse, List.length_eraseIdx_of_lt hj, List.length_reverse,
        List.length_eraseIdx_of_lt (by omega)]
    · intro k hk1 hk2
      rw [List.getElem_reverse]
      have hlen_er : (ω.reverse.eraseIdx j).length = ω.length - 1 := by
        rw [List.length_eraseIdx_of_lt hj, List.length_reverse]
      have hk1' : k < ω.length - 1 := by simp [hlen_er] at hk1; exact hk1
      rw [List.getElem_eraseIdx, List.getElem_eraseIdx]
      split_ifs with h1 h2 h2
      · simp only [hlen_er] at h1 h2; omega
      · rw [List.getElem_reverse]; congr 1; simp only [List.length_reverse, hlen_er] at h1 h2 ⊢; omega
      · rw [List.getElem_reverse]; congr 1; simp only [List.length_reverse, hlen_er] at h1 h2 ⊢; omega
      · simp only [hlen_er] at h1 h2; omega
  calc cs.wordProd (ω.eraseIdx (ω.length - 1 - j))
      = cs.wordProd (ω.reverse.eraseIdx j).reverse := by rw [hrev_erase]
    _ = (cs.wordProd (ω.reverse.eraseIdx j))⁻¹ := cs.wordProd_reverse _
    _ = (cs.wordProd ω.reverse * t)⁻¹ := by rw [heq]
    _ = t⁻¹ * (cs.wordProd ω.reverse)⁻¹ := mul_inv_rev _ _
    _ = t * cs.wordProd ω := by rw [h.1.inv, cs.wordProd_reverse, inv_inv]

lemma deletion_exists_isReduced_sublist (ω : List S) :
    ∃ a : List S, cs.IsReduced a ∧ a.Sublist ω ∧ cs.wordProd a = cs.wordProd ω := by
  induction hn : ω.length using Nat.strong_induction_on generalizing ω with
  | h n ih =>
    by_cases hred : cs.IsReduced ω
    · exact ⟨ω, hred, List.Sublist.refl ω, rfl⟩
    · have hlt : cs.length (cs.wordProd ω) < ω.length :=
        lt_of_le_of_ne (cs.length_wordProd_le ω) hred
      have hex : ∃ k < ω.length, ¬ cs.IsReduced (ω.take (k + 1)) ∧ cs.IsReduced (ω.take k) := by
        have hnot : ∃ k ≤ ω.length, ¬ cs.IsReduced (ω.take k) :=
          ⟨ω.length, le_rfl, by simpa using hred⟩
        classical
        let k0 := Nat.find hnot
        have hk0_spec : k0 ≤ ω.length ∧ ¬ cs.IsReduced (ω.take k0) := Nat.find_spec hnot
        have hk0_pos : 0 < k0 := by
          by_contra h0
          have hk0_zero : k0 = 0 := by omega
          apply hk0_spec.2
          simp [hk0_zero, CoxeterSystem.IsReduced]
        refine ⟨k0 - 1, by omega, ?_, ?_⟩
        · have hk0_eq : k0 - 1 + 1 = k0 := by omega
          rw [hk0_eq]
          exact hk0_spec.2
        · have hmin := Nat.find_min hnot (show k0 - 1 < k0 by omega)
          push Not at hmin
          exact hmin (by omega)
      rcases hex with ⟨k, hk, hnotred, hredk⟩
      set p := ω.take k
      set i := ω[k]'hk
      have htake : ω.take (k + 1) = p ++ [i] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hk]
        simp [p, i]
      have hdesc : cs.IsRightDescent (cs.wordProd p) i := by
        rw [CoxeterSystem.IsRightDescent]
        have hlenp : cs.length (cs.wordProd p) = k := by
          rw [hredk.eq, List.length_take_of_le (le_of_lt hk)]
        have hle : cs.length (cs.wordProd (p ++ [i])) ≤ k + 1 := by
          calc cs.length (cs.wordProd (p ++ [i])) ≤ (p ++ [i]).length := cs.length_wordProd_le _
            _ = k + 1 := by simp [p, List.length_take_of_le (le_of_lt hk)]
        have hne : cs.length (cs.wordProd (p ++ [i])) ≠ k + 1 := by
          intro heq
          apply hnotred
          rw [htake, CoxeterSystem.IsReduced, heq]
          simp [p, List.length_take_of_le (le_of_lt hk)]
        rw [cs.wordProd_append, cs.wordProd_singleton] at hle hne
        have hstep := cs.length_mul_simple (cs.wordProd p) i
        omega
      have hinv : cs.IsRightInversion (cs.wordProd p) (cs.simple i) :=
        (cs.isRightInversion_simple_iff_isRightDescent _ _).mpr hdesc
      obtain ⟨j, hj, hj_eq⟩ := strong_exchange_right cs hinv
      set ω' := p.eraseIdx j ++ ω.drop (k + 1)
      have hprod' : cs.wordProd ω' = cs.wordProd ω := by
        calc cs.wordProd ω'
            = cs.wordProd (p.eraseIdx j) * cs.wordProd (ω.drop (k + 1)) := cs.wordProd_append _ _
          _ = (cs.wordProd p * cs.simple i) * cs.wordProd (ω.drop (k + 1)) := by rw [hj_eq]
          _ = cs.wordProd (ω.take (k + 1)) * cs.wordProd (ω.drop (k + 1)) := by
                rw [htake, cs.wordProd_append, cs.wordProd_singleton]
          _ = cs.wordProd (ω.take (k + 1) ++ ω.drop (k + 1)) := (cs.wordProd_append _ _).symm
          _ = cs.wordProd ω := by rw [List.take_append_drop]
      have hsub' : ω'.Sublist ω := by
        have h1 : (p.eraseIdx j).Sublist p := List.eraseIdx_sublist p j
        have h2 : p.Sublist (ω.take (k + 1)) := by
          rw [htake]
          exact List.sublist_append_left p [i]
        have h3 : (p.eraseIdx j ++ ω.drop (k + 1)).Sublist (ω.take (k + 1) ++ ω.drop (k + 1)) :=
          List.Sublist.append (h1.trans h2) (List.Sublist.refl _)
        rwa [List.take_append_drop] at h3
      have hlen' : ω'.length < n := by
        rw [← hn]
        simp only [ω', List.length_append, List.length_eraseIdx_of_lt hj,
          List.length_drop, p, List.length_take_of_le (le_of_lt hk)]
        omega
      obtain ⟨a, ha_red, ha_sub, ha_prod⟩ := ih ω'.length hlen' ω' rfl
      exact ⟨a, ha_red, ha_sub.trans hsub', ha_prod.trans hprod'⟩

lemma exists_isReduced_concat_of_isRightDescent {w : W} {i : S} (h : cs.IsRightDescent w i) :
    ∃ b : List S, cs.IsReduced (b ++ [i]) ∧ cs.wordProd (b ++ [i]) = w := by
  obtain ⟨b, hb_red, hb_eq⟩ := cs.exists_isReduced (w * cs.simple i)
  refine ⟨b, ?_, ?_⟩
  · rw [CoxeterSystem.IsReduced, cs.wordProd_append, cs.wordProd_singleton, ← hb_eq,
      mul_assoc, cs.simple_mul_simple_self, mul_one, List.length_append, List.length_singleton]
    have hlen : cs.length (w * cs.simple i) + 1 = cs.length w := cs.isRightDescent_iff.mp h
    have hb_len : cs.length (w * cs.simple i) = b.length := by rw [hb_eq]; exact hb_red.eq
    omega
  · rw [cs.wordProd_append, cs.wordProd_singleton, ← hb_eq, mul_assoc,
      cs.simple_mul_simple_self, mul_one]

lemma exists_isReduced_cons_of_isLeftDescent {w : W} {i : S} (h : cs.IsLeftDescent w i) :
    ∃ b : List S, cs.IsReduced (i :: b) ∧ cs.wordProd (i :: b) = w := by
  obtain ⟨b, hb_red, hb_eq⟩ := cs.exists_isReduced (cs.simple i * w)
  refine ⟨b, ?_, ?_⟩
  · rw [CoxeterSystem.IsReduced, cs.wordProd_cons, ← hb_eq, ← mul_assoc,
      cs.simple_mul_simple_self, one_mul, List.length_cons]
    have hlen : cs.length (cs.simple i * w) + 1 = cs.length w := cs.isLeftDescent_iff.mp h
    have hb_len : cs.length (cs.simple i * w) = b.length := by rw [hb_eq]; exact hb_red.eq
    omega
  · rw [cs.wordProd_cons, ← hb_eq, ← mul_assoc, cs.simple_mul_simple_self, one_mul]

lemma isReduced_append_left {a b : List S} (h : cs.IsReduced (a ++ b)) : cs.IsReduced a := by
  have := h.take a.length
  simpa using this

lemma isReduced_append_right {a b : List S} (h : cs.IsReduced (a ++ b)) : cs.IsReduced b := by
  have := h.drop a.length
  simpa using this

lemma isReduced_cons_tail {i : S} {b : List S} (h : cs.IsReduced (i :: b)) : cs.IsReduced b := by
  have := h.drop 1
  simpa using this

lemma exchange_left_right {w : W} {k i : S}
    (hk : cs.IsLeftDescent w k) (hi : cs.IsRightDescent w i)
    (hne : cs.simple k * w ≠ w * cs.simple i) :
    cs.IsLeftDescent (w * cs.simple i) k ∧ cs.IsRightDescent (cs.simple k * w) i := by
  obtain ⟨b, hb_red, hb_eq⟩ := exists_isReduced_concat_of_isRightDescent cs hi
  have hinv : cs.IsLeftInversion (cs.wordProd (b ++ [i])) (cs.simple k) := by
    rw [hb_eq]
    exact (cs.isLeftInversion_simple_iff_isLeftDescent w k).mpr hk
  obtain ⟨j, hj, hj_eq⟩ := strong_exchange_left cs hinv
  have hj_lt : j < b.length := by
    have hj_le : j ≤ b.length := by simp at hj; omega
    rcases lt_or_eq_of_le hj_le with hlt | rfl
    · exact hlt
    · exfalso
      have her : (b ++ [i]).eraseIdx b.length = b := by
        rw [List.eraseIdx_append_of_length_le (le_rfl)]
        simp
      rw [her, hb_eq] at hj_eq
      have hbw : cs.wordProd b = w * cs.simple i := by
        rw [← hb_eq, cs.wordProd_append, cs.wordProd_singleton, mul_assoc,
          cs.simple_mul_simple_self, mul_one]
      exact hne (hj_eq.symm.trans hbw)
  have her : (b ++ [i]).eraseIdx j = b.eraseIdx j ++ [i] :=
    List.eraseIdx_append_of_lt_length hj_lt [i]
  rw [her, cs.wordProd_append, cs.wordProd_singleton, hb_eq] at hj_eq
  have hbw : cs.wordProd b = w * cs.simple i := by
    rw [← hb_eq, cs.wordProd_append, cs.wordProd_singleton, mul_assoc,
      cs.simple_mul_simple_self, mul_one]
  have hbred : cs.IsReduced b := isReduced_append_left cs hb_red
  have hlen_b : cs.length (w * cs.simple i) = b.length := by
    rw [← hbw]; exact hbred.eq
  have hskwi : cs.simple k * (w * cs.simple i) = cs.wordProd (b.eraseIdx j) := by
    calc cs.simple k * (w * cs.simple i)
        = (cs.simple k * w) * cs.simple i := (mul_assoc _ _ _).symm
      _ = (cs.wordProd (b.eraseIdx j) * cs.simple i) * cs.simple i := by rw [← hj_eq]
      _ = cs.wordProd (b.eraseIdx j) := by rw [mul_assoc, cs.simple_mul_simple_self, mul_one]
  have hlen_le : cs.length (cs.simple k * (w * cs.simple i)) ≤ b.length - 1 := by
    rw [hskwi]
    calc cs.length (cs.wordProd (b.eraseIdx j))
        ≤ (b.eraseIdx j).length := cs.length_wordProd_le _
      _ = b.length - 1 := List.length_eraseIdx_of_lt hj_lt
  have hleft : cs.IsLeftDescent (w * cs.simple i) k := by
    rw [CoxeterSystem.IsLeftDescent]
    omega
  have hright : cs.IsRightDescent (cs.simple k * w) i := by
    rw [CoxeterSystem.IsRightDescent, mul_assoc]
    have hlen_skw : cs.length (cs.simple k * w) = b.length := by
      have h1 := cs.isLeftDescent_iff.mp hk
      have h2 := cs.isRightDescent_iff.mp hi
      omega
    omega
  exact ⟨hleft, hright⟩

lemma not_exchange_left_right {w : W} {k i : S}
    (hk : ¬ cs.IsLeftDescent w k) (hi : ¬ cs.IsRightDescent w i)
    (hne : cs.simple k * w ≠ w * cs.simple i) :
    ¬ cs.IsLeftDescent (w * cs.simple i) k ∧ ¬ cs.IsRightDescent (cs.simple k * w) i := by
  constructor
  · intro h
    have hi' : cs.IsRightDescent (w * cs.simple i) i :=
      cs.isRightDescent_iff_not_isRightDescent_mul.mpr (by simpa [mul_assoc] using hi)
    have hne' : cs.simple k * (w * cs.simple i) ≠ (w * cs.simple i) * cs.simple i := by
      intro heq
      apply hne
      calc cs.simple k * w = (cs.simple k * (w * cs.simple i)) * cs.simple i := by
            simp [mul_assoc]
        _ = ((w * cs.simple i) * cs.simple i) * cs.simple i := by rw [heq]
        _ = w * cs.simple i := by simp [mul_assoc]
    have hres := (exchange_left_right cs h hi' hne').1
    simp at hres
    exact hk hres
  · intro h
    have hk' : cs.IsLeftDescent (cs.simple k * w) k :=
      cs.isLeftDescent_iff_not_isLeftDescent_mul.mpr (by simpa [mul_assoc] using hk)
    have hne' : cs.simple k * (cs.simple k * w) ≠ (cs.simple k * w) * cs.simple i := by
      intro heq
      apply hne
      calc cs.simple k * w = (cs.simple k * w * cs.simple i) * cs.simple i := by
            simp [mul_assoc]
        _ = (cs.simple k * (cs.simple k * w)) * cs.simple i := by rw [← heq]
        _ = w * cs.simple i := by simp [← mul_assoc]
    have hres := (exchange_left_right cs hk' h hne').2
    simp at hres
    exact hi hres

lemma exchange_left_not_right {w : W} {k i : S}
    (hk : cs.IsLeftDescent w k) (hi : ¬ cs.IsRightDescent w i) :
    cs.IsLeftDescent (w * cs.simple i) k ∧ ¬ cs.IsRightDescent (cs.simple k * w) i := by
  constructor
  · have h1 := cs.isLeftDescent_iff.mp hk
    have h2 := cs.not_isRightDescent_iff.mp hi
    have h3 : cs.length (cs.simple k * (w * cs.simple i)) ≤ cs.length (cs.simple k * w) + 1 := by
      rw [← mul_assoc]
      calc cs.length (cs.simple k * w * cs.simple i)
          ≤ cs.length (cs.simple k * w) + cs.length (cs.simple i) := cs.length_mul_le _ _
        _ = cs.length (cs.simple k * w) + 1 := by rw [cs.length_simple]
    rw [CoxeterSystem.IsLeftDescent]
    omega
  · intro hr
    have h1 := cs.isLeftDescent_iff.mp hk
    have h2 := cs.not_isRightDescent_iff.mp hi
    have h3 := cs.isRightDescent_iff.mp hr
    have h4 : cs.length (w * cs.simple i) ≤ cs.length (cs.simple k * w * cs.simple i) + 1 := by
      have := cs.length_le_length_mul_add_left (cs.simple k) (w * cs.simple i)
      rw [cs.length_simple, ← mul_assoc] at this
      exact this
    omega

lemma exchange_not_left_right {w : W} {k i : S}
    (hk : ¬ cs.IsLeftDescent w k) (hi : cs.IsRightDescent w i) :
    ¬ cs.IsLeftDescent (w * cs.simple i) k ∧ cs.IsRightDescent (cs.simple k * w) i := by
  constructor
  · intro hl
    have h1 := cs.not_isLeftDescent_iff.mp hk
    have h2 := cs.isRightDescent_iff.mp hi
    have h3 := cs.isLeftDescent_iff.mp hl
    have h4 : cs.length (cs.simple k * w) ≤ cs.length (cs.simple k * (w * cs.simple i)) + 1 := by
      have := cs.length_le_length_mul_add_right (cs.simple k * w) (cs.simple i)
      rw [cs.length_simple, mul_assoc] at this
      exact this
    omega
  · have h1 := cs.not_isLeftDescent_iff.mp hk
    have h2 := cs.isRightDescent_iff.mp hi
    have h3 : cs.length (cs.simple k * w * cs.simple i) ≤ cs.length (w * cs.simple i) + 1 := by
      rw [mul_assoc]
      calc cs.length (cs.simple k * (w * cs.simple i))
          ≤ cs.length (cs.simple k) + cs.length (w * cs.simple i) := cs.length_mul_le _ _
        _ = 1 + cs.length (w * cs.simple i) := by rw [cs.length_simple]
        _ = cs.length (w * cs.simple i) + 1 := Nat.add_comm _ _
    rw [CoxeterSystem.IsRightDescent]
    omega

private lemma mem_rightInvSeq_iff_isRightInversion {ω : List S} (hω : cs.IsReduced ω) {t : W} :
    t ∈ cs.rightInvSeq ω ↔ cs.IsRightInversion (cs.wordProd ω) t := by
  classical
  constructor
  · exact cs.isRightInversion_of_mem_rightInvSeq hω
  · intro hinv
    have h1 := (invAction_eq_one_iff_isRightInversion cs hinv.1).mpr hinv
    rw [invAction_wordProd_snd] at h1
    have hne : (cs.rightInvSeq ω).count t ≠ 0 := by
      intro h0; rw [h0] at h1; simp at h1
    exact List.count_pos_iff.mp (Nat.pos_of_ne_zero hne)

private lemma mem_leftInvSeq_iff_isLeftInversion {ω : List S} (hω : cs.IsReduced ω) {t : W} :
    t ∈ cs.leftInvSeq ω ↔ cs.IsLeftInversion (cs.wordProd ω) t := by
  have hrev : cs.IsReduced ω.reverse := hω.reverse
  have h := mem_rightInvSeq_iff_isRightInversion cs hrev (t := t)
  rw [cs.rightInvSeq_reverse, List.mem_reverse, cs.wordProd_reverse,
    cs.isRightInversion_inv_iff] at h
  exact h

lemma length_mul_eq_add_of_disjoint_inv {x w : W}
    (hdisj : ∀ t : W, cs.IsRightInversion x t → ¬ cs.IsLeftInversion w t) :
    cs.length (x * w) = cs.length x + cs.length w := by
  obtain ⟨a, ha, rfl⟩ := cs.exists_isReduced x
  obtain ⟨b, hb, rfl⟩ := cs.exists_isReduced w
  apply le_antisymm (cs.length_mul_le _ _)
  have h1 : ∀ t ∈ cs.rightInvSeq (a ++ b), cs.IsRightInversion (cs.wordProd (a ++ b)) t → True :=
    fun _ _ _ => trivial
  suffices hred : cs.IsReduced (a ++ b) by
    rw [CoxeterSystem.IsReduced, cs.wordProd_append, List.length_append] at hred
    rw [hred, ha.eq, hb.eq]
  -- Prove by induction on b that a ++ b is reduced
  clear h1
  induction b generalizing a with
  | nil => simpa using ha
  | cons i b ih =>
    have hcons : cs.IsReduced (a ++ [i]) := by
      by_contra hnot
      have hdesc : cs.IsRightDescent (cs.wordProd a) i := by
        rw [CoxeterSystem.IsRightDescent]
        have hlen : cs.length (cs.wordProd a * cs.simple i) ≠ cs.length (cs.wordProd a) + 1 := by
          intro heq
          apply hnot
          rw [CoxeterSystem.IsReduced, cs.wordProd_append, cs.wordProd_singleton, heq, ha.eq]
          simp
        have hstep := cs.length_mul_simple (cs.wordProd a) i
        omega
      have hrinv : cs.IsRightInversion (cs.wordProd a) (cs.simple i) :=
        (cs.isRightInversion_simple_iff_isRightDescent _ _).mpr hdesc
      have hlinv : cs.IsLeftInversion (cs.wordProd (i :: b)) (cs.simple i) := by
        rw [← mem_leftInvSeq_iff_isLeftInversion cs hb]
        simp [CoxeterSystem.leftInvSeq]
      exact hdisj (cs.simple i) hrinv hlinv
    have hb' : cs.IsReduced b := isReduced_cons_tail cs hb
    have hdisj' : ∀ t : W, cs.IsRightInversion (cs.wordProd (a ++ [i])) t →
        ¬ cs.IsLeftInversion (cs.wordProd b) t := by
      intro t hrinv hlinv
      rw [← mem_rightInvSeq_iff_isRightInversion cs hcons] at hrinv
      rw [← List.concat_eq_append, cs.rightInvSeq_concat, List.concat_eq_append, List.mem_append,
        List.mem_singleton] at hrinv
      rcases hrinv with hmem | rfl
      · rw [List.mem_map] at hmem
        rcases hmem with ⟨t', ht', rfl⟩
        have hrinv' : cs.IsRightInversion (cs.wordProd a) t' :=
          (mem_rightInvSeq_iff_isRightInversion cs ha).mp ht'
        have hlinv' : cs.IsLeftInversion (cs.wordProd (i :: b)) t' := by
          rw [← mem_leftInvSeq_iff_isLeftInversion cs hb]
          rw [CoxeterSystem.leftInvSeq, List.mem_cons]
          right
          rw [List.mem_map]
          refine ⟨MulAut.conj (cs.simple i) t',
            (mem_leftInvSeq_iff_isLeftInversion cs hb').mpr hlinv, ?_⟩
          simp [MulAut.conj_apply, mul_assoc]
        exact hdisj t' hrinv' hlinv'
      · have hlinv_si : cs.IsLeftDescent (cs.wordProd b) i :=
          (cs.isLeftInversion_simple_iff_isLeftDescent _ _).mp hlinv
        have hlen1 := cs.isLeftDescent_iff.mp hlinv_si
        have hlen2 : cs.length (cs.simple i * cs.wordProd b) = (i :: b).length := by
          rw [← cs.wordProd_cons]; exact hb.eq
        have hlen3 : cs.length (cs.wordProd b) = b.length := hb'.eq
        simp at hlen2
        omega
    have hres := ih (a ++ [i]) hcons hb' hdisj'
    simpa [List.append_assoc] using hres

lemma length_mul_eq_sub_of_subset_inv {w x : W}
    (hsub : ∀ t : W, cs.IsLeftInversion x t → cs.IsRightInversion w t) :
    cs.length (w * x) = cs.length w - cs.length x := by
  have hdisj : ∀ t : W, cs.IsRightInversion (w * x) t → ¬ cs.IsLeftInversion x⁻¹ t := by
    intro t h1 h2
    have h2' : cs.IsRightInversion x t := cs.isLeftInversion_inv_iff.mp h2
    have ht : cs.IsReflection t := h1.1
    have h1_act := (invAction_eq_one_iff_isRightInversion cs ht).mpr h1
    have h2_act := (invAction_eq_one_iff_isRightInversion cs ht).mpr h2'
    have hlt_x : cs.IsLeftInversion x (x * t * x⁻¹) := by
      refine ⟨ht.conj x, ?_⟩
      calc cs.length (x * t * x⁻¹ * x)
          = cs.length (x * t) := by group
        _ < cs.length x := h2'.2
    have hw_inv : cs.IsRightInversion w (x * t * x⁻¹) := hsub _ hlt_x
    have hw_act := (invAction_eq_one_iff_isRightInversion cs (ht.conj x)).mpr hw_inv
    rw [map_mul, Equiv.Perm.coe_mul, Function.comp_apply] at h1_act
    have hx_fst : (invAction cs x (t, 0)).1 = x * t * x⁻¹ := invAction_fst cs x t 0
    have hpair : invAction cs x (t, 0) = (x * t * x⁻¹, 1) := by
      ext
      · exact hx_fst
      · exact h2_act
    rw [hpair, invAction_snd_add, hw_act] at h1_act
    exact (one_ne_zero (α := ZMod 2)) (by simpa [CharTwo.add_self_eq_zero] using h1_act.symm)
  have hadd := length_mul_eq_add_of_disjoint_inv cs hdisj
  rw [mul_assoc, mul_inv_cancel, mul_one, cs.length_inv] at hadd
  omega

end StrongExchange

section BruhatOrder

variable {S W : Type*} [Group W] {M : CoxeterMatrix S} (cs : CoxeterSystem M W)

private def BruhatStep (u v : W) : Prop :=
  ∃ t : W, cs.IsReflection t ∧ v = u * t ∧ cs.length u < cs.length v

private def BruhatGraph : W → W → Prop :=
  Relation.ReflTransGen (BruhatStep cs)

lemma bruhatLE_refl (u : W) : BruhatLE cs u u := by
  obtain ⟨a, ha, rfl⟩ := cs.exists_isReduced u
  exact ⟨a, a, ha, ha, rfl, rfl, List.Sublist.refl a⟩

lemma bruhatLE_length_le {u v : W} (h : BruhatLE cs u v) : cs.length u ≤ cs.length v := by
  rcases h with ⟨a, b, ha, hb, rfl, rfl, hsub⟩
  rw [ha.eq, hb.eq]
  exact hsub.length_le

lemma bruhatLE_eq_of_length_eq {u v : W} (h : BruhatLE cs u v)
    (hlen : cs.length u = cs.length v) : u = v := by
  rcases h with ⟨a, b, ha, hb, rfl, rfl, hsub⟩
  rw [ha.eq, hb.eq] at hlen
  have heq : a = b := hsub.eq_of_length hlen
  rw [heq]

lemma bruhatLE_length_lt {u v : W} (h : BruhatLE cs u v) (hne : u ≠ v) :
    cs.length u < cs.length v := by
  have hle := bruhatLE_length_le cs h
  exact lt_of_le_of_ne hle (fun heq => hne (bruhatLE_eq_of_length_eq cs h heq))

lemma bruhatLE_inv_iff {u v : W} : BruhatLE cs u⁻¹ v⁻¹ ↔ BruhatLE cs u v := by
  constructor <;> rintro ⟨a, b, ha, hb, hau, hbv, hsub⟩
  · refine ⟨a.reverse, b.reverse, ha.reverse, hb.reverse, ?_, ?_, hsub.reverse⟩
    · rw [cs.wordProd_reverse, hau, inv_inv]
    · rw [cs.wordProd_reverse, hbv, inv_inv]
  · refine ⟨a.reverse, b.reverse, ha.reverse, hb.reverse, ?_, ?_, hsub.reverse⟩
    · rw [cs.wordProd_reverse, hau]
    · rw [cs.wordProd_reverse, hbv]

private lemma exists_isReduced_sublist_of_bruhatStep {u v : W} (h : BruhatStep cs u v)
    {b : List S} (hb : cs.IsReduced b) (hbv : cs.wordProd b = v) :
    ∃ a : List S, cs.IsReduced a ∧ a.Sublist b ∧ cs.wordProd a = u := by
  rcases h with ⟨t, ht, rfl, hlt⟩
  have hinv : cs.IsRightInversion (cs.wordProd b) t := by
    rw [hbv]
    refine ⟨ht, ?_⟩
    rw [mul_assoc, ht.mul_self, mul_one]
    exact hlt
  obtain ⟨j, hj, hjeq⟩ := strong_exchange_right cs hinv
  obtain ⟨a, ha_red, ha_sub, ha_prod⟩ := deletion_exists_isReduced_sublist cs (b.eraseIdx j)
  refine ⟨a, ha_red, ha_sub.trans (List.eraseIdx_sublist b j), ?_⟩
  rw [ha_prod, hjeq, hbv, mul_assoc, ht.mul_self, mul_one]

private lemma exists_isReduced_sublist_of_bruhatGraph {u v : W} (h : BruhatGraph cs u v)
    {b : List S} (hb : cs.IsReduced b) (hbv : cs.wordProd b = v) :
    ∃ a : List S, cs.IsReduced a ∧ a.Sublist b ∧ cs.wordProd a = u := by
  induction h generalizing b with
  | refl => exact ⟨b, hb, List.Sublist.refl b, hbv⟩
  | tail _ hstep ih =>
    obtain ⟨c, hc_red, hc_sub, hc_prod⟩ := exists_isReduced_sublist_of_bruhatStep cs hstep hb hbv
    obtain ⟨a, ha_red, ha_sub, ha_prod⟩ := ih hc_red hc_prod
    exact ⟨a, ha_red, ha_sub.trans hc_sub, ha_prod⟩

private lemma bruhatGraph_mul_simple_of_not_isRightDescent {u v : W} {i : S}
    (h : BruhatGraph cs u v) (hv : ¬ cs.IsRightDescent v i) :
    BruhatGraph cs (u * cs.simple i) (v * cs.simple i) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact Relation.ReflTransGen.refl
  | head hstep hrest ih =>
    rename_i u w
    rcases hstep with ⟨t, ht, rfl, hlt⟩
    by_cases hw : cs.IsRightDescent (u * t) i
    · obtain ⟨c, hc_red, hc_eq⟩ := exists_isReduced_concat_of_isRightDescent cs hw
      have hinv : cs.IsRightInversion (cs.wordProd (c ++ [i])) t := by
        rw [hc_eq]
        refine ⟨ht, ?_⟩
        rw [mul_assoc, ht.mul_self, mul_one]
        exact hlt
      obtain ⟨j, hj, hjeq⟩ := strong_exchange_right cs hinv
      have hcw : cs.wordProd c = u * t * cs.simple i := by
        rw [← hc_eq, cs.wordProd_append, cs.wordProd_singleton, mul_assoc,
          cs.simple_mul_simple_self, mul_one]
      have hj_le : j ≤ c.length := by simp at hj; omega
      have hstep_v : BruhatStep cs v (v * cs.simple i) :=
        ⟨cs.simple i, cs.isReflection_simple i, rfl, by
          have := cs.not_isRightDescent_iff.mp hv; omega⟩
      have hstep_w : BruhatStep cs (u * t * cs.simple i) (u * t) :=
        ⟨cs.simple i, cs.isReflection_simple i, by simp [mul_assoc], hw⟩
      rcases lt_or_eq_of_le hj_le with hj_lt | rfl
      · rw [List.eraseIdx_append_of_lt_length hj_lt, cs.wordProd_append,
          cs.wordProd_singleton, hc_eq, mul_assoc, ht.mul_self, mul_one] at hjeq
        have husi : u * cs.simple i = cs.wordProd (c.eraseIdx j) := by
          calc u * cs.simple i = (cs.wordProd (c.eraseIdx j) * cs.simple i) * cs.simple i := by
                rw [hjeq]
            _ = cs.wordProd (c.eraseIdx j) := by rw [mul_assoc, cs.simple_mul_simple_self, mul_one]
        have hcred : cs.IsReduced c := isReduced_append_left cs hc_red
        have hinv_c : cs.IsRightInversion (cs.wordProd c) ((cs.rightInvSeq c).getD j 1) := by
          apply cs.isRightInversion_of_mem_rightInvSeq hcred
          rw [List.getD_eq_getElem (cs.rightInvSeq c) 1 (by simpa [cs.length_rightInvSeq] using hj_lt)]
          exact List.getElem_mem _
        have hstep_u : BruhatStep cs (u * cs.simple i) (u * t * cs.simple i) := by
          refine ⟨(cs.rightInvSeq c).getD j 1, hinv_c.1, ?_, ?_⟩
          · rw [husi, ← cs.wordProd_mul_getD_rightInvSeq c j, hcw,
              mul_assoc (u * t * cs.simple i), hinv_c.1.mul_self, mul_one]
          · rw [husi, ← hcw, ← cs.wordProd_mul_getD_rightInvSeq c j]
            exact hinv_c.2
        exact (Relation.ReflTransGen.single hstep_u).trans
          ((Relation.ReflTransGen.single hstep_w).trans
            (hrest.trans (Relation.ReflTransGen.single hstep_v)))
      · have her : (c ++ [i]).eraseIdx c.length = c := by
          rw [List.eraseIdx_append_of_length_le le_rfl]; simp
        rw [her, hc_eq, mul_assoc, ht.mul_self, mul_one] at hjeq
        have husi : u * cs.simple i = u * t := by
          calc u * cs.simple i = cs.wordProd c * cs.simple i := by rw [← hjeq]
            _ = u * t * cs.simple i * cs.simple i := by rw [hcw]
            _ = u * t := by rw [mul_assoc, cs.simple_mul_simple_self, mul_one]
        rw [husi]
        exact hrest.trans (Relation.ReflTransGen.single hstep_v)
    · have hlen_w : cs.length (u * t * cs.simple i) = cs.length (u * t) + 1 :=
        cs.not_isRightDescent_iff.mp hw
      have hlen_u : cs.length (u * cs.simple i) ≤ cs.length u + 1 := by
        calc cs.length (u * cs.simple i)
            ≤ cs.length u + cs.length (cs.simple i) := cs.length_mul_le _ _
          _ = cs.length u + 1 := by rw [cs.length_simple]
      have hstep' : BruhatStep cs (u * cs.simple i) (u * t * cs.simple i) := by
        refine ⟨cs.simple i * t * cs.simple i, ?_, ?_, by omega⟩
        · have := ht.conj (cs.simple i)
          simpa [cs.inv_simple] using this
        · group
          simp [mul_assoc]
      exact Relation.ReflTransGen.head hstep' ih

private lemma bruhatGraph_of_sublist {a b : List S} (hb : cs.IsReduced b) (hsub : a.Sublist b) :
    BruhatGraph cs (cs.wordProd a) (cs.wordProd b) := by
  induction b using List.reverseRecOn generalizing a with
  | nil =>
    have ha : a = [] := List.eq_nil_of_sublist_nil hsub
    rw [ha]
    exact Relation.ReflTransGen.refl
  | append_singleton b i ih =>
    have hbred : cs.IsReduced b := isReduced_append_left cs hb
    have hnotdesc : ¬ cs.IsRightDescent (cs.wordProd b) i := by
      rw [cs.not_isRightDescent_iff]
      have h1 : cs.length (cs.wordProd (b ++ [i])) = (b ++ [i]).length := hb.eq
      rw [cs.wordProd_append, cs.wordProd_singleton, List.length_append, List.length_singleton] at h1
      rw [h1, hbred.eq]
    have hstep_b : BruhatStep cs (cs.wordProd b) (cs.wordProd (b ++ [i])) := by
      refine ⟨cs.simple i, cs.isReflection_simple i, ?_, ?_⟩
      · rw [cs.wordProd_append, cs.wordProd_singleton]
      · rw [cs.wordProd_append, cs.wordProd_singleton, cs.not_isRightDescent_iff.mp hnotdesc]
        omega
    rcases List.sublist_append_iff.mp hsub with ⟨a₁, a₂, rfl, h1, h2⟩
    have ha2 : a₂ = [] ∨ a₂ = [i] := by
      cases a₂ with
      | nil => left; rfl
      | cons x xs =>
        have hlen := h2.length_le
        have hxs : xs = [] := by
          cases xs with
          | nil => rfl
          | cons _ _ => simp at hlen
        subst hxs
        have hx : x ∈ [i] := h2.subset (by simp)
        simp at hx
        right; rw [hx]
    rcases ha2 with rfl | rfl
    · simp only [List.append_nil]
      exact (ih hbred h1).trans (Relation.ReflTransGen.single hstep_b)
    · rw [cs.wordProd_append, cs.wordProd_singleton, cs.wordProd_append, cs.wordProd_singleton]
      exact bruhatGraph_mul_simple_of_not_isRightDescent cs (ih hbred h1) hnotdesc

lemma bruhatLE_iff_bruhatGraph {u v : W} : BruhatLE cs u v ↔ BruhatGraph cs u v := by
  constructor
  · rintro ⟨a, b, _, hb, rfl, rfl, hsub⟩
    exact bruhatGraph_of_sublist cs hb hsub
  · intro h
    obtain ⟨b, hb, hbv⟩ := cs.exists_isReduced v
    obtain ⟨a, ha, hsub, hau⟩ := exists_isReduced_sublist_of_bruhatGraph cs h hb hbv.symm
    exact ⟨a, b, ha, hb, hau, hbv.symm, hsub⟩

lemma bruhatLE_trans {u v w : W} (h1 : BruhatLE cs u v) (h2 : BruhatLE cs v w) :
    BruhatLE cs u w := by
  rw [bruhatLE_iff_bruhatGraph] at h1 h2 ⊢
  exact h1.trans h2

lemma bruhatLE_of_sublist {a b : List S} (hb : cs.IsReduced b) (hsub : a.Sublist b) :
    BruhatLE cs (cs.wordProd a) (cs.wordProd b) := by
  rw [bruhatLE_iff_bruhatGraph]
  exact bruhatGraph_of_sublist cs hb hsub

lemma exists_isReduced_sublist_of_bruhatLE {u v : W} (h : BruhatLE cs u v)
    {b : List S} (hb : cs.IsReduced b) (hbv : cs.wordProd b = v) :
    ∃ a : List S, cs.IsReduced a ∧ a.Sublist b ∧ cs.wordProd a = u :=
  exists_isReduced_sublist_of_bruhatGraph cs ((bruhatLE_iff_bruhatGraph cs).mp h) hb hbv

lemma bruhatLE_mul_simple_of_isRightDescent {v : W} {i : S} (h : cs.IsRightDescent v i) :
    BruhatLE cs (v * cs.simple i) v := by
  rw [bruhatLE_iff_bruhatGraph]
  exact Relation.ReflTransGen.single ⟨cs.simple i, cs.isReflection_simple i, by simp [mul_assoc], h⟩

lemma bruhatLE_simple_mul_of_isLeftDescent {v : W} {i : S} (h : cs.IsLeftDescent v i) :
    BruhatLE cs (cs.simple i * v) v := by
  rw [← bruhatLE_inv_iff, mul_inv_rev, cs.inv_simple]
  exact bruhatLE_mul_simple_of_isRightDescent cs (cs.isRightDescent_inv_iff.mpr h)

lemma bruhatLE_lifting_right_descent {u v : W} {i : S}
    (hu : cs.IsRightDescent u i) (hv : cs.IsRightDescent v i) :
    BruhatLE cs u v ↔ BruhatLE cs (u * cs.simple i) (v * cs.simple i) := by
  constructor
  · intro huv
    obtain ⟨b, hb_red, hb_eq⟩ := exists_isReduced_concat_of_isRightDescent cs hv
    obtain ⟨a, ha_red, ha_sub, ha_eq⟩ := exists_isReduced_sublist_of_bruhatLE cs huv hb_red hb_eq
    have hbred : cs.IsReduced b := isReduced_append_left cs hb_red
    have hbv : cs.wordProd b = v * cs.simple i := by
      rw [← hb_eq, cs.wordProd_append, cs.wordProd_singleton, mul_assoc,
        cs.simple_mul_simple_self, mul_one]
    rcases List.sublist_append_iff.mp ha_sub with ⟨a₁, a₂, rfl, h1, h2⟩
    have ha2 : a₂ = [] ∨ a₂ = [i] := by
      cases a₂ with
      | nil => left; rfl
      | cons x xs =>
        have hlen := h2.length_le
        have hxs : xs = [] := by cases xs with | nil => rfl | cons _ _ => simp at hlen
        subst hxs
        have hx : x ∈ [i] := h2.subset (by simp)
        simp at hx
        right; rw [hx]
    rcases ha2 with rfl | rfl
    · simp only [List.append_nil] at ha_eq
      have huv' : BruhatLE cs u (v * cs.simple i) := by
        rw [← ha_eq, ← hbv]
        exact bruhatLE_of_sublist cs hbred h1
      exact bruhatLE_trans cs (bruhatLE_mul_simple_of_isRightDescent cs hu) huv'
    · rw [cs.wordProd_append, cs.wordProd_singleton] at ha_eq
      have ha1 : cs.wordProd a₁ = u * cs.simple i := by
        rw [← ha_eq, mul_assoc, cs.simple_mul_simple_self, mul_one]
      rw [← ha1, ← hbv]
      exact bruhatLE_of_sublist cs hbred h1
  · intro huv'
    obtain ⟨b, hb_red, hb_eq⟩ := exists_isReduced_concat_of_isRightDescent cs hv
    have hbred : cs.IsReduced b := isReduced_append_left cs hb_red
    have hbv : cs.wordProd b = v * cs.simple i := by
      rw [← hb_eq, cs.wordProd_append, cs.wordProd_singleton, mul_assoc,
        cs.simple_mul_simple_self, mul_one]
    obtain ⟨a, ha_red, ha_sub, ha_eq⟩ := exists_isReduced_sublist_of_bruhatLE cs huv' hbred hbv
    have hprod : cs.wordProd (a ++ [i]) = u := by
      rw [cs.wordProd_append, cs.wordProd_singleton, ha_eq, mul_assoc,
        cs.simple_mul_simple_self, mul_one]
    rw [← hprod, ← hb_eq]
    exact bruhatLE_of_sublist cs hb_red (ha_sub.append (List.Sublist.refl [i]))

lemma bruhatLE_lifting_right_ascent {u v : W} {i : S}
    (hu : ¬ cs.IsRightDescent u i) (hv : cs.IsRightDescent v i) :
    BruhatLE cs u v ↔ BruhatLE cs u (v * cs.simple i) := by
  constructor
  · intro huv
    obtain ⟨b, hb_red, hb_eq⟩ := exists_isReduced_concat_of_isRightDescent cs hv
    obtain ⟨a, ha_red, ha_sub, ha_eq⟩ := exists_isReduced_sublist_of_bruhatLE cs huv hb_red hb_eq
    have hbred : cs.IsReduced b := isReduced_append_left cs hb_red
    have hbv : cs.wordProd b = v * cs.simple i := by
      rw [← hb_eq, cs.wordProd_append, cs.wordProd_singleton, mul_assoc,
        cs.simple_mul_simple_self, mul_one]
    rcases List.sublist_append_iff.mp ha_sub with ⟨a₁, a₂, rfl, h1, h2⟩
    have ha2 : a₂ = [] ∨ a₂ = [i] := by
      cases a₂ with
      | nil => left; rfl
      | cons x xs =>
        have hlen := h2.length_le
        have hxs : xs = [] := by cases xs with | nil => rfl | cons _ _ => simp at hlen
        subst hxs
        have hx : x ∈ [i] := h2.subset (by simp)
        simp at hx
        right; rw [hx]
    rcases ha2 with rfl | rfl
    · simp only [List.append_nil] at ha_eq
      rw [← ha_eq, ← hbv]
      exact bruhatLE_of_sublist cs hbred h1
    · exfalso
      apply hu
      rw [CoxeterSystem.IsRightDescent, ← ha_eq, ha_red.eq, cs.wordProd_append, cs.wordProd_singleton,
        mul_assoc, cs.simple_mul_simple_self, mul_one]
      calc cs.length (cs.wordProd a₁) ≤ a₁.length := cs.length_wordProd_le a₁
        _ < (a₁ ++ [i]).length := by simp
  · intro huv'
    exact bruhatLE_trans cs huv' (bruhatLE_mul_simple_of_isRightDescent cs hv)

lemma bruhatLE_lifting_left_descent {u v : W} {i : S}
    (hu : cs.IsLeftDescent u i) (hv : cs.IsLeftDescent v i) :
    BruhatLE cs u v ↔ BruhatLE cs (cs.simple i * u) (cs.simple i * v) := by
  rw [← bruhatLE_inv_iff cs, ← bruhatLE_inv_iff cs (u := cs.simple i * u)]
  simp only [mul_inv_rev, cs.inv_simple]
  exact bruhatLE_lifting_right_descent cs
    (cs.isRightDescent_inv_iff.mpr hu) (cs.isRightDescent_inv_iff.mpr hv)

lemma bruhatLE_lifting_left_ascent {u v : W} {i : S}
    (hu : ¬ cs.IsLeftDescent u i) (hv : cs.IsLeftDescent v i) :
    BruhatLE cs u v ↔ BruhatLE cs u (cs.simple i * v) := by
  rw [← bruhatLE_inv_iff cs, ← bruhatLE_inv_iff cs (v := cs.simple i * v)]
  simp only [mul_inv_rev, cs.inv_simple]
  exact bruhatLE_lifting_right_ascent cs
    (by rwa [cs.isRightDescent_inv_iff]) (cs.isRightDescent_inv_iff.mpr hv)

lemma bruhatLE_mul_left_iff_of_length_add {x y w : W}
    (hy : cs.length (x * y) = cs.length x + cs.length y)
    (hw : cs.length (x * w) = cs.length x + cs.length w) :
    BruhatLE cs (x * y) (x * w) ↔ BruhatLE cs y w := by
  induction hn : cs.length x generalizing x with
  | zero =>
    have hx : x = 1 := cs.length_eq_zero_iff.mp hn
    simp [hx]
  | succ n ih =>
    have hxne : x ≠ 1 := fun h => by simp [h] at hn
    obtain ⟨i, hi⟩ := cs.exists_leftDescent_of_ne_one hxne
    have hlen' : cs.length (cs.simple i * x) = n := by
      have := cs.isLeftDescent_iff.mp hi; omega
    have hy_le : cs.length (cs.simple i * x * y) ≤ n + cs.length y := by
      calc cs.length (cs.simple i * x * y)
          ≤ cs.length (cs.simple i * x) + cs.length y := cs.length_mul_le _ _
        _ = n + cs.length y := by rw [hlen']
    have hw_le : cs.length (cs.simple i * x * w) ≤ n + cs.length w := by
      calc cs.length (cs.simple i * x * w)
          ≤ cs.length (cs.simple i * x) + cs.length w := cs.length_mul_le _ _
        _ = n + cs.length w := by rw [hlen']
    have hdesc_y : cs.IsLeftDescent (x * y) i := by
      rw [CoxeterSystem.IsLeftDescent, ← mul_assoc]; omega
    have hdesc_w : cs.IsLeftDescent (x * w) i := by
      rw [CoxeterSystem.IsLeftDescent, ← mul_assoc]; omega
    have hy' : cs.length (cs.simple i * x * y) = cs.length (cs.simple i * x) + cs.length y := by
      have := cs.isLeftDescent_iff.mp hdesc_y; rw [← mul_assoc] at this; omega
    have hw' : cs.length (cs.simple i * x * w) = cs.length (cs.simple i * x) + cs.length w := by
      have := cs.isLeftDescent_iff.mp hdesc_w; rw [← mul_assoc] at this; omega
    rw [bruhatLE_lifting_left_descent cs hdesc_y hdesc_w, ← mul_assoc, ← mul_assoc]
    exact ih hy' hw' hlen'

end BruhatOrder

section Parabolic

variable {S W : Type*} [Group W] {M : CoxeterMatrix S} (cs : CoxeterSystem M W)

lemma isMinimalRep_iff_not_isLeftDescent (I : Set S) (w : W) :
    IsMinimalRep cs I w ↔ ∀ i ∈ I, ¬ cs.IsLeftDescent w i := by
  constructor
  · intro h i hi hdesc
    have := h i hi
    have := cs.isLeftDescent_iff.mp hdesc
    omega
  · intro h i hi
    have := cs.not_isLeftDescent_iff.mp (h i hi)
    omega

lemma exists_word_mem_of_mem_parabolic {I : Set S} {x : W} (hx : x ∈ parabolicSubgroup cs I) :
    ∃ ω : List S, (∀ i ∈ ω, i ∈ I) ∧ cs.wordProd ω = x := by
  refine Subgroup.closure_induction (p := fun x _ => ∃ ω : List S, (∀ i ∈ ω, i ∈ I) ∧ cs.wordProd ω = x)
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨i, hi, rfl⟩
    exact ⟨[i], by simpa using hi, cs.wordProd_singleton i⟩
  · exact ⟨[], by simp, cs.wordProd_nil⟩
  · rintro a b _ _ ⟨ω1, h1, rfl⟩ ⟨ω2, h2, rfl⟩
    refine ⟨ω1 ++ ω2, ?_, cs.wordProd_append ω1 ω2⟩
    intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · exact h1 i hi
    · exact h2 i hi
  · rintro a _ ⟨ω, hω, rfl⟩
    refine ⟨ω.reverse, ?_, cs.wordProd_reverse ω⟩
    intro i hi
    exact hω i (List.mem_reverse.mp hi)

lemma exists_isReduced_mem_of_mem_parabolic {I : Set S} {x : W} (hx : x ∈ parabolicSubgroup cs I) :
    ∃ a : List S, cs.IsReduced a ∧ (∀ i ∈ a, i ∈ I) ∧ cs.wordProd a = x := by
  obtain ⟨ω, hω, rfl⟩ := exists_word_mem_of_mem_parabolic cs hx
  obtain ⟨a, ha_red, ha_sub, ha_prod⟩ := deletion_exists_isReduced_sublist cs ω
  exact ⟨a, ha_red, fun i hi => hω i (ha_sub.subset hi), ha_prod⟩

lemma wordProd_mem_parabolic {I : Set S} {ω : List S} (hω : ∀ i ∈ ω, i ∈ I) :
    cs.wordProd ω ∈ parabolicSubgroup cs I := by
  induction ω with
  | nil => exact (parabolicSubgroup cs I).one_mem
  | cons i ω ih =>
    rw [cs.wordProd_cons]
    exact (parabolicSubgroup cs I).mul_mem
      (Subgroup.subset_closure ⟨i, hω i (by simp), rfl⟩)
      (ih fun j hj => hω j (by simp [hj]))

lemma mem_parabolic_of_isRightInversion_of_mem {I : Set S} {x t : W}
    (hx : x ∈ parabolicSubgroup cs I) (ht : cs.IsRightInversion x t) :
    t ∈ parabolicSubgroup cs I := by
  obtain ⟨a, ha_red, ha_mem, rfl⟩ := exists_isReduced_mem_of_mem_parabolic cs hx
  have hmem : t ∈ cs.rightInvSeq a := (mem_rightInvSeq_iff_isRightInversion cs ha_red).mpr ht
  rw [List.mem_iff_getElem] at hmem
  rcases hmem with ⟨j, hj, rfl⟩
  have hj' : j < a.length := by simpa [cs.length_rightInvSeq] using hj
  rw [cs.getElem_rightInvSeq a j hj']
  have hdrop : cs.wordProd (a.drop (j + 1)) ∈ parabolicSubgroup cs I :=
    wordProd_mem_parabolic cs (fun i hi => ha_mem i (List.mem_of_mem_drop hi))
  have haj : cs.simple (a[j]'hj') ∈ parabolicSubgroup cs I :=
    Subgroup.subset_closure ⟨a[j]'hj', ha_mem _ (List.getElem_mem hj'), rfl⟩
  simp only [List.getElem?_eq_getElem hj', Option.map_some, Option.getD_some]
  exact (parabolicSubgroup cs I).mul_mem
    ((parabolicSubgroup cs I).mul_mem ((parabolicSubgroup cs I).inv_mem hdrop) haj) hdrop

lemma mem_parabolic_of_isLeftInversion_of_mem {I : Set S} {x t : W}
    (hx : x ∈ parabolicSubgroup cs I) (ht : cs.IsLeftInversion x t) :
    t ∈ parabolicSubgroup cs I :=
  mem_parabolic_of_isRightInversion_of_mem cs ((parabolicSubgroup cs I).inv_mem hx)
    (cs.isRightInversion_inv_iff.mpr ht)

lemma isMinimalRep_mul_simple_of_isRightDescent {I : Set S} {w : W} {j : S}
    (hw : IsMinimalRep cs I w) (hj : cs.IsRightDescent w j) :
    IsMinimalRep cs I (w * cs.simple j) := by
  rw [isMinimalRep_iff_not_isLeftDescent] at hw ⊢
  intro i hi hdesc
  have h1 := cs.isLeftDescent_iff.mp hdesc
  have h2 := cs.isRightDescent_iff.mp hj
  have h3 := cs.not_isLeftDescent_iff.mp (hw i hi)
  have h4 : cs.length (cs.simple i * w) ≤ cs.length (cs.simple i * (w * cs.simple j)) + 1 := by
    have := cs.length_le_length_mul_add_right (cs.simple i * w) (cs.simple j)
    rw [cs.length_simple, mul_assoc] at this
    exact this
  omega

lemma not_isLeftInversion_and_length_mul_of_isMinimalRep {I : Set S} {w : W}
    (hw : IsMinimalRep cs I w) :
    (∀ t ∈ parabolicSubgroup cs I, ¬ cs.IsLeftInversion w t) ∧
    (∀ x ∈ parabolicSubgroup cs I, cs.length (x * w) = cs.length x + cs.length w) := by
  induction hn : cs.length w generalizing w with
  | zero =>
    have hw1 : w = 1 := cs.length_eq_zero_iff.mp hn
    subst hw1
    refine ⟨?_, ?_⟩
    · intro t _ hinv
      have := hinv.2
      simp at this
    · intro x _
      simp
  | succ n ih =>
    have hwne : w ≠ 1 := fun h => by simp [h] at hn
    obtain ⟨j, hj⟩ := cs.exists_rightDescent_of_ne_one hwne
    have hw' : IsMinimalRep cs I (w * cs.simple j) :=
      isMinimalRep_mul_simple_of_isRightDescent cs hw hj
    have hlen' : cs.length (w * cs.simple j) = n := by
      have := cs.isRightDescent_iff.mp hj; omega
    obtain ⟨hinv', hadd'⟩ := ih hw' hlen'
    have hinv : ∀ t ∈ parabolicSubgroup cs I, ¬ cs.IsLeftInversion w t := by
      intro t ht hlinv
      obtain ⟨b', hb'_red, hb'_eq⟩ := exists_isReduced_concat_of_isRightDescent cs hj
      have hb_red : cs.IsReduced b' := isReduced_append_left cs hb'_red
      have hb_eq : cs.wordProd b' = w * cs.simple j := by
        rw [← hb'_eq, cs.wordProd_append, cs.wordProd_singleton, mul_assoc,
          cs.simple_mul_simple_self, mul_one]
      have hmem : t ∈ cs.leftInvSeq (b' ++ [j]) := by
        rw [mem_leftInvSeq_iff_isLeftInversion cs hb'_red, hb'_eq]
        exact hlinv
      rw [← List.concat_eq_append, cs.leftInvSeq_concat, List.concat_eq_append, List.mem_append,
        List.mem_singleton] at hmem
      rcases hmem with hmem' | rfl
      · have hlinv' : cs.IsLeftInversion (w * cs.simple j) t := by
          rw [← hb_eq]
          exact (mem_leftInvSeq_iff_isLeftInversion cs hb_red).mp hmem'
        exact hinv' t ht hlinv'
      · have htw' : (cs.wordProd b' * cs.simple j * (cs.wordProd b')⁻¹) * (w * cs.simple j) = w := by
          rw [hb_eq]; group
          simp [mul_assoc]
        have hlen_tw' := hadd' _ ht
        rw [htw', hn] at hlen_tw'
        have htlen : cs.length (cs.wordProd b' * cs.simple j * (cs.wordProd b')⁻¹) = 1 := by omega
        obtain ⟨a, ha_red, ha_mem, ha_eq⟩ := exists_isReduced_mem_of_mem_parabolic cs ht
        have halen : a.length = 1 := by rw [← ha_red.eq, ha_eq, htlen]
        cases a with
        | nil => simp at halen
        | cons i tl =>
          cases tl with
          | nil =>
            have hiI : i ∈ I := ha_mem i (by simp)
            have ht_eq : cs.simple i = cs.wordProd b' * cs.simple j * (cs.wordProd b')⁻¹ := by
              simpa [cs.wordProd_singleton] using ha_eq
            have hsiw : cs.simple i * w = w * cs.simple j := by
              rw [ht_eq, hb_eq]; group
            have hlt : cs.length w < cs.length (cs.simple i * w) := hw i hiI
            rw [hsiw, hlen', hn] at hlt
            omega
          | cons _ _ => simp at halen
    refine ⟨hinv, ?_⟩
    intro x hx
    rw [← hn]
    apply length_mul_eq_add_of_disjoint_inv cs
    intro t hrinv hlinv
    exact hinv t (mem_parabolic_of_isRightInversion_of_mem cs hx hrinv) hlinv

lemma length_mul_of_mem_parabolic_of_isMinimalRep {I : Set S} {x w : W}
    (hx : x ∈ parabolicSubgroup cs I) (hw : IsMinimalRep cs I w) :
    cs.length (x * w) = cs.length x + cs.length w :=
  (not_isLeftInversion_and_length_mul_of_isMinimalRep cs hw).2 x hx

lemma exists_parabolic_decomp (I : Set S) (z : W) :
    ∃ x ∈ parabolicSubgroup cs I, ∃ y : W, IsMinimalRep cs I y ∧ z = x * y := by
  induction hn : cs.length z generalizing z with
  | zero =>
    have hz : z = 1 := cs.length_eq_zero_iff.mp hn
    subst hz
    refine ⟨1, (parabolicSubgroup cs I).one_mem, 1, ?_, by simp⟩
    rw [isMinimalRep_iff_not_isLeftDescent]
    intro i _
    exact cs.not_isLeftDescent_one i
  | succ n ih =>
    by_cases hmin : IsMinimalRep cs I z
    · exact ⟨1, (parabolicSubgroup cs I).one_mem, z, hmin, by simp⟩
    · rw [isMinimalRep_iff_not_isLeftDescent] at hmin
      push Not at hmin
      rcases hmin with ⟨i, hiI, hdesc⟩
      have hlen' : cs.length (cs.simple i * z) = n := by
        have := cs.isLeftDescent_iff.mp hdesc; omega
      obtain ⟨x, hx, y, hy, hxy⟩ := ih (cs.simple i * z) hlen'
      refine ⟨cs.simple i * x,
        (parabolicSubgroup cs I).mul_mem (Subgroup.subset_closure ⟨i, hiI, rfl⟩) hx,
        y, hy, ?_⟩
      calc z = cs.simple i * (cs.simple i * z) := by simp
        _ = cs.simple i * (x * y) := by rw [hxy]
        _ = (cs.simple i * x) * y := (mul_assoc _ _ _).symm

lemma parabolic_decomp_unique {I : Set S} {x₁ x₂ y₁ y₂ : W}
    (hx₁ : x₁ ∈ parabolicSubgroup cs I) (hx₂ : x₂ ∈ parabolicSubgroup cs I)
    (hy₁ : IsMinimalRep cs I y₁) (hy₂ : IsMinimalRep cs I y₂)
    (heq : x₁ * y₁ = x₂ * y₂) : x₁ = x₂ ∧ y₁ = y₂ := by
  have h1 : y₂ = (x₂⁻¹ * x₁) * y₁ := by
    calc y₂ = x₂⁻¹ * (x₂ * y₂) := by group
      _ = x₂⁻¹ * (x₁ * y₁) := by rw [← heq]
      _ = (x₂⁻¹ * x₁) * y₁ := (mul_assoc _ _ _).symm
  have h2 : y₁ = (x₁⁻¹ * x₂) * y₂ := by
    calc y₁ = x₁⁻¹ * (x₁ * y₁) := by group
      _ = x₁⁻¹ * (x₂ * y₂) := by rw [heq]
      _ = (x₁⁻¹ * x₂) * y₂ := (mul_assoc _ _ _).symm
  have hmem1 : x₂⁻¹ * x₁ ∈ parabolicSubgroup cs I :=
    (parabolicSubgroup cs I).mul_mem ((parabolicSubgroup cs I).inv_mem hx₂) hx₁
  have hmem2 : x₁⁻¹ * x₂ ∈ parabolicSubgroup cs I :=
    (parabolicSubgroup cs I).mul_mem ((parabolicSubgroup cs I).inv_mem hx₁) hx₂
  have hl1 : cs.length y₂ = cs.length (x₂⁻¹ * x₁) + cs.length y₁ := by
    conv_lhs => rw [h1]
    exact length_mul_of_mem_parabolic_of_isMinimalRep cs hmem1 hy₁
  have hl2 : cs.length y₁ = cs.length (x₁⁻¹ * x₂) + cs.length y₂ := by
    conv_lhs => rw [h2]
    exact length_mul_of_mem_parabolic_of_isMinimalRep cs hmem2 hy₂
  have hz : cs.length (x₂⁻¹ * x₁) = 0 := by omega
  have hinv : x₂⁻¹ * x₁ = 1 := cs.length_eq_zero_iff.mp hz
  have hx : x₁ = x₂ := by
    calc x₁ = x₂ * (x₂⁻¹ * x₁) := by group
      _ = x₂ := by rw [hinv, mul_one]
  subst hx
  exact ⟨rfl, mul_left_cancel heq⟩

lemma deodhar_lemma {I : Set S} {y : W} {i : S}
    (hy : IsMinimalRep cs I y) (hi : ¬ cs.IsRightDescent y i)
    (hout : ¬ IsMinimalRep cs I (y * cs.simple i)) :
    ∃ j ∈ I, cs.simple j * y = y * cs.simple i := by
  rw [isMinimalRep_iff_not_isLeftDescent] at hout hy
  push Not at hout
  rcases hout with ⟨j, hjI, hdesc⟩
  refine ⟨j, hjI, ?_⟩
  by_contra hne
  have h1 := (not_exchange_left_right cs (hy j hjI) hi hne).1
  exact h1 hdesc

section LongestElement

variable {I : Set S} {wI : W}
  (hwI_mem : wI ∈ parabolicSubgroup cs I)
  (hwI_max : ∀ x ∈ parabolicSubgroup cs I, cs.length x ≤ cs.length wI)

include hwI_mem hwI_max in
lemma wI_isRightInversion_of_mem {t : W}
    (ht_mem : t ∈ parabolicSubgroup cs I) (ht_ref : cs.IsReflection t) :
    cs.IsRightInversion wI t := by
  refine ⟨ht_ref, ?_⟩
  have hle : cs.length (wI * t) ≤ cs.length wI :=
    hwI_max _ ((parabolicSubgroup cs I).mul_mem hwI_mem ht_mem)
  exact lt_of_le_of_ne hle (ht_ref.length_mul_left_ne wI)

include hwI_mem hwI_max in
lemma wI_length_mul {x : W} (hx : x ∈ parabolicSubgroup cs I) :
    cs.length (wI * x) = cs.length wI - cs.length x := by
  apply length_mul_eq_sub_of_subset_inv cs
  intro t hlinv
  exact wI_isRightInversion_of_mem cs hwI_mem hwI_max
    (mem_parabolic_of_isLeftInversion_of_mem cs hx hlinv) hlinv.1

include hwI_mem hwI_max in
lemma wI_unique {x : W} (hx : x ∈ parabolicSubgroup cs I)
    (hlen : cs.length x = cs.length wI) : x = wI := by
  have h := wI_length_mul cs hwI_mem hwI_max ((parabolicSubgroup cs I).inv_mem hx)
  rw [cs.length_inv, hlen, Nat.sub_self] at h
  have h1 : wI * x⁻¹ = 1 := cs.length_eq_zero_iff.mp h
  exact (eq_of_mul_inv_eq_one h1).symm

include hwI_mem hwI_max in
lemma wI_inv_eq : wI⁻¹ = wI :=
  wI_unique cs hwI_mem hwI_max ((parabolicSubgroup cs I).inv_mem hwI_mem) (cs.length_inv wI)

include hwI_mem hwI_max in
lemma wI_conj_simple {j : S} (hj : j ∈ I) :
    ∃ k ∈ I, wI * cs.simple j = cs.simple k * wI := by
  have hsj : cs.simple j ∈ parabolicSubgroup cs I := Subgroup.subset_closure ⟨j, hj, rfl⟩
  have hconj_mem : wI * cs.simple j * wI⁻¹ ∈ parabolicSubgroup cs I :=
    (parabolicSubgroup cs I).mul_mem ((parabolicSubgroup cs I).mul_mem hwI_mem hsj)
      ((parabolicSubgroup cs I).inv_mem hwI_mem)
  have hlen1 : cs.length (cs.simple j * wI⁻¹) = cs.length wI - 1 := by
    rw [wI_inv_eq cs hwI_mem hwI_max]
    have := wI_length_mul cs hwI_mem hwI_max hsj
    rw [← cs.length_inv, mul_inv_rev, cs.inv_simple, wI_inv_eq cs hwI_mem hwI_max,
      cs.length_simple] at this
    exact this
  have hlen : cs.length (wI * cs.simple j * wI⁻¹) = 1 := by
    rw [mul_assoc, wI_length_mul cs hwI_mem hwI_max
      ((parabolicSubgroup cs I).mul_mem hsj ((parabolicSubgroup cs I).inv_mem hwI_mem)),
      hlen1]
    have hpos : 1 ≤ cs.length wI := by
      have := hwI_max (cs.simple j) hsj
      rw [cs.length_simple] at this
      exact this
    omega
  obtain ⟨a, ha_red, ha_mem, ha_eq⟩ := exists_isReduced_mem_of_mem_parabolic cs hconj_mem
  have halen : a.length = 1 := by rw [← ha_red.eq, ha_eq, hlen]
  cases a with
  | nil => simp at halen
  | cons k tl =>
    cases tl with
    | nil =>
      refine ⟨k, ha_mem k (by simp), ?_⟩
      have hk_eq : cs.simple k = wI * cs.simple j * wI⁻¹ := by
        simpa [cs.wordProd_singleton] using ha_eq
      rw [hk_eq, mul_assoc, inv_mul_cancel, mul_one]
    | cons _ _ => simp at halen

include hwI_mem hwI_max in
lemma wI_bruhatLE {x : W} (hx : x ∈ parabolicSubgroup cs I) : BruhatLE cs x wI := by
  have hlen : cs.length (wI * x⁻¹) + cs.length x = cs.length wI := by
    have h1 := wI_length_mul cs hwI_mem hwI_max ((parabolicSubgroup cs I).inv_mem hx)
    have h2 := hwI_max x hx
    rw [cs.length_inv] at h1
    omega
  obtain ⟨a, ha_red, ha_eq⟩ := cs.exists_isReduced (wI * x⁻¹)
  obtain ⟨b, hb_red, hb_eq⟩ := cs.exists_isReduced x
  have hab_prod : cs.wordProd (a ++ b) = wI := by
    rw [cs.wordProd_append, ← ha_eq, ← hb_eq, mul_assoc, inv_mul_cancel, mul_one]
  have hab_red : cs.IsReduced (a ++ b) := by
    rw [CoxeterSystem.IsReduced, hab_prod, List.length_append, ← ha_red.eq, ← hb_red.eq,
      ← ha_eq, ← hb_eq, hlen]
  rw [hb_eq, ← hab_prod]
  exact bruhatLE_of_sublist cs hab_red (List.sublist_append_right a b)

include hwI_mem hwI_max in
lemma wI_mul_isLeftDescent {k : S} {w : W} (hk : k ∈ I) (hw : IsMinimalRep cs I w) :
    cs.IsLeftDescent (wI * w) k := by
  have hsk : cs.simple k ∈ parabolicSubgroup cs I := Subgroup.subset_closure ⟨k, hk, rfl⟩
  have hskwI : cs.simple k * wI ∈ parabolicSubgroup cs I :=
    (parabolicSubgroup cs I).mul_mem hsk hwI_mem
  have hlen1 : cs.length (cs.simple k * wI) < cs.length wI :=
    lt_of_le_of_ne (hwI_max _ hskwI) (cs.length_simple_mul_ne wI k)
  rw [CoxeterSystem.IsLeftDescent, ← mul_assoc,
    length_mul_of_mem_parabolic_of_isMinimalRep cs hskwI hw,
    length_mul_of_mem_parabolic_of_isMinimalRep cs hwI_mem hw]
  omega

end LongestElement

end Parabolic

section OrdinaryR

variable {S W : Type*} [Group W] {M : CoxeterMatrix S} [Fintype W]
  (cs : CoxeterSystem M W)

private noncomputable def tildeR (i : S) (f : W → Polynomial ℤ) (u : W) : Polynomial ℤ := by
  classical
  exact if cs.IsRightDescent u i then f (u * cs.simple i)
    else (Polynomial.X - 1) * f u + Polynomial.X * f (u * cs.simple i)

private noncomputable def tildeL (k : S) (f : W → Polynomial ℤ) (u : W) : Polynomial ℤ := by
  classical
  exact if cs.IsLeftDescent u k then f (cs.simple k * u)
    else (Polynomial.X - 1) * f u + Polynomial.X * f (cs.simple k * u)

private lemma tildeL_tildeR_comm (k i : S) (f : W → Polynomial ℤ) :
    tildeL cs k (tildeR cs i f) = tildeR cs i (tildeL cs k f) := by
  classical
  funext u
  simp only [tildeL, tildeR]
  by_cases hku : cs.IsLeftDescent u k <;> by_cases hui : cs.IsRightDescent u i
  · by_cases heq : cs.simple k * u = u * cs.simple i
    · have h1 : ¬ cs.IsRightDescent (cs.simple k * u) i := by
        rw [heq]; exact cs.isRightDescent_iff_not_isRightDescent_mul.mp hui
      have h2 : ¬ cs.IsLeftDescent (u * cs.simple i) k := by
        rw [← heq]; exact cs.isLeftDescent_iff_not_isLeftDescent_mul.mp hku
      simp only [hku, hui, h1, h2, ↓reduceIte]
      rw [← mul_assoc, heq]
    · obtain ⟨h2, h1⟩ := exchange_left_right cs hku hui heq
      simp only [hku, hui, h1, h2, ↓reduceIte, mul_assoc]
  · obtain ⟨h2, h1⟩ := exchange_left_not_right cs hku hui
    simp only [hku, hui, h1, h2, ↓reduceIte, mul_assoc]
  · obtain ⟨h2, h1⟩ := exchange_not_left_right cs hku hui
    simp only [hku, hui, h1, h2, ↓reduceIte, mul_assoc]
  · by_cases heq : cs.simple k * u = u * cs.simple i
    · have h1 : cs.IsRightDescent (cs.simple k * u) i := by
        rw [heq]; exact cs.isRightDescent_iff_not_isRightDescent_mul.mpr (by simpa [mul_assoc] using hui)
      have h2 : cs.IsLeftDescent (u * cs.simple i) k := by
        rw [← heq]; exact cs.isLeftDescent_iff_not_isLeftDescent_mul.mpr (by simpa [mul_assoc] using hku)
      simp only [hku, hui, h1, h2, ↓reduceIte]
      rw [← mul_assoc, heq]
    · obtain ⟨h2, h1⟩ := not_exchange_left_right cs hku hui heq
      simp only [hku, hui, h1, h2, ↓reduceIte, mul_assoc]
      ring

lemma quotientBruhatLE_empty_iff (u v : W) :
    QuotientBruhatLE cs ∅ u v ↔ BruhatLE cs u v := by
  simp [QuotientBruhatLE, IsMinimalRep]

lemma ordinary_R_right_step (ordinary : KLFamily cs ∅) {v : W} {i : S}
    (hv : cs.IsRightDescent v i) (u : W) :
    ordinary.R u v = tildeR cs i (fun x => ordinary.R x (v * cs.simple i)) u := by
  classical
  simp only [tildeR]
  by_cases huv : u = v
  · subst huv
    simp only [hv, ↓reduceIte]
    rw [ordinary.R_diag u (by simp [IsMinimalRep]),
      ordinary.R_diag (u * cs.simple i) (by simp [IsMinimalRep])]
  · by_cases hle : BruhatLE cs u v
    · have hq : QuotientBruhatLE cs ∅ u v := (quotientBruhatLE_empty_iff cs u v).mpr hle
      by_cases hu : cs.IsRightDescent u i
      · simp only [hu, ↓reduceIte]
        exact ordinary.R_descent u v i hq huv hv hu
      · simp only [hu, ↓reduceIte]
        exact ordinary.R_ascent u v i hq huv hv hu (by simp [IsMinimalRep])
    · rw [ordinary.R_zero u v (by rwa [quotientBruhatLE_empty_iff])]
      split_ifs with hu
      · have hnot : ¬ BruhatLE cs (u * cs.simple i) (v * cs.simple i) := by
          rwa [← bruhatLE_lifting_right_descent cs hu hv]
        rw [ordinary.R_zero _ _ (by rwa [quotientBruhatLE_empty_iff])]
      · have hnot1 : ¬ BruhatLE cs u (v * cs.simple i) := by
          rwa [← bruhatLE_lifting_right_ascent cs hu hv]
        have hnot2 : ¬ BruhatLE cs (u * cs.simple i) (v * cs.simple i) := by
          intro h2
          apply hle
          have hu' : cs.IsRightDescent (u * cs.simple i) i :=
            cs.isRightDescent_iff_not_isRightDescent_mul.mpr (by simpa [mul_assoc] using hu)
          have h3 : BruhatLE cs u (u * cs.simple i) := by
            have := bruhatLE_mul_simple_of_isRightDescent cs hu'
            simpa [mul_assoc] using this
          exact bruhatLE_trans cs h3 (bruhatLE_trans cs h2 (bruhatLE_mul_simple_of_isRightDescent cs hv))
        rw [ordinary.R_zero _ _ (by rwa [quotientBruhatLE_empty_iff]),
          ordinary.R_zero _ _ (by rwa [quotientBruhatLE_empty_iff])]
        ring

lemma ordinary_R_left_step (ordinary : KLFamily cs ∅) {v : W} {k : S}
    (hv : cs.IsLeftDescent v k) (u : W) :
    ordinary.R u v = tildeL cs k (fun x => ordinary.R x (cs.simple k * v)) u := by
  suffices h : (fun x => ordinary.R x v) = tildeL cs k (fun x => ordinary.R x (cs.simple k * v)) from
    congrFun h u
  induction hn : cs.length v generalizing v k with
  | zero =>
    have hv1 : v = 1 := cs.length_eq_zero_iff.mp hn
    subst hv1
    exact absurd hv (cs.not_isLeftDescent_one k)
  | succ n ih =>
    set w := cs.simple k * v
    have hw_len : cs.length w = n := by
      dsimp only [w]
      have := cs.isLeftDescent_iff.mp hv; omega
    by_cases hw1 : w = 1
    · have hv_eq : v = cs.simple k := by
        calc v = cs.simple k * w := by simp [w]
          _ = cs.simple k := by rw [hw1, mul_one]
      subst hv_eq
      have hsk_right : cs.IsRightDescent (cs.simple k) k := by
        simp [CoxeterSystem.IsRightDescent, cs.length_simple]
      have hsk_ne : cs.simple k ≠ 1 := fun h => by
        have := cs.length_simple k; simp [h] at this
      funext u
      rw [ordinary_R_right_step cs ordinary hsk_right u]
      classical
      simp only [tildeR, tildeL, cs.simple_mul_simple_self, hw1]
      have hR1 : ∀ x : W, ordinary.R x 1 = if x = 1 then 1 else 0 := by
        intro x
        split_ifs with hx
        · subst hx; exact ordinary.R_diag 1 (by simp [IsMinimalRep])
        · apply ordinary.R_zero
          rw [quotientBruhatLE_empty_iff]
          intro hle
          have := bruhatLE_length_le cs hle
          simp only [cs.length_one, Nat.le_zero, cs.length_eq_zero_iff] at this
          exact hx this
      simp only [hR1]
      by_cases hu1 : u = 1
      · subst hu1
        simp [cs.not_isRightDescent_one, cs.not_isLeftDescent_one, hsk_ne]
      · by_cases huk : u = cs.simple k
        · subst huk
          have h1 : cs.IsRightDescent (cs.simple k) k := by
            simp [CoxeterSystem.IsRightDescent, cs.length_simple]
          have h2 : cs.IsLeftDescent (cs.simple k) k := by
            simp [CoxeterSystem.IsLeftDescent, cs.length_simple]
          simp [h1, h2]
        · have hne1 : u * cs.simple k ≠ 1 := fun h => huk (by
            calc u = (u * cs.simple k) * cs.simple k := by simp [mul_assoc]
              _ = cs.simple k := by rw [h, one_mul])
          have hne2 : cs.simple k * u ≠ 1 := fun h => huk (by
            calc u = cs.simple k * (cs.simple k * u) := by simp [mul_assoc]
              _ = cs.simple k := by rw [h, mul_one])
          simp [hu1, hne1, hne2]
    · obtain ⟨i, hiw⟩ := cs.exists_rightDescent_of_ne_one hw1
      have hnotk : ¬ cs.IsLeftDescent w k :=
        cs.isLeftDescent_iff_not_isLeftDescent_mul.mp hv
      obtain ⟨hnotk', hiv⟩ := exchange_not_left_right cs hnotk hiw
      have hv_eq : cs.simple k * w = v := by simp [w]
      rw [hv_eq] at hiv
      have hkv_i : cs.IsLeftDescent (v * cs.simple i) k := by
        have hlen_vi : cs.length (v * cs.simple i) = n := by
          have := cs.isRightDescent_iff.mp hiv; omega
        have hlen_wi : cs.length (w * cs.simple i) = n - 1 := by
          have := cs.isRightDescent_iff.mp hiw; omega
        rw [CoxeterSystem.IsLeftDescent, ← mul_assoc]
        change cs.length (w * cs.simple i) < cs.length (v * cs.simple i)
        have hnpos : 0 < n := by
          by_contra h0
          have : cs.length w = 0 := by omega
          exact hw1 (cs.length_eq_zero_iff.mp this)
        omega
      have hlen_vi : cs.length (v * cs.simple i) = n := by
        have := cs.isRightDescent_iff.mp hiv; omega
      have hstep_v : (fun x => ordinary.R x v) =
          tildeR cs i (fun x => ordinary.R x (v * cs.simple i)) :=
        funext fun x => ordinary_R_right_step cs ordinary hiv x
      have hstep_w : (fun x => ordinary.R x w) =
          tildeR cs i (fun x => ordinary.R x (w * cs.simple i)) :=
        funext fun x => ordinary_R_right_step cs ordinary hiw x
      have hih := ih hkv_i hlen_vi
      rw [← mul_assoc] at hih
      rw [hstep_v, hih, ← tildeL_tildeR_comm, ← hstep_w]

lemma ordinary_R_pair_sum (ordinary : KLFamily cs ∅) {u z : W} {k : S}
    (hu : ¬ cs.IsLeftDescent u k) (hz : ¬ cs.IsLeftDescent z k) :
    ordinary.R u z + ordinary.R u (cs.simple k * z) =
      Polynomial.X * (ordinary.R (cs.simple k * u) z +
        ordinary.R (cs.simple k * u) (cs.simple k * z)) := by
  have hzk : cs.IsLeftDescent (cs.simple k * z) k :=
    cs.isLeftDescent_iff_not_isLeftDescent_mul.mpr (by simpa [mul_assoc] using hz)
  have huk : cs.IsLeftDescent (cs.simple k * u) k :=
    cs.isLeftDescent_iff_not_isLeftDescent_mul.mpr (by simpa [mul_assoc] using hu)
  have h1 := ordinary_R_left_step cs ordinary hzk u
  have h2 := ordinary_R_left_step cs ordinary hzk (cs.simple k * u)
  classical
  simp only [tildeL, hu, huk, ↓reduceIte, ← mul_assoc, cs.simple_mul_simple_self, one_mul] at h1 h2
  rw [h1, h2]
  ring

end OrdinaryR

section ReflectAndUniqueness

variable {S W : Type*} [Group W] {M : CoxeterMatrix S} [Fintype W]
  (cs : CoxeterSystem M W)

lemma X_mul_reflect {f : Polynomial ℤ} {N : ℕ} (hf : f.natDegree ≤ N) :
    Polynomial.X * Polynomial.reflect N f = Polynomial.reflect (N + 1) f := by
  ext m
  cases m with
  | zero =>
    simp only [Polynomial.coeff_X_mul_zero, Polynomial.coeff_reflect,
      Polynomial.revAt_zero]
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
  | succ m =>
    simp only [Polynomial.coeff_X_mul, Polynomial.coeff_reflect]
    by_cases hm : m ≤ N
    · rw [Polynomial.revAt_le hm, Polynomial.revAt_le (by omega : m + 1 ≤ N + 1)]
      congr 1; omega
    · rw [Polynomial.revAt_eq_self_of_lt (by omega),
        Polynomial.revAt_eq_self_of_lt (by omega)]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

lemma eq_zero_of_reflect_eq {p : Polynomial ℤ} {d : ℕ}
    (href : Polynomial.reflect d p = p) (hdeg : 2 * p.natDegree < d) : p = 0 := by
  by_contra hp
  set k := p.natDegree
  have hck : p.coeff k ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have h1 : (Polynomial.reflect d p).coeff (d - k) = p.coeff k := by
    rw [Polynomial.coeff_reflect, Polynomial.revAt_le (by omega : d - k ≤ d)]
    congr 1; omega
  rw [href] at h1
  have h2 : p.coeff (d - k) = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  exact hck (h1.symm.trans h2)

lemma natDegree_sub_lt_of_two_mul_lt {p q : Polynomial ℤ} {d : ℕ}
    (hp : 2 * p.natDegree < d) (hq : 2 * q.natDegree < d) :
    2 * (p - q).natDegree < d := by
  have hle : (p - q).natDegree ≤ max p.natDegree q.natDegree := Polynomial.natDegree_sub_le p q
  omega

lemma intervalSum_eq_sum_all (I : Set S) (F : KLFamily cs I) (u v : W) :
    intervalSum cs I F.R F.P u v = ∑ z : W, F.R u z * F.P z v := by
  classical
  unfold intervalSum
  apply Finset.sum_congr rfl
  intro z _
  split_ifs with h
  · rfl
  · rw [not_and_or] at h
    rcases h with h1 | h2
    · rw [F.R_zero u z h1, zero_mul]
    · rw [F.P_zero z v h2, mul_zero]

lemma KLFamily_R_unique {I : Set S} (F₁ F₂ : KLFamily cs I) (u v : W) :
    F₁.R u v = F₂.R u v := by
  induction hn : cs.length v using Nat.strong_induction_on generalizing u v with
  | h n ih =>
    by_cases hq : QuotientBruhatLE cs I u v
    · by_cases huv : u = v
      · subst huv
        rw [F₁.R_diag u hq.1, F₂.R_diag u hq.1]
      · have hlt : cs.length u < cs.length v := bruhatLE_length_lt cs hq.2.2 huv
        have hvne : v ≠ 1 := fun h => by simp [h] at hlt
        obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hvne
        have hlen' : cs.length (v * cs.simple i) < n := by
          have := cs.isRightDescent_iff.mp hi; omega
        by_cases hui : cs.IsRightDescent u i
        · rw [F₁.R_descent u v i hq huv hi hui, F₂.R_descent u v i hq huv hi hui]
          exact ih _ hlen' _ _ rfl
        · by_cases hmin : IsMinimalRep cs I (u * cs.simple i)
          · rw [F₁.R_ascent u v i hq huv hi hui hmin, F₂.R_ascent u v i hq huv hi hui hmin,
              ih _ hlen' u _ rfl, ih _ hlen' (u * cs.simple i) _ rfl]
          · rw [F₁.R_outside u v i hq huv hi hui hmin, F₂.R_outside u v i hq huv hi hui hmin,
              ih _ hlen' u _ rfl]
    · rw [F₁.R_zero u v hq, F₂.R_zero u v hq]

lemma KLFamily_P_unique {I : Set S} (F₁ F₂ : KLFamily cs I)
    (hR : ∀ u v, F₁.R u v = F₂.R u v) (u v : W) :
    F₁.P u v = F₂.P u v := by
  induction hd : cs.length v - cs.length u using Nat.strong_induction_on generalizing u v with
  | h d ih =>
    by_cases hq : QuotientBruhatLE cs I u v
    · by_cases huv : u = v
      · subst huv
        rw [F₁.P_diag u hq.1, F₂.P_diag u hq.1]
      · have hlt : cs.length u < cs.length v := bruhatLE_length_lt cs hq.2.2 huv
        have h1 := F₁.P_reflect u v hq
        have h2 := F₂.P_reflect u v hq
        rw [intervalSum_eq_sum_all] at h1 h2
        have hdiff_sum : (∑ z : W, F₁.R u z * F₁.P z v) - (∑ z : W, F₂.R u z * F₂.P z v) =
            F₁.P u v - F₂.P u v := by
          rw [← Finset.sum_sub_distrib, Finset.sum_eq_single u]
          · rw [F₁.R_diag u hq.1, F₂.R_diag u hq.1, one_mul, one_mul]
          · intro z _ hzu
            rw [hR u z]
            by_cases hqz : QuotientBruhatLE cs I u z
            · by_cases hzv : QuotientBruhatLE cs I z v
              · have hlt_uz : cs.length u < cs.length z := bruhatLE_length_lt cs hqz.2.2 (Ne.symm hzu)
                have hle_zv : cs.length z ≤ cs.length v := bruhatLE_length_le cs hzv.2.2
                have hsub_lt : cs.length v - cs.length z < d := by omega
                rw [ih _ hsub_lt z v rfl, sub_self]
              · rw [F₁.P_zero z v hzv, F₂.P_zero z v hzv, mul_zero, sub_self]
            · rw [F₂.R_zero u z hqz, zero_mul, zero_mul, sub_self]
          · intro hu_nmem; exact absurd (Finset.mem_univ u) hu_nmem
        have href : Polynomial.reflect (cs.length v - cs.length u) (F₁.P u v - F₂.P u v) =
            F₁.P u v - F₂.P u v := by
          rw [Polynomial.reflect_sub, h1, h2, hdiff_sum]
        have hdeg : 2 * (F₁.P u v - F₂.P u v).natDegree < cs.length v - cs.length u :=
          natDegree_sub_lt_of_two_mul_lt (F₁.P_degree u v hq huv) (F₂.P_degree u v hq huv)
        exact sub_eq_zero.mp (eq_zero_of_reflect_eq href hdeg)
    · rw [F₁.P_zero u v hq, F₂.P_zero u v hq]

private lemma sum_pair_by_leftDescent (k : S) (g : W → Polynomial ℤ) :
    letI := Classical.decPred (fun z : W => ¬ cs.IsLeftDescent z k)
    ∑ z : W, g z = ∑ z ∈ Finset.univ.filter (fun z : W => ¬ cs.IsLeftDescent z k),
      (g z + g (cs.simple k * z)) := by
  classical
  have hpart : (Finset.univ : Finset W) =
      Finset.univ.filter (fun z : W => ¬ cs.IsLeftDescent z k) ∪
      Finset.univ.filter (fun z : W => cs.IsLeftDescent z k) := by
    ext z; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    tauto
  have hdisj : Disjoint (Finset.univ.filter (fun z : W => ¬ cs.IsLeftDescent z k))
      (Finset.univ.filter (fun z : W => cs.IsLeftDescent z k)) := by
    rw [Finset.disjoint_filter]
    intro z _ h1 h2; exact h1 h2
  conv_lhs => rw [hpart]
  rw [Finset.sum_union hdisj, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact Finset.sum_congr (by ext z; simp) (fun _ _ => rfl)
  · apply Finset.sum_bij (fun z _ => cs.simple k * z)
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact cs.isLeftDescent_iff_not_isLeftDescent_mul.mp hz
    · intro z₁ _ z₂ _ h
      exact mul_left_cancel h
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      refine ⟨cs.simple k * z, ?_, by simp [← mul_assoc]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact cs.isLeftDescent_iff_not_isLeftDescent_mul.mpr (by simpa [← mul_assoc] using hz)
    · intro z _
      simp [← mul_assoc]

lemma ordinary_P_left_invariant (ordinary : KLFamily cs ∅) {v : W} {k : S}
    (hv : cs.IsLeftDescent v k) (u : W) :
    ordinary.P (cs.simple k * u) v = ordinary.P u v := by
  -- Reduce to the case ¬ cs.IsLeftDescent u k
  suffices hmain : ∀ u : W, ¬ cs.IsLeftDescent u k →
      ordinary.P (cs.simple k * u) v = ordinary.P u v by
    by_cases hu : cs.IsLeftDescent u k
    · have hu' : ¬ cs.IsLeftDescent (cs.simple k * u) k :=
        cs.isLeftDescent_iff_not_isLeftDescent_mul.mp hu
      have := hmain (cs.simple k * u) hu'
      simpa [mul_assoc] using this.symm
    · exact hmain u hu
  intro u hu
  induction hd : cs.length v - cs.length u using Nat.strong_induction_on generalizing u with
  | h d ih =>
    by_cases hle : BruhatLE cs u v
    · have hle_ku : BruhatLE cs (cs.simple k * u) v := by
        have huv' : BruhatLE cs u (cs.simple k * v) :=
          (bruhatLE_lifting_left_ascent cs hu hv).mp hle
        have huk : cs.IsLeftDescent (cs.simple k * u) k :=
          cs.isLeftDescent_iff_not_isLeftDescent_mul.mpr (by simpa [mul_assoc] using hu)
        rw [bruhatLE_lifting_left_descent cs huk hv]
        simpa [mul_assoc] using huv'
      have hlen_ku : cs.length (cs.simple k * u) = cs.length u + 1 :=
        cs.not_isLeftDescent_iff.mp hu
      have hle_len : cs.length (cs.simple k * u) ≤ cs.length v := bruhatLE_length_le cs hle_ku
      have hq_u : QuotientBruhatLE cs ∅ u v := (quotientBruhatLE_empty_iff cs u v).mpr hle
      have hq_ku : QuotientBruhatLE cs ∅ (cs.simple k * u) v :=
        (quotientBruhatLE_empty_iff cs _ v).mpr hle_ku
      have hu_ne_v : u ≠ v := fun h => by subst h; exact hu hv
      have h1 := ordinary.P_reflect u v hq_u
      have h2 := ordinary.P_reflect (cs.simple k * u) v hq_ku
      rw [intervalSum_eq_sum_all] at h1 h2
      have hX_ref : Polynomial.X * Polynomial.reflect (cs.length v - cs.length (cs.simple k * u))
          (ordinary.P (cs.simple k * u) v) =
          Polynomial.reflect (cs.length v - cs.length u) (ordinary.P (cs.simple k * u) v) := by
        have hdeg_le : (ordinary.P (cs.simple k * u) v).natDegree ≤
            cs.length v - cs.length (cs.simple k * u) := by
          by_cases hkuv : cs.simple k * u = v
          · subst hkuv
            rw [ordinary.P_diag _ (by simp [IsMinimalRep])]
            simp
          · have := ordinary.P_degree (cs.simple k * u) v hq_ku hkuv
            omega
        rw [X_mul_reflect hdeg_le]
        congr 1; omega
      classical
      rw [sum_pair_by_leftDescent cs k] at h1 h2
      have hX_h2 := congrArg (Polynomial.X * ·) h2
      rw [hX_ref, Finset.mul_sum] at hX_h2
      have hdiff_sum : Polynomial.reflect (cs.length v - cs.length u)
          (ordinary.P u v - ordinary.P (cs.simple k * u) v) =
          ordinary.P u v - ordinary.P (cs.simple k * u) v := by
        rw [Polynomial.reflect_sub, h1, hX_h2, ← Finset.sum_sub_distrib]
        rw [Finset.sum_eq_single u]
        · have hRuu : ordinary.R u u = 1 := ordinary.R_diag u (by simp [IsMinimalRep])
          have hRkuku : ordinary.R (cs.simple k * u) (cs.simple k * u) = 1 :=
            ordinary.R_diag _ (by simp [IsMinimalRep])
          have hRkuu : ordinary.R (cs.simple k * u) u = 0 := by
            apply ordinary.R_zero
            rw [quotientBruhatLE_empty_iff]
            intro h
            have := bruhatLE_length_le cs h
            omega
          have hRuku : ordinary.R u (cs.simple k * u) = Polynomial.X - 1 := by
            have huk : cs.IsLeftDescent (cs.simple k * u) k :=
              cs.isLeftDescent_iff_not_isLeftDescent_mul.mpr (by simpa [mul_assoc] using hu)
            have hstep := ordinary_R_left_step cs ordinary huk u
            simp only [tildeL, hu, ↓reduceIte, ← mul_assoc, cs.simple_mul_simple_self, one_mul,
              hRuu, hRkuu] at hstep
            rw [hstep]; ring
          rw [hRuu, hRkuku, hRkuu, hRuku]
          ring
        · intro z hz hzu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
          by_cases hzv : BruhatLE cs z v
          · by_cases huz : BruhatLE cs u z
            · have hlt_uz : cs.length u < cs.length z := bruhatLE_length_lt cs huz (Ne.symm hzu)
              have hle_zv : cs.length z ≤ cs.length v := bruhatLE_length_le cs hzv
              have hsub_lt : cs.length v - cs.length z < d := by omega
              have hPz : ordinary.P (cs.simple k * z) v = ordinary.P z v :=
                ih _ hsub_lt z hz rfl
              rw [hPz]
              have hpair := ordinary_R_pair_sum cs ordinary hu hz
              calc (ordinary.R u z * ordinary.P z v +
                      ordinary.R u (cs.simple k * z) * ordinary.P z v) -
                    Polynomial.X * (ordinary.R (cs.simple k * u) z * ordinary.P z v +
                      ordinary.R (cs.simple k * u) (cs.simple k * z) * ordinary.P z v)
                  = (ordinary.R u z + ordinary.R u (cs.simple k * z) -
                      Polynomial.X * (ordinary.R (cs.simple k * u) z +
                        ordinary.R (cs.simple k * u) (cs.simple k * z))) * ordinary.P z v := by ring
                _ = 0 := by rw [hpair, sub_self, zero_mul]
            · have hR1 : ordinary.R u z = 0 :=
                ordinary.R_zero _ _ (by rwa [quotientBruhatLE_empty_iff])
              have hzk : cs.IsLeftDescent (cs.simple k * z) k :=
                cs.isLeftDescent_iff_not_isLeftDescent_mul.mpr (by simpa [mul_assoc] using hz)
              have hR2 : ordinary.R u (cs.simple k * z) = 0 := by
                apply ordinary.R_zero
                rw [quotientBruhatLE_empty_iff, bruhatLE_lifting_left_ascent cs hu hzk]
                simpa [mul_assoc] using huz
              have hR3 : ordinary.R (cs.simple k * u) z = 0 := by
                apply ordinary.R_zero
                rw [quotientBruhatLE_empty_iff]
                intro h
                have huk : cs.IsLeftDescent (cs.simple k * u) k :=
                  cs.isLeftDescent_iff_not_isLeftDescent_mul.mpr (by simpa [mul_assoc] using hu)
                have hlt_u : BruhatLE cs u (cs.simple k * u) := by
                  have := bruhatLE_simple_mul_of_isLeftDescent cs huk
                  simpa [mul_assoc] using this
                exact huz (bruhatLE_trans cs hlt_u h)
              have hR4 : ordinary.R (cs.simple k * u) (cs.simple k * z) = 0 := by
                apply ordinary.R_zero
                have huk : cs.IsLeftDescent (cs.simple k * u) k :=
                  cs.isLeftDescent_iff_not_isLeftDescent_mul.mpr (by simpa [mul_assoc] using hu)
                rw [quotientBruhatLE_empty_iff, bruhatLE_lifting_left_descent cs huk hzk]
                simpa [mul_assoc] using huz
              rw [hR1, hR2, hR3, hR4]; ring
          · have hP1 : ordinary.P z v = 0 :=
              ordinary.P_zero _ _ (by rwa [quotientBruhatLE_empty_iff])
            have hP2 : ordinary.P (cs.simple k * z) v = 0 := by
              apply ordinary.P_zero
              rw [quotientBruhatLE_empty_iff]
              intro h
              have hzk : cs.IsLeftDescent (cs.simple k * z) k :=
                cs.isLeftDescent_iff_not_isLeftDescent_mul.mpr (by simpa [mul_assoc] using hz)
              have hlt_z : BruhatLE cs z (cs.simple k * z) := by
                have := bruhatLE_simple_mul_of_isLeftDescent cs hzk
                simpa [mul_assoc] using this
              exact hzv (bruhatLE_trans cs hlt_z h)
            rw [hP1, hP2]; ring
        · intro hu_nmem
          exact absurd (by simpa using hu) hu_nmem
      have hdeg_u : 2 * (ordinary.P u v).natDegree < cs.length v - cs.length u :=
        ordinary.P_degree u v hq_u hu_ne_v
      have hdeg_ku : 2 * (ordinary.P (cs.simple k * u) v).natDegree < cs.length v - cs.length u := by
        by_cases hkuv : cs.simple k * u = v
        · subst hkuv
          rw [ordinary.P_diag _ (by simp [IsMinimalRep])]
          simp; omega
        · have := ordinary.P_degree (cs.simple k * u) v hq_ku hkuv
          omega
      have hdeg := natDegree_sub_lt_of_two_mul_lt hdeg_u hdeg_ku
      exact (sub_eq_zero.mp (eq_zero_of_reflect_eq hdiff_sum hdeg)).symm
    · have hnot_ku : ¬ BruhatLE cs (cs.simple k * u) v := by
        intro h
        have huk : cs.IsLeftDescent (cs.simple k * u) k :=
          cs.isLeftDescent_iff_not_isLeftDescent_mul.mpr (by simpa [mul_assoc] using hu)
        have hlt_u : BruhatLE cs u (cs.simple k * u) := by
          have := bruhatLE_simple_mul_of_isLeftDescent cs huk
          simpa [mul_assoc] using this
        exact hle (bruhatLE_trans cs hlt_u h)
      rw [ordinary.P_zero _ _ (by rwa [quotientBruhatLE_empty_iff]),
        ordinary.P_zero _ _ (by rwa [quotientBruhatLE_empty_iff])]

lemma ordinary_P_parabolic_invariant (ordinary : KLFamily cs ∅)
    {I : Set S} {wI : W} (hwI_mem : wI ∈ parabolicSubgroup cs I)
    (hwI_max : ∀ x ∈ parabolicSubgroup cs I, cs.length x ≤ cs.length wI)
    {w : W} (hw : IsMinimalRep cs I w) {r : W} (hr : r ∈ parabolicSubgroup cs I) (u : W) :
    ordinary.P (r * u) (wI * w) = ordinary.P u (wI * w) := by
  obtain ⟨ω, hω, rfl⟩ := exists_word_mem_of_mem_parabolic cs hr
  clear hr
  induction ω generalizing u with
  | nil => simp [cs.wordProd_nil]
  | cons k ω ih =>
    rw [cs.wordProd_cons, mul_assoc]
    have hk : cs.IsLeftDescent (wI * w) k :=
      wI_mul_isLeftDescent cs hwI_mem hwI_max (hω k (by simp)) hw
    rw [ordinary_P_left_invariant cs ordinary hk, ih u (fun j hj => hω j (by simp [hj]))]

end ReflectAndUniqueness

section ParabolicModel

variable {S W : Type*} [Group W] {M : CoxeterMatrix S} [Fintype W]
  (cs : CoxeterSystem M W)

private noncomputable def R_tilde (I : Set S) (ordinary : KLFamily cs ∅) (wI : W)
    (y w : W) : Polynomial ℤ := by
  classical
  exact if IsMinimalRep cs I y ∧ IsMinimalRep cs I w then
    ∑ x ∈ Finset.univ.filter (fun x : W => x ∈ parabolicSubgroup cs I),
      ordinary.R (wI * y) (x * w)
  else 0

private noncomputable def Q_tilde (I : Set S) (ordinary : KLFamily cs ∅) (wI : W)
    (y w : W) : Polynomial ℤ := by
  classical
  exact if IsMinimalRep cs I y ∧ IsMinimalRep cs I w then
    ordinary.P (wI * y) (wI * w)
  else 0

private lemma sum_parabolic_pair_by_leftDescent {I : Set S} {k : S} (hk : k ∈ I)
    (g : W → Polynomial ℤ) :
    letI := Classical.decPred (fun x : W => x ∈ parabolicSubgroup cs I)
    letI := Classical.decPred (fun x : W => x ∈ parabolicSubgroup cs I ∧ ¬ cs.IsLeftDescent x k)
    ∑ x ∈ Finset.univ.filter (fun x : W => x ∈ parabolicSubgroup cs I), g x =
      ∑ x ∈ Finset.univ.filter (fun x : W => x ∈ parabolicSubgroup cs I ∧ ¬ cs.IsLeftDescent x k),
        (g x + g (cs.simple k * x)) := by
  classical
  have hsk : cs.simple k ∈ parabolicSubgroup cs I := Subgroup.subset_closure ⟨k, hk, rfl⟩
  have hpart : Finset.univ.filter (fun x : W => x ∈ parabolicSubgroup cs I) =
      Finset.univ.filter (fun x : W => x ∈ parabolicSubgroup cs I ∧ ¬ cs.IsLeftDescent x k) ∪
      Finset.univ.filter (fun x : W => x ∈ parabolicSubgroup cs I ∧ cs.IsLeftDescent x k) := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hdisj : Disjoint
      (Finset.univ.filter (fun x : W => x ∈ parabolicSubgroup cs I ∧ ¬ cs.IsLeftDescent x k))
      (Finset.univ.filter (fun x : W => x ∈ parabolicSubgroup cs I ∧ cs.IsLeftDescent x k)) := by
    rw [Finset.disjoint_filter]
    intro x _ h1 h2; exact h1.2 h2.2
  rw [hpart, Finset.sum_union hdisj, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact Finset.sum_congr (by ext x; simp) (fun _ _ => rfl)
  · apply Finset.sum_bij (fun x _ => cs.simple k * x)
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨(parabolicSubgroup cs I).mul_mem hsk hx.1,
        cs.isLeftDescent_iff_not_isLeftDescent_mul.mp hx.2⟩
    · intro x₁ _ x₂ _ h
      exact mul_left_cancel h
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      refine ⟨cs.simple k * x, ?_, by simp [← mul_assoc]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(parabolicSubgroup cs I).mul_mem hsk hx.1,
        cs.isLeftDescent_iff_not_isLeftDescent_mul.mpr (by simpa [← mul_assoc] using hx.2)⟩
    · intro x _
      simp [← mul_assoc]

private noncomputable def buildParabolicKL (I : Set S) (ordinary : KLFamily cs ∅)
    (wI : W) (hwI_mem : wI ∈ parabolicSubgroup cs I)
    (hwI_max : ∀ x ∈ parabolicSubgroup cs I, cs.length x ≤ cs.length wI) :
    KLFamily cs I where
  R := R_tilde cs I ordinary wI
  P := Q_tilde cs I ordinary wI
  R_zero := by
    classical
    intro y w hnot
    simp only [R_tilde]
    split_ifs with hmin
    · apply Finset.sum_eq_zero
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      apply ordinary.R_zero
      rw [quotientBruhatLE_empty_iff]
      intro hle
      have hx_le : BruhatLE cs (x * w) (wI * w) := by
        obtain ⟨a, ha_red, ha_sub, ha_eq⟩ := exists_isReduced_sublist_of_bruhatLE cs
          (wI_bruhatLE cs hwI_mem hwI_max hx)
          (cs.exists_isReduced wI).choose_spec.1 (cs.exists_isReduced wI).choose_spec.2.symm
        obtain ⟨b, hb_red, hb_eq⟩ := cs.exists_isReduced w
        set c := (cs.exists_isReduced wI).choose
        have hc_red : cs.IsReduced c := (cs.exists_isReduced wI).choose_spec.1
        have hc_eq : cs.wordProd c = wI := (cs.exists_isReduced wI).choose_spec.2.symm
        have hcb_red : cs.IsReduced (c ++ b) := by
          rw [CoxeterSystem.IsReduced, cs.wordProd_append, hc_eq, ← hb_eq,
            length_mul_of_mem_parabolic_of_isMinimalRep cs hwI_mem hmin.2,
            List.length_append, ← hc_red.eq, hc_eq, ← hb_red.eq, ← hb_eq]
        have hab_prod : cs.wordProd (a ++ b) = x * w := by
          rw [cs.wordProd_append, ha_eq, ← hb_eq]
        have hcb_prod : cs.wordProd (c ++ b) = wI * w := by
          rw [cs.wordProd_append, hc_eq, ← hb_eq]
        rw [← hab_prod, ← hcb_prod]
        exact bruhatLE_of_sublist cs hcb_red (ha_sub.append (List.Sublist.refl b))
      have hwy_le : BruhatLE cs (wI * y) (wI * w) := bruhatLE_trans cs hle hx_le
      have hyw : BruhatLE cs y w :=
        (bruhatLE_mul_left_iff_of_length_add cs
          (length_mul_of_mem_parabolic_of_isMinimalRep cs hwI_mem hmin.1)
          (length_mul_of_mem_parabolic_of_isMinimalRep cs hwI_mem hmin.2)).mp hwy_le
      exact hnot ⟨hmin.1, hmin.2, hyw⟩
    · rfl
  R_diag := by
    classical
    intro y hy
    simp only [R_tilde, hy, and_self, ↓reduceIte]
    rw [Finset.sum_eq_single wI]
    · exact ordinary.R_diag (wI * y) (by simp [IsMinimalRep])
    · intro x hx hxwI
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      apply ordinary.R_zero
      rw [quotientBruhatLE_empty_iff]
      intro hle
      have hlen_le := bruhatLE_length_le cs hle
      rw [length_mul_of_mem_parabolic_of_isMinimalRep cs hwI_mem hy,
        length_mul_of_mem_parabolic_of_isMinimalRep cs hx hy] at hlen_le
      have hlen_eq : cs.length x = cs.length wI :=
        le_antisymm (hwI_max x hx) (by omega)
      exact hxwI (wI_unique cs hwI_mem hwI_max hx hlen_eq)
    · intro h; exact absurd (by simpa using hwI_mem) h
  R_descent := by
    classical
    intro y w i hq _ hwi hyi
    have hysi : IsMinimalRep cs I (y * cs.simple i) :=
      isMinimalRep_mul_simple_of_isRightDescent cs hq.1 hyi
    have hwsi : IsMinimalRep cs I (w * cs.simple i) :=
      isMinimalRep_mul_simple_of_isRightDescent cs hq.2.1 hwi
    simp only [R_tilde, hq.1, hq.2.1, hysi, hwsi, and_self, ↓reduceIte]
    apply Finset.sum_congr rfl
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hdesc_xw : cs.IsRightDescent (x * w) i := by
      rw [CoxeterSystem.IsRightDescent, mul_assoc,
        length_mul_of_mem_parabolic_of_isMinimalRep cs hx hwsi,
        length_mul_of_mem_parabolic_of_isMinimalRep cs hx hq.2.1]
      have := cs.isRightDescent_iff.mp hwi; omega
    have hdesc_wIy : cs.IsRightDescent (wI * y) i := by
      rw [CoxeterSystem.IsRightDescent, mul_assoc,
        length_mul_of_mem_parabolic_of_isMinimalRep cs hwI_mem hysi,
        length_mul_of_mem_parabolic_of_isMinimalRep cs hwI_mem hq.1]
      have := cs.isRightDescent_iff.mp hyi; omega
    rw [ordinary_R_right_step cs ordinary hdesc_xw (wI * y)]
    simp only [tildeR, hdesc_wIy, ↓reduceIte, mul_assoc]
  R_ascent := by
    classical
    intro y w i hq _ hwi hyi hysi
    have hwsi : IsMinimalRep cs I (w * cs.simple i) :=
      isMinimalRep_mul_simple_of_isRightDescent cs hq.2.1 hwi
    simp only [R_tilde, hq.1, hq.2.1, hysi, hwsi, and_self, ↓reduceIte]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hdesc_xw : cs.IsRightDescent (x * w) i := by
      rw [CoxeterSystem.IsRightDescent, mul_assoc,
        length_mul_of_mem_parabolic_of_isMinimalRep cs hx hwsi,
        length_mul_of_mem_parabolic_of_isMinimalRep cs hx hq.2.1]
      have := cs.isRightDescent_iff.mp hwi; omega
    have hnot_wIy : ¬ cs.IsRightDescent (wI * y) i := by
      rw [cs.not_isRightDescent_iff, mul_assoc,
        length_mul_of_mem_parabolic_of_isMinimalRep cs hwI_mem hysi,
        length_mul_of_mem_parabolic_of_isMinimalRep cs hwI_mem hq.1,
        cs.not_isRightDescent_iff.mp hyi]
      omega
    rw [ordinary_R_right_step cs ordinary hdesc_xw (wI * y)]
    simp only [tildeR, hnot_wIy, ↓reduceIte, mul_assoc]
  R_outside := by
    classical
    intro y w i hq _ hwi hyi hout
    have hwsi : IsMinimalRep cs I (w * cs.simple i) :=
      isMinimalRep_mul_simple_of_isRightDescent cs hq.2.1 hwi
    obtain ⟨j, hjI, hj_eq⟩ := deodhar_lemma cs hq.1 hyi hout
    obtain ⟨k, hkI, hk_eq⟩ := wI_conj_simple cs hwI_mem hwI_max hjI
    have hskwIy : cs.simple k * (wI * y) = wI * y * cs.simple i := by
      calc cs.simple k * (wI * y) = (cs.simple k * wI) * y := (mul_assoc _ _ _).symm
        _ = (wI * cs.simple j) * y := by rw [← hk_eq]
        _ = wI * (cs.simple j * y) := mul_assoc _ _ _
        _ = wI * (y * cs.simple i) := by rw [hj_eq]
        _ = wI * y * cs.simple i := (mul_assoc _ _ _).symm
    have hdesc_wIy_k : cs.IsLeftDescent (wI * y) k :=
      wI_mul_isLeftDescent cs hwI_mem hwI_max hkI hq.1
    have hdesc_wIy_i : cs.IsRightDescent (wI * y) i := by
      rw [CoxeterSystem.IsRightDescent, ← hskwIy]
      exact hdesc_wIy_k
    simp only [R_tilde, hq.1, hq.2.1, hwsi, and_self, ↓reduceIte]
    have hstep : ∀ x ∈ Finset.univ.filter (fun x : W => x ∈ parabolicSubgroup cs I),
        ordinary.R (wI * y) (x * w) =
          ordinary.R (cs.simple k * (wI * y)) (x * (w * cs.simple i)) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hdesc_xw : cs.IsRightDescent (x * w) i := by
        rw [CoxeterSystem.IsRightDescent, mul_assoc,
          length_mul_of_mem_parabolic_of_isMinimalRep cs hx hwsi,
          length_mul_of_mem_parabolic_of_isMinimalRep cs hx hq.2.1]
        have := cs.isRightDescent_iff.mp hwi; omega
      rw [ordinary_R_right_step cs ordinary hdesc_xw (wI * y)]
      simp only [tildeR, hdesc_wIy_i, ↓reduceIte, hskwIy, mul_assoc]
    rw [Finset.sum_congr rfl hstep]
    rw [sum_parabolic_pair_by_leftDescent cs hkI,
      sum_parabolic_pair_by_leftDescent cs hkI, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hnot_u : ¬ cs.IsLeftDescent (cs.simple k * (wI * y)) k :=
      cs.isLeftDescent_iff_not_isLeftDescent_mul.mp hdesc_wIy_k
    have hnot_z : ¬ cs.IsLeftDescent (x * (w * cs.simple i)) k := by
      have hskx : cs.simple k * x ∈ parabolicSubgroup cs I :=
        (parabolicSubgroup cs I).mul_mem (Subgroup.subset_closure ⟨k, hkI, rfl⟩) hx.1
      rw [cs.not_isLeftDescent_iff, ← mul_assoc,
        length_mul_of_mem_parabolic_of_isMinimalRep cs hskx hwsi,
        length_mul_of_mem_parabolic_of_isMinimalRep cs hx.1 hwsi,
        cs.not_isLeftDescent_iff.mp hx.2]
      omega
    have hpair := ordinary_R_pair_sum cs ordinary hnot_u hnot_z
    simpa [mul_assoc] using hpair
  P_zero := by
    classical
    intro y w hnot
    simp only [Q_tilde]
    split_ifs with hmin
    · apply ordinary.P_zero
      rw [quotientBruhatLE_empty_iff,
        bruhatLE_mul_left_iff_of_length_add cs
          (length_mul_of_mem_parabolic_of_isMinimalRep cs hwI_mem hmin.1)
          (length_mul_of_mem_parabolic_of_isMinimalRep cs hwI_mem hmin.2)]
      exact fun h => hnot ⟨hmin.1, hmin.2, h⟩
    · rfl
  P_diag := by
    classical
    intro y hy
    simp only [Q_tilde, hy, and_self, ↓reduceIte]
    exact ordinary.P_diag (wI * y) (by simp [IsMinimalRep])
  P_degree := by
    classical
    intro y w hq hyw
    simp only [Q_tilde, hq.1, hq.2.1, and_self, ↓reduceIte]
    have hle : BruhatLE cs (wI * y) (wI * w) :=
      (bruhatLE_mul_left_iff_of_length_add cs
        (length_mul_of_mem_parabolic_of_isMinimalRep cs hwI_mem hq.1)
        (length_mul_of_mem_parabolic_of_isMinimalRep cs hwI_mem hq.2.1)).mpr hq.2.2
    have hne : wI * y ≠ wI * w := fun h => hyw (mul_left_cancel h)
    have hdeg := ordinary.P_degree (wI * y) (wI * w)
      ((quotientBruhatLE_empty_iff cs _ _).mpr hle) hne
    rw [length_mul_of_mem_parabolic_of_isMinimalRep cs hwI_mem hq.2.1,
      length_mul_of_mem_parabolic_of_isMinimalRep cs hwI_mem hq.1] at hdeg
    omega
  P_reflect := by
    classical
    intro y w hq
    simp only [Q_tilde, hq.1, hq.2.1, and_self, ↓reduceIte]
    have hle : BruhatLE cs (wI * y) (wI * w) :=
      (bruhatLE_mul_left_iff_of_length_add cs
        (length_mul_of_mem_parabolic_of_isMinimalRep cs hwI_mem hq.1)
        (length_mul_of_mem_parabolic_of_isMinimalRep cs hwI_mem hq.2.1)).mpr hq.2.2
    have hlen_sub : cs.length w - cs.length y = cs.length (wI * w) - cs.length (wI * y) := by
      rw [length_mul_of_mem_parabolic_of_isMinimalRep cs hwI_mem hq.2.1,
        length_mul_of_mem_parabolic_of_isMinimalRep cs hwI_mem hq.1]
      omega
    rw [hlen_sub, ordinary.P_reflect (wI * y) (wI * w) ((quotientBruhatLE_empty_iff cs _ _).mpr hle)]
    rw [intervalSum_eq_sum_all]
    -- Rewrite RHS intervalSum
    have hRHS : intervalSum cs I (R_tilde cs I ordinary wI) (Q_tilde cs I ordinary wI) y w =
        ∑ z' : W, R_tilde cs I ordinary wI y z' * Q_tilde cs I ordinary wI z' w := by
      unfold intervalSum
      apply Finset.sum_congr rfl
      intro z' _
      split_ifs with h
      · rfl
      · rw [not_and_or] at h
        rcases h with h1 | h2
        · -- R_tilde is zero when ¬ QuotientBruhatLE cs I y z'
          have hR0 : R_tilde cs I ordinary wI y z' = 0 := by
            simp only [R_tilde]
            split_ifs with hmin
            · apply Finset.sum_eq_zero
              intro x hx
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
              apply ordinary.R_zero
              rw [quotientBruhatLE_empty_iff]
              intro hle_xz
              have hx_le : BruhatLE cs (x * z') (wI * z') := by
                obtain ⟨a, _, ha_sub, ha_eq⟩ := exists_isReduced_sublist_of_bruhatLE cs
                  (wI_bruhatLE cs hwI_mem hwI_max hx)
                  (cs.exists_isReduced wI).choose_spec.1 (cs.exists_isReduced wI).choose_spec.2.symm
                obtain ⟨b, hb_red, hb_eq⟩ := cs.exists_isReduced z'
                set c := (cs.exists_isReduced wI).choose
                have hc_red : cs.IsReduced c := (cs.exists_isReduced wI).choose_spec.1
                have hc_eq : cs.wordProd c = wI := (cs.exists_isReduced wI).choose_spec.2.symm
                have hcb_red : cs.IsReduced (c ++ b) := by
                  rw [CoxeterSystem.IsReduced, cs.wordProd_append, hc_eq, ← hb_eq,
                    length_mul_of_mem_parabolic_of_isMinimalRep cs hwI_mem hmin.2,
                    List.length_append, ← hc_red.eq, hc_eq, ← hb_red.eq, ← hb_eq]
                rw [← show cs.wordProd (a ++ b) = x * z' by rw [cs.wordProd_append, ha_eq, ← hb_eq],
                  ← show cs.wordProd (c ++ b) = wI * z' by rw [cs.wordProd_append, hc_eq, ← hb_eq]]
                exact bruhatLE_of_sublist cs hcb_red (ha_sub.append (List.Sublist.refl b))
              have hwy_le := bruhatLE_trans cs hle_xz hx_le
              have hyz := (bruhatLE_mul_left_iff_of_length_add cs
                (length_mul_of_mem_parabolic_of_isMinimalRep cs hwI_mem hmin.1)
                (length_mul_of_mem_parabolic_of_isMinimalRep cs hwI_mem hmin.2)).mp hwy_le
              exact h1 ⟨hmin.1, hmin.2, hyz⟩
            · rfl
          rw [hR0, zero_mul]
        · have hQ0 : Q_tilde cs I ordinary wI z' w = 0 := by
            simp only [Q_tilde]
            split_ifs with hmin
            · apply ordinary.P_zero
              rw [quotientBruhatLE_empty_iff,
                bruhatLE_mul_left_iff_of_length_add cs
                  (length_mul_of_mem_parabolic_of_isMinimalRep cs hwI_mem hmin.1)
                  (length_mul_of_mem_parabolic_of_isMinimalRep cs hwI_mem hmin.2)]
              exact fun h => h2 ⟨hmin.1, hmin.2, h⟩
            · rfl
          rw [hQ0, mul_zero]
    rw [hRHS]
    -- Reindex ∑ z : W via bijection (W_I × W^I) ≃ W
    let S_I := Finset.univ.filter (fun x : W => x ∈ parabolicSubgroup cs I)
    let S_min := Finset.univ.filter (fun z' : W => IsMinimalRep cs I z')
    have hsum_R : ∑ z' : W, R_tilde cs I ordinary wI y z' * Q_tilde cs I ordinary wI z' w =
        ∑ z' ∈ S_min, ∑ x ∈ S_I, ordinary.R (wI * y) (x * z') * ordinary.P (x * z') (wI * w) := by
      rw [← Finset.sum_filter_of_ne (p := fun z' : W => IsMinimalRep cs I z')]
      · apply Finset.sum_congr rfl
        intro z' hz'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz'
        simp only [R_tilde, Q_tilde, hq.1, hq.2.1, hz', and_self, ↓reduceIte, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        congr 1
        rw [ordinary_P_parabolic_invariant cs ordinary hwI_mem hwI_max hq.2.1 hwI_mem z',
          ordinary_P_parabolic_invariant cs ordinary hwI_mem hwI_max hq.2.1 hx z']
      · intro z' _ hne
        by_contra hnot
        simp only [R_tilde, Q_tilde, hq.1, hq.2.1, hnot, and_false, false_and, ↓reduceIte,
          zero_mul] at hne
        exact hne rfl
    rw [hsum_R, ← Finset.sum_product']
    symm
    apply Finset.sum_bij (fun (p : W × W) _ => p.2 * p.1)
    · intro p _; exact Finset.mem_univ _
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_product, S_min, S_I, Finset.mem_filter, Finset.mem_univ,
        true_and] at hp₁ hp₂
      obtain ⟨hx, hz'⟩ := parabolic_decomp_unique cs hp₁.2 hp₂.2 hp₁.1 hp₂.1 heq
      exact Prod.ext hz' hx
    · intro z _
      obtain ⟨x, hx, z', hz', rfl⟩ := exists_parabolic_decomp cs I z
      refine ⟨(z', x), ?_, rfl⟩
      simp only [Finset.mem_product, S_min, S_I, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hz', hx⟩
    · intro p _
      rfl

end ParabolicModel

end OMA.P_mo_310619

theorem OMA.solution : type_of% @OMA.S_mo_310619.main := by
  intro S W _ M _ cs _ I ordinary parabolic wI hwI_mem hwI_max y w hy hw r hr
  let built := OMA.P_mo_310619.buildParabolicKL cs I ordinary wI hwI_mem hwI_max
  have hR : ∀ u v, parabolic.R u v = built.R u v :=
    OMA.P_mo_310619.KLFamily_R_unique cs parabolic built
  have hP : parabolic.P y w = built.P y w :=
    OMA.P_mo_310619.KLFamily_P_unique cs parabolic built hR y w
  rw [hP]
  classical
  change (if IsMinimalRep cs I y ∧ IsMinimalRep cs I w then
    ordinary.P (wI * y) (wI * w) else 0) = ordinary.P (r * y) (wI * w)
  simp only [hy, hw, and_self, ↓reduceIte]
  rw [OMA.P_mo_310619.ordinary_P_parabolic_invariant cs ordinary hwI_mem hwI_max hw hwI_mem y,
    OMA.P_mo_310619.ordinary_P_parabolic_invariant cs ordinary hwI_mem hwI_max hw hr y]
