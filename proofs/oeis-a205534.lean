import OMAStatements.S_oeis_a205534

open Polynomial OMA.S_oeis_a205534

namespace OMA.X_oeis_a205534

lemma quadraticNorm {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (b : ZMod p)
    (hd : (b ^ 2 - 4) ^ (p / 2) = -1) :
    ((X + 2 : (ZMod p)[X]) ^ (p + 1)) %ₘ (X ^ 2 - C b * X + 1) = C (5 + 2 * b) := by
  let f : (ZMod p)[X] := X ^ 2 - C b * X + 1
  have hlow : (-(C b * X) + 1).degree < ((2 : ℕ) : WithBot ℕ) := by
    apply lt_of_le_of_lt (degree_add_le _ _)
    apply max_lt
    · simpa using (degree_C_mul_X_le b).trans_lt (by decide : (1 : WithBot ℕ) < 2)
    · exact degree_one_le.trans_lt (by decide)
  have hf : f = X ^ 2 + (-(C b * X) + 1) := by
    dsimp [f]
    abel
  have hdegree : f.degree = 2 := by
    rw [hf, degree_add_eq_left_of_degree_lt (by simpa using hlow), degree_X_pow]
    rfl
  have hmonic : f.Monic := hf ▸ monic_X_pow_add hlow
  letI : Nontrivial (AdjoinRoot f) := AdjoinRoot.nontrivial f (by rw [hdegree]; decide)
  have hp : p.Prime := Fact.out
  letI : CharP (AdjoinRoot f) p :=
    CharP.of_ringHom_of_ne_zero (AdjoinRoot.of f) p hp.ne_zero
  let x := AdjoinRoot.root f
  let B := AdjoinRoot.of f b
  have hroot : x ^ 2 - B * x + 1 = 0 := by
    simpa only [f, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C, eval₂_one]
      using AdjoinRoot.eval₂_root f
  have hconst (c : ZMod p) : (AdjoinRoot.of f c) ^ p = AdjoinRoot.of f c := by
    rw [← map_pow, ZMod.pow_card]
  have hB : B ^ p = B := hconst b
  have htwo : (2 : AdjoinRoot f) ^ p = 2 := by
    simpa only [map_ofNat] using hconst 2
  let d := 2 * x - B
  have hdsq : d ^ 2 = B ^ 2 - 4 := by
    dsimp [d]
    linear_combination 4 * hroot
  have hdchar : (B ^ 2 - 4) ^ (p / 2) = -1 := by
    simpa only [map_pow, map_sub, map_ofNat, map_neg, map_one] using
      congrArg (AdjoinRoot.of f) hd
  have hodd : p = 2 * (p / 2) + 1 := by
    have := hp.mod_two_eq_one_iff_ne_two.mpr hp2
    omega
  have hdpow : d ^ p = -d := by
    calc
      d ^ p = d ^ (2 * (p / 2) + 1) := congrArg (fun k : ℕ => d ^ k) hodd
      _ = -d := by rw [pow_succ, pow_mul, hdsq, hdchar, neg_one_mul]
  have hdform : d ^ p = 2 * x ^ p - B := by
    dsimp [d]
    rw [sub_pow_char, mul_pow, htwo, hB]
  have hunit : IsUnit (2 : AdjoinRoot f) := by
    have hn : (2 : ZMod p) ≠ 0 := by
      intro hzero
      have hdiv : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp hzero
      have := Nat.le_of_dvd (by decide : 0 < 2) hdiv
      exact hp2 (by have := hp.two_le; omega)
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr hn).map (AdjoinRoot.of f)
  have hconj : x ^ p = B - x := by
    apply hunit.mul_left_cancel
    dsimp [d] at hdpow hdform
    linear_combination hdpow - hdform
  have hnorm : (x + 2) ^ (p + 1) = 5 + 2 * B := by
    rw [pow_succ, add_pow_char, htwo, hconj]
    linear_combination -hroot
  have hmk : AdjoinRoot.mk f ((X + 2) ^ (p + 1)) =
      AdjoinRoot.mk f (C (5 + 2 * b)) := by
    simpa only [map_pow, map_add, map_ofNat, AdjoinRoot.mk_X, AdjoinRoot.mk_C,
      AdjoinRoot.algebraMap_eq, map_mul] using hnorm
  change _ %ₘ f = _
  have hconstant : (C (5 + 2 * b)) %ₘ f = C (5 + 2 * b) :=
    (modByMonic_eq_self_iff hmonic).2 (hdegree ▸ degree_C_le.trans_lt (by decide))
  exact (modByMonic_eq_of_dvd_sub hmonic (AdjoinRoot.mk_eq_mk.mp hmk)).trans hconstant

lemma passes_of_kron {p y : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hy : jacobiSym ((y : ℤ) ^ 2 - 4) p = -1) : test p y := by
  have he : ((y : ZMod p) ^ 2 - 4) ^ (p / 2) = -1 := by
    rw [← jacobiSym.legendreSym.to_jacobiSym] at hy
    have h := (legendreSym.eq_pow p ((y : ℤ) ^ 2 - 4)).symm
    rw [hy] at h
    simpa only [Int.cast_sub, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat, Int.cast_neg,
      Int.cast_one] using h
  refine ⟨by simpa only [kron, if_neg hp2] using hy, quadraticNorm hp2 _ he, ?_⟩
  simpa only [map_neg, mul_neg, neg_mul, sub_neg_eq_add, ← sub_eq_add_neg, neg_sq] using
    (quadraticNorm hp2 (-(y : ZMod p)) (by simpa only [neg_sq] using he))


lemma passes_of_symbol {p y : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hy : legendreSym p ((y : ℤ) ^ 2 - 4) = -1) : test p y :=
  passes_of_kron hp2 (by simpa only [jacobiSym.legendreSym.to_jacobiSym] using hy)

lemma symbol_of_passes {p y : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (h : test p y) :
    legendreSym p ((y : ℤ) ^ 2 - 4) = -1 := by
  simpa only [kron, if_neg hp2, ← jacobiSym.legendreSym.to_jacobiSym] using h.1

lemma a_le_bound (p : ℕ) : a205535 p ≤ (p : ℤ) := by
  classical
  unfold a205535
  split
  next h =>
    have hspec := @Nat.find_spec (fun n => n ≤ p ∧ test p n)
      (fun _ => Classical.propDecidable _) h
    exact_mod_cast hspec.1
  next => omega

lemma a_le_of_test {p y : ℕ} (hy : y ≤ p) (ht : test p y) : a205535 p ≤ (y : ℤ) := by
  classical
  unfold a205535
  split
  next h =>
    have hmin := @Nat.find_min' (fun n => n ≤ p ∧ test p n)
      (fun _ => Classical.propDecidable _) h y ⟨hy, ht⟩
    exact_mod_cast hmin
  next h => exact (h ⟨y, hy, ht⟩).elim

lemma leastNonres_le_of_symbol {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    (h : legendreSym p k = -1 ∨ legendreSym p (-(k : ℤ)) = -1) : leastNonres p ≤ k := by
  apply csInf_le (OrderBot.bddBelow _)
  simpa only [Set.mem_ofPred_eq, jacobiSym.legendreSym.to_jacobiSym] using And.intro hk h

lemma nonresidue_spec {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    leastNonres p < p ∧
      1 ≤ leastNonres p ∧
      (legendreSym p (leastNonres p) = -1 ∨
       legendreSym p (-(leastNonres p : ℤ)) = -1) := by
  have hp : p.Prime := Fact.out
  letI : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨r, hr⟩ := FiniteField.exists_nonsquare
    (F := ZMod p) (by simpa only [ZMod.ringChar_zmod_n] using hp2)
  have hpos : 1 ≤ r.val := by
    have hr0 : r ≠ 0 := fun h => hr ⟨0, by simp [h]⟩
    exact Nat.one_le_iff_ne_zero.mpr ((ZMod.val_ne_zero r).2 hr0)
  have hsym : legendreSym p (r.val : ℤ) = -1 :=
    (legendreSym.eq_neg_one_iff' p).2 (by simpa only [ZMod.natCast_zmod_val] using hr)
  refine ⟨(leastNonres_le_of_symbol hpos (Or.inl hsym)).trans_lt (ZMod.val_lt r), ?_⟩
  have hnonempty : {k : ℕ | 1 ≤ k ∧
      (jacobiSym (k : ℤ) p = -1 ∨ jacobiSym (-(k : ℤ)) p = -1)}.Nonempty :=
    ⟨r.val, hpos, Or.inl (by simpa only [jacobiSym.legendreSym.to_jacobiSym] using hsym)⟩
  have hm := csInf_mem hnonempty
  simpa only [Set.mem_ofPred_eq, leastNonres, ← jacobiSym.legendreSym.to_jacobiSym] using hm

lemma symbol_below {p k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hk : 1 ≤ k) (hlt : k < leastNonres p) : legendreSym p k = 1 := by
  have hklt := hlt.trans (nonresidue_spec hp2).1
  have hn : ((k : ℤ) : ZMod p) ≠ 0 := by
    intro he
    have hdiv : p ∣ k := (ZMod.natCast_eq_zero_iff k p).mp (by simpa using he)
    exact (not_le_of_gt hklt) (Nat.le_of_dvd hk hdiv)
  apply (legendreSym.eq_one_or_neg_one p hn).resolve_right
  exact fun h => (not_le_of_gt hlt) (leastNonres_le_of_symbol hk (Or.inl h))

lemma symbol_neg {p : ℕ} [Fact p.Prime] (hneg : legendreSym p (-1) = 1) (x : ℤ) :
    legendreSym p (-x) = legendreSym p x := by
  rw [neg_eq_neg_one_mul, legendreSym.mul, hneg, one_mul]

lemma symbol_neg_one_of_nonresidue_large {p : ℕ} [Fact p.Prime]
    (hlt : 1 < leastNonres p) : legendreSym p (-1) = 1 := by
  apply (legendreSym.eq_one_or_neg_one p (by simp : ((-1 : ℤ) : ZMod p) ≠ 0)).resolve_right
  intro h
  have hh := leastNonres_le_of_symbol (p := p) (k := 1) (by omega) (Or.inr (by simpa using h))
  omega

lemma a_eq_of_nonresidue_large {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hm : 5 ≤ leastNonres p) : a205535 p = (leastNonres p : ℤ) - 2 := by
  let m := leastNonres p
  have hm5 : 5 ≤ m := hm
  have hneg := symbol_neg_one_of_nonresidue_large (p := p) (by omega : 1 < leastNonres p)
  have hspec := nonresidue_spec hp2
  change m < p ∧ 1 ≤ m ∧
    (legendreSym p (m : ℤ) = -1 ∨ legendreSym p (-(m : ℤ)) = -1) at hspec
  have hmneg : legendreSym p (m : ℤ) = -1 :=
    hspec.2.2.elim id (by simpa only [symbol_neg hneg] using id)
  have hminus := symbol_below hp2 (k := m - 4) (by omega) (by change m - 4 < m; omega)
  have hy : test p (m - 2) := by
    apply passes_of_symbol hp2
    rw [show ((m - 2 : ℕ) : ℤ) ^ 2 - 4 = ((m - 4 : ℕ) : ℤ) * (m : ℤ) by
      push_cast [Nat.cast_sub (by omega : 2 ≤ m), Nat.cast_sub (by omega : 4 ≤ m)]
      ring]
    rw [legendreSym.mul, hminus, hmneg, one_mul]
  have hminimal (z : ℕ) (hz : z < m - 2) : ¬test p z := by
    intro ht
    have hs := symbol_of_passes hp2 ht
    by_cases hz2 : 2 < z
    · have hplus := symbol_below hp2 (k := z + 2) (by omega) (by change z + 2 < m; omega)
      have hminus' := symbol_below hp2 (k := z - 2) (by omega) (by change z - 2 < m; omega)
      rw [show (z : ℤ) ^ 2 - 4 = ((z - 2 : ℕ) : ℤ) * ((z + 2 : ℕ) : ℤ) by
        push_cast [Nat.cast_sub (by omega : 2 ≤ z)]
        ring,
        legendreSym.mul, hminus', hplus] at hs
      omega
    · interval_cases z
      · have hv := symbol_below hp2 (k := 4) (by omega) (by change 4 < m; omega)
        norm_num at hs
        rw [symbol_neg hneg, (show legendreSym p (4 : ℤ) = 1 from hv)] at hs
        omega
      · have hv := symbol_below hp2 (k := 3) (by omega) (by change 3 < m; omega)
        norm_num at hs
        rw [symbol_neg hneg, (show legendreSym p (3 : ℤ) = 1 from hv)] at hs
        omega
      · norm_num at hs
  classical
  have hX : ∃ y : ℕ, y ≤ p ∧ test p y := ⟨m - 2, by omega, hy⟩
  have hfind : @Nat.find (fun n => n ≤ p ∧ test p n)
      (fun _ => Classical.propDecidable _) hX = m - 2 :=
    (@Nat.find_eq_iff (m - 2) (fun n => n ≤ p ∧ test p n)
      (fun _ => Classical.propDecidable _) hX).2
      ⟨⟨by omega, hy⟩, fun z hz hn => hminimal z hz hn.2⟩
  unfold a205535
  rw [dif_pos hX, hfind, Nat.cast_sub (by omega : 2 ≤ m)]
  rfl

lemma nonresidue_large_of_a_large {p : ℕ} [Fact p.Prime] (ha : 6 < a205535 p) :
    5 ≤ leastNonres p := by
  have hp : 6 < p := by
    have := a_le_bound p
    omega
  have hp2 : p ≠ 2 := by omega
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro hzero
    have hdiv : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp hzero
    exact (not_le_of_gt (by omega : 2 < p)) (Nat.le_of_dvd (by omega) hdiv)
  have h4 : legendreSym p 4 = 1 := by
    simpa only [show (2 : ℤ) ^ 2 = 4 by decide] using
      (legendreSym.sq_one' p (a := 2) (by simpa using h2))
  have htest (y : ℕ) (hy : y ≤ 6) : legendreSym p ((y : ℤ) ^ 2 - 4) ≠ -1 := by
    intro hs
    have h := a_le_of_test (by omega : y ≤ p) (passes_of_symbol hp2 hs)
    omega
  have hneg : legendreSym p (-1) = 1 := by
    apply (legendreSym.eq_one_or_neg_one p (by simp : ((-1 : ℤ) : ZMod p) ≠ 0)).resolve_right
    intro h
    apply htest 0 (by omega)
    rw [show ((0 : ℕ) : ℤ) ^ 2 - 4 = -1 * 4 by decide, legendreSym.mul, h, h4, mul_one]
  have h3 : legendreSym p 3 ≠ -1 := by
    intro h
    apply htest 1 (by omega)
    rw [show ((1 : ℕ) : ℤ) ^ 2 - 4 = -3 by decide, symbol_neg hneg, h]
  have h2' : legendreSym p 2 ≠ -1 := by
    intro h
    apply htest 6 (by omega)
    rw [show ((6 : ℕ) : ℤ) ^ 2 - 4 = 2 * (4 * 4) by decide,
      legendreSym.mul, legendreSym.mul, h, h4, mul_one, mul_one]
  obtain ⟨_, hmin, hs⟩ := nonresidue_spec hp2
  rw [symbol_neg hneg] at hs
  have h := hs.elim id id
  by_contra! hlt
  interval_cases he : leastNonres p <;> norm_num at h
  · exact h2' h
  · exact h3 h
  · rw [h4] at h
    omega

end OMA.X_oeis_a205534

open OMA.X_oeis_a205534

theorem OMA.solution : type_of% @OMA.S_oeis_a205534.main := by
  intro p hp ha
  letI : Fact p.Prime := ⟨hp.1⟩
  have hp2 : p ≠ 2 := by
    have := a_le_bound p
    omega
  have hl := nonresidue_large_of_a_large ha
  have ha' := a_eq_of_nonresidue_large hp2 hl
  refine ⟨hp.1, hp2, ?_⟩
  intro q hq hq2 hqp
  by_contra! hle
  letI : Fact q.Prime := ⟨hq⟩
  have hq5 : 5 ≤ leastNonres q := hl.trans hle
  have hq' := a_eq_of_nonresidue_large hq2 hq5
  have hr := hp.2 q hq hqp
  omega
