import OMAReductions.R_oeis_a006946_R2_H1_R1

-- Step oeis-a006946.R2.H1.R1.H1: hypothesis H1 of reduction oeis-a006946.R2.H1.R1
-- Credit: @YevhenDiachenko0 for this wrapper. The mathematics is the merged proof file
-- proofs/oeis-a006946.R2.H1.lean of this repository (credit line there: @liquidk),
-- reused below; its final theorem is renamed to OMA.reusedParent.
-- This step follows from that theorem: the proved parent step gives 2*indepNum n + binaryNecklaces n = 2^n + 2 for every odd n >= 1; H1 is the inequality half for the n it covers.
-- The reused file is wrapped in namespace OMA.Reuse6946 because the imported reduction module repeats
-- some of its declarations (those are used from there); inside it the reused final theorem is OMA.Reuse6946.OMA.reusedParent.

namespace OMA.Reuse6946

/-!
# Independence number of the binary de Bruijn graph at odd orders

For n = 2h+1, color each (n−1)-bit word u using the imaginary part of its
Fourier coefficient at frequency h. The n-words going from a positive prefix
to a negative suffix form an independent set. It excludes both nonconstant
neighbors of the all-one word, so that word can be added.

Count the cut by cyclic rotations. Along a nonzero Fourier orbit the angle
advances by 2πh/n. Lifting half-plane colors to integer half-turns proves
that there is exactly one monochromatic edge, with either choice on the axis.
For vanishing coefficients, the omitted bit is uniquely determined by the
remaining n−1 bits. This permits an alternating coloring of the projected
zero orbits with at most one monochromatic edge per orbit. The necklace
count, balance of the two cut directions, and the sharp upper bound now
give 2 * indepNum n + binaryNecklaces n = 2^n + 2.

Upper inequality: Lichiardopol, Discrete Mathematics 306 (2006),
https://doi.org/10.1016/j.disc.2005.10.032.
The Lean upper bound (used from the imported reduction) and necklace identification are adapted from
@BulletproofXXII's note #505395 and PR #120579 (commit e757c08d14a548e209c46a2662265c29f0eb0a85).
The Fourier construction was published by Ragnar Groot Koerkamp in October
2026, crediting Bryce Kille (https://curiouscoding.nl/posts/optimal-sampling/).
For the previously published statement for simple graphs, see @honggyu420:
https://github.com/honggyu420/open-math-agents/blob/83845f9828c85eab4cafc9dee85a71b7bd637c01/research/debruijn-independence/odd-proof.md
This file supplies a Lean formalization of that known result.
Source: https://oeis.org/A006946
-- Credit: @liquidk
-/
-- uses note #505395

-- OddCycleParityScout, the rest of DeBruijnOddChain, DeBruijnCycleUpper and DeBruijnOddUpper (the upper
-- bound) are used from the imported reduction oeis-a006946.R2.H1.R1, which contains them verbatim. The
-- blocks kept below define private declarations of that module that the construction needs.

namespace DeBruijnNecklaceBurnside

private abbrev Words (n : ℕ) := ZMod n → Bool

private instance wordAction (n : ℕ) : AddAction (ZMod n) (Words n) where
  vadd g w x := w (x + g)
  zero_vadd w := by
    funext x
    change w (x + 0) = w x
    rw [add_zero]
  add_vadd g h w := by
    funext x
    change w (x + (g + h)) = w ((x + g) + h)
    rw [add_assoc]

lemma shift_apply {n : ℕ} (g : ZMod n) (w : Words n) (x : ZMod n) :
    (g +ᵥ w) x = w (x + g) := rfl

private noncomputable def fixedEquiv (n : ℕ) (g : ZMod n) :
    AddAction.fixedBy (Words n) g ≃ ((ZMod n ⧸ AddSubgroup.zmultiples g) → Bool) where
  toFun w := Quotient.lift (fun x => w.val x) (by
    intro x y hxy
    have hq : (QuotientAddGroup.mk x : ZMod n ⧸ AddSubgroup.zmultiples g) =
        QuotientAddGroup.mk y := Quotient.sound hxy
    obtain ⟨j, hj⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq_iff_sub_mem.mp hq)
    have hw := AddAction.mem_fixedBy_zsmul w.property j
    have hv := congrFun (AddAction.mem_fixedBy.mp hw) y
    rw [shift_apply, hj, add_sub_cancel] at hv
    exact hv)
  invFun f := ⟨fun x => f (QuotientAddGroup.mk x), by
    apply AddAction.mem_fixedBy.mpr
    funext x
    rw [shift_apply]
    apply congrArg f
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    simp⟩
  left_inv w := by apply Subtype.ext; rfl
  right_inv f := by funext q; induction q using Quotient.inductionOn; rfl

lemma quotient_card (n : ℕ) [NeZero n] (g : ZMod n) :
    Nat.card (ZMod n ⧸ AddSubgroup.zmultiples g) = n / addOrderOf g := by
  have h := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (AddSubgroup.zmultiples g)
  rw [Nat.card_zmod, Nat.card_zmultiples] at h
  have hp := addOrderOf_pos g
  have hdiv := congrArg (fun k => k / addOrderOf g) h
  rw [Nat.mul_div_cancel _ hp] at hdiv
  exact hdiv.symm

lemma fixed_card (n : ℕ) [NeZero n] (g : ZMod n) :
    Nat.card (AddAction.fixedBy (Words n) g) = 2 ^ (n / addOrderOf g) := by
  classical
  let := Fintype.ofFinite (ZMod n ⧸ AddSubgroup.zmultiples g)
  rw [Nat.card_congr (fixedEquiv n g), Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_bool, ← Nat.card_eq_fintype_card, quotient_card]

private abbrev Necklaces (n : ℕ) := AddAction.orbitRel.Quotient (ZMod n) (Words n)

lemma sum_fixedBy (n : ℕ) [NeZero n] :
    (∑ g : ZMod n, 2 ^ (n / addOrderOf g)) =
      ∑ d ∈ n.divisors, Nat.totient d * 2 ^ (n / d) := by
  classical
  have hdvd (g : ZMod n) : addOrderOf g ∣ n := by
    simpa using addOrderOf_dvd_natCard g
  calc
    _ = ∑ d ∈ n.divisors, ∑ g ∈ Finset.univ.filter (fun g : ZMod n => addOrderOf g = d),
          2 ^ (n / addOrderOf g) := by
      symm
      exact Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (g := addOrderOf)
        (fun g _ => Nat.mem_divisors.mpr ⟨hdvd g, NeZero.ne n⟩) _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [Finset.sum_const_nat (m := 2 ^ (n / d)) (fun g hg => by rw [(Finset.mem_filter.mp hg).2])]
      congr 1
      exact IsAddCyclic.card_addOrderOf_eq_totient (α := ZMod n)
        (by simpa using (Nat.mem_divisors.mp hd).1)

theorem card_necklaces (n : ℕ) [NeZero n] :
    Nat.card (Necklaces n) = OMA.S_oeis_a006946.binaryNecklaces n := by
  classical
  let this (g : ZMod n) := Fintype.ofFinite (AddAction.fixedBy (Words n) g)
  let this : Fintype (Necklaces n) := Fintype.ofFinite _
  have h := AddAction.sum_card_fixedBy_eq_card_orbits_mul_card_addGroup (ZMod n) (Words n)
  simp only [← Nat.card_eq_fintype_card, fixed_card, Nat.card_zmod] at h
  rw [sum_fixedBy] at h
  unfold OMA.S_oeis_a006946.binaryNecklaces
  rw [h, Nat.mul_div_cancel _ (NeZero.pos n)]

end DeBruijnNecklaceBurnside

namespace DeBruijnOddRuns

private def advance {n : ℕ} (k : ℕ) (i : Fin n) : Fin n :=
  ⟨(i.val + k) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

@[simp] theorem advance_val {n : ℕ} (k : ℕ) (i : Fin n) :
    (advance k i).val = (i.val + k) % n := rfl

@[simp] theorem advance_zero {n : ℕ} (i : Fin n) : advance 0 i = i :=
  Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt])

theorem advance_add {n : ℕ} (a b : ℕ) (i : Fin n) :
    advance (a + b) i = advance b (advance a i) := by
  apply Fin.ext
  simp [Nat.add_assoc]

private theorem finRotate_eq_advance {n : ℕ} (i : Fin n) :
    finRotate n i = advance 1 i := by
  have := i.neZero
  apply Fin.ext
  rw [finRotate_apply, Fin.val_add, Fin.val_one', advance_val, Nat.add_mod_mod]

private def rotate (n : ℕ) : Equiv.Perm (Fin n → Bool) where
  toFun w i := w (finRotate n i)
  invFun w i := w ((finRotate n).symm i)
  left_inv w := funext fun i => congrArg w ((finRotate n).apply_symm_apply i)
  right_inv w := funext fun i => congrArg w ((finRotate n).symm_apply_apply i)

theorem rotate_pow_apply {n : ℕ} (k : ℕ) (w : Fin n → Bool) (i : Fin n) :
    ((rotate n ^ k) w) i = w (advance k i) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    change ((rotate n ^ k) w) (finRotate n i) = _
    rw [ih, finRotate_eq_advance, Nat.add_comm k 1, advance_add]

theorem rotate_pow_length (n : ℕ) : rotate n ^ n = 1 := by
  ext w i
  rw [rotate_pow_apply]
  change w (advance n i) = w i
  congr 1
  exact Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt])

end DeBruijnOddRuns

namespace DeBruijnOddRuns

theorem advance_eq_finRotate {n : ℕ} (i : Fin n) : advance 1 i = finRotate n i := by
  have := i.neZero
  apply Fin.ext
  rw [finRotate_apply, Fin.val_add, Fin.val_one', advance_val, Nat.add_mod_mod]

end DeBruijnOddRuns

namespace DeBruijnOddChain

open OMA.S_oeis_a006946 DeBruijnOddRuns

theorem shifts_rotate {n : ℕ} (w : Fin n → Bool) : shiftsTo w (rotate n w) := by
  intro i hi
  change w ⟨i + 1, hi⟩ = w (finRotate n ⟨i, by omega⟩)
  rw [← advance_eq_finRotate]
  apply congrArg w
  apply Fin.ext
  simp [Nat.mod_eq_of_lt hi]

end DeBruijnOddChain

namespace DeBruijnOrbitIdentification

open DeBruijnOddRuns Equiv.Perm DeBruijnNecklaceBurnside

private abbrev Word (n : ℕ) := Fin n → Bool

private def coordinates (n : ℕ) [NeZero n] : Fin n ≃+ ZMod n := by
  let : CommRing (Fin n) := Fin.instCommRing n
  exact (ZMod.finEquiv n).toAddEquiv

private def indexedWords (n : ℕ) [NeZero n] : Words n ≃ Word n where
  toFun w i := w (coordinates n i)
  invFun w i := w ((coordinates n).symm i)
  left_inv w := funext fun i => congrArg w ((coordinates n).apply_symm_apply i)
  right_inv w := funext fun i => congrArg w ((coordinates n).symm_apply_apply i)

private theorem shift_indexed {n : ℕ} [NeZero n] (g : ZMod n) (w : Words n) :
    indexedWords n (g +ᵥ w) =
      (rotate n ^ ((coordinates n).symm g).val) (indexedWords n w) := by
  funext i
  rw [rotate_pow_apply]
  let k := (coordinates n).symm g
  change w (coordinates n i + g) = w (coordinates n (advance k.val i))
  have e : advance k.val i = i + k := Fin.ext (by simp only [advance_val, Fin.val_add])
  rw [e, map_add, (coordinates n).apply_symm_apply g]

private theorem fixed_is_constant {n : ℕ} [NeZero n] (w : Word n)
    (fixed : rotate n w = w) : w = fun _ => w ⟨0, NeZero.pos n⟩ := by
  funext i
  let z : Fin n := ⟨0, NeZero.pos n⟩
  have e : advance i.val z = i := Fin.ext (by simp [z, Nat.mod_eq_of_lt i.isLt])
  have eq := congrFun (pow_apply_eq_self_of_apply_eq_self fixed i.val) z
  rwa [rotate_pow_apply, e] at eq

private abbrev Factors (n : ℕ) := {c : Equiv.Perm (Word n) // c ∈ (rotate n).cycleFactorsFinset}

private noncomputable def label {n : ℕ} [NeZero n] (w : Word n) : Bool ⊕ Factors n := by
  classical
  exact if h : w ∈ (rotate n).support then
    .inr ⟨(rotate n).cycleOf w, cycleOf_mem_cycleFactorsFinset_iff.mpr h⟩
  else .inl (w ⟨0, NeZero.pos n⟩)

private theorem label_pow {n : ℕ} [NeZero n] (w : Word n) (k : ℕ) :
    label ((rotate n ^ k) w) = label w := by
  classical
  by_cases hm : w ∈ (rotate n).support
  · have hp : (rotate n ^ k) w ∈ (rotate n).support := pow_apply_mem_support.mpr hm
    simp only [label, dif_pos hm, dif_pos hp, Sum.inr.injEq, Subtype.mk.injEq]
    exact cycleOf_self_apply_pow (rotate n) k w
  · exact congrArg label (pow_apply_eq_self_of_apply_eq_self (notMem_support.mp hm) k)

private theorem label_eq_exists_rotation {n : ℕ} [NeZero n] {w v : Word n}
    (h : label w = label v) : ∃ k : Fin n, (rotate n ^ k.val) v = w := by
  classical
  by_cases hw : w ∈ (rotate n).support <;> by_cases hv : v ∈ (rotate n).support
  · have eq : (rotate n).cycleOf w = (rotate n).cycleOf v := by
      simpa only [label, dif_pos hw, dif_pos hv, Sum.inr.injEq, Subtype.mk.injEq] using h
    let c := (rotate n).cycleOf v
    have hc : c ∈ (rotate n).cycleFactorsFinset := cycleOf_mem_cycleFactorsFinset_iff.mpr hv
    have av : v ∈ c.support := (eq_cycleOf_of_mem_cycleFactorsFinset_iff _ _ hc v).mp rfl
    have aw : w ∈ c.support := (eq_cycleOf_of_mem_cycleFactorsFinset_iff _ _ hc w).mp eq.symm
    have cyc := isCycleOn_support_of_mem_cycleFactorsFinset hc
    have dvd : c.support.card ∣ n := (cyc.pow_apply_eq av).mp (by simp [rotate_pow_length])
    obtain ⟨k, hk, he⟩ := cyc.exists_pow_eq av aw
    exact ⟨⟨k, hk.trans_le (Nat.le_of_dvd (NeZero.pos n) dvd)⟩, he⟩
  · simp [label, hw, hv] at h
  · simp [label, hw, hv] at h
  · have val : w ⟨0, NeZero.pos n⟩ = v ⟨0, NeZero.pos n⟩ := by
      simpa only [label, dif_neg hw, dif_neg hv, Sum.inl.injEq] using h
    have eq : w = v := (fixed_is_constant w (notMem_support.mp hw)).trans
      ((congrArg (fun b : Bool => fun _ : Fin n => b) val).trans
        (fixed_is_constant v (notMem_support.mp hv)).symm)
    exact ⟨⟨0, NeZero.pos n⟩, by simpa using eq.symm⟩

private theorem label_surjective (n : ℕ) [NeZero n] : Function.Surjective (@label n _) := by
  classical
  rintro (b | ⟨c, hc⟩)
  · refine ⟨fun _ => b, ?_⟩
    have fixed : rotate n (fun _ => b) = fun _ => b := rfl
    simp [label, mem_support, fixed]
  · obtain ⟨w, hw⟩ := (mem_cycleFactorsFinset_iff.mp hc).1.nonempty_support
    have hm : w ∈ (rotate n).support := mem_cycleFactorsFinset_support_le hc hw
    refine ⟨w, ?_⟩
    simp only [label, dif_pos hm, Sum.inr.injEq, Subtype.mk.injEq]
    exact (cycle_is_cycleOf hw hc).symm

private noncomputable def orbitLabel (n : ℕ) [NeZero n] : Necklaces n → Bool ⊕ Factors n :=
  Quotient.lift (fun x => label (indexedWords n x)) (by
    intro a b hab
    obtain ⟨k, rfl⟩ := AddAction.orbitRel_apply.mp hab
    rw [shift_indexed, label_pow])

private theorem orbitLabel_bijective (n : ℕ) [NeZero n] : Function.Bijective (orbitLabel n) := by
  constructor
  · intro a b
    induction a, b using Quotient.inductionOn₂ with
    | h a b =>
      intro eq
      change label (indexedWords n a) = label (indexedWords n b) at eq
      obtain ⟨k, hk⟩ := label_eq_exists_rotation eq
      apply Quotient.sound
      apply AddAction.orbitRel_apply.mpr
      refine ⟨coordinates n k, (indexedWords n).injective ?_⟩
      rw [shift_indexed, (coordinates n).symm_apply_apply]
      exact hk
  · intro y
    obtain ⟨w, hw⟩ := label_surjective n y
    refine ⟨Quotient.mk'' ((indexedWords n).symm w), ?_⟩
    change label (indexedWords n ((indexedWords n).symm w)) = y
    simpa using hw

theorem cycles_eq_necklaces (n : ℕ) [NeZero n] :
    (rotate n).cycleFactorsFinset.card + 2 = OMA.S_oeis_a006946.binaryNecklaces n := by
  classical
  let e := Equiv.ofBijective (orbitLabel n) (orbitLabel_bijective n)
  have he := Nat.card_congr e
  rw [card_necklaces n, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_bool,
    Fintype.card_coe] at he
  omega

end DeBruijnOrbitIdentification

namespace OddBruijn
abbrev rotation := DeBruijnOddRuns.rotate
noncomputable abbrev orbitLabel {n : ℕ} [NeZero n] := @DeBruijnOrbitIdentification.label n _
theorem exists_rot_of_label_eq {n : ℕ} [NeZero n] {w v : Fin n → Bool}
    (he : orbitLabel w = orbitLabel v) : ∃ k : Fin n, (rotation n ^ k.val) v = w :=
  DeBruijnOrbitIdentification.label_eq_exists_rotation he

theorem labels_card (n : ℕ) [NeZero n] :
    Fintype.card (Bool ⊕ DeBruijnOrbitIdentification.Factors n) = OMA.S_oeis_a006946.binaryNecklaces n := by
  classical
  rw [Fintype.card_sum, Fintype.card_bool, Fintype.card_coe, Nat.add_comm]
  exact DeBruijnOrbitIdentification.cycles_eq_necklaces _
end OddBruijn

namespace OddBruijn
open OMA.S_oeis_a006946 OMA.R_oeis_a006946_R2

abbrev Word (n : ℕ) := Fin n → Bool

def wordPrefix {n : ℕ} (w : Word (n+1)) : Word n := fun i => w i.castSucc
def suffix {n : ℕ} (w : Word (n+1)) : Word n := fun i => w i.succ
def ones (n : ℕ) : Word n := fun _ => true

def missingFirst (n : ℕ) : Word (n+1) := Fin.cases false (fun _ => true)
def missingLast (n : ℕ) : Word (n+1) := Fin.lastCases false (fun _ => true)

def cut {n : ℕ} (c : Word n → Bool) : Finset (Word (n+1)) :=
  Finset.univ.filter (fun w => c (wordPrefix w) = true ∧ c (suffix w) = false)

@[simp] lemma mem_cut {n} {c : Word n → Bool} {w} :
    w ∈ cut c ↔ c (wordPrefix w) = true ∧ c (suffix w) = false := by simp [cut]

lemma shift_iff {n : ℕ} {u v : Word (n+1)} : shiftsTo u v ↔ suffix u = wordPrefix v := by
  constructor
  · intro h
    funext i
    exact h i.val (by have := i.isLt; omega)
  · intro h i hi
    exact congrFun h ⟨i,by omega⟩

lemma cut_independent {n : ℕ} (c : Word n → Bool) : isIndependent (cut c) := by
  intro u hu v hv huv
  obtain ⟨pu,su⟩ := mem_cut.mp hu
  obtain ⟨pv,sv⟩ := mem_cut.mp hv
  rcases huv.2 with h | h
  · rw [shift_iff.mp h,pv] at su
    contradiction
  · rw [shift_iff.mp h,pu] at sv
    contradiction

lemma ones_not_mem_cut {n : ℕ} (c : Word n → Bool) : ones (n+1) ∉ cut c := by
  intro h
  obtain ⟨ha,hb⟩ := mem_cut.mp h
  change c (ones n) = true at ha
  change c (ones n) = false at hb
  simp_all

/-- An incoming nonconstant neighbor of the all-one word begins with zero.
Its prefix has exactly that zero. -/
lemma prefix_of_shift_into_ones {m : ℕ} {w : Word (m+2)} (hne : w ≠ ones _)
    (h : shiftsTo w (ones _)) : wordPrefix w = missingFirst m := by
  have hs : suffix w = ones (m+1) := shift_iff.mp h
  have h0 : w 0 = false := by
    cases hv : w 0
    · rfl
    · apply False.elim ∘ hne
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hv
      · exact congrFun hs j
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact h0
  · simpa [missingFirst,wordPrefix,suffix,ones] using congrFun hs j.castSucc

/-- An outgoing nonconstant neighbor of the all-one word ends with zero.
Its suffix has exactly that zero. -/
lemma suffix_of_shift_out_of_ones {m : ℕ} {w : Word (m+2)} (hne : w ≠ ones _)
    (h : shiftsTo (ones _) w) : suffix w = missingLast m := by
  have hp : wordPrefix w = ones (m+1) := (shift_iff.mp h).symm
  have hl : w (Fin.last (m+1)) = false := by
    cases hv : w (Fin.last (m+1))
    · rfl
    · apply False.elim ∘ hne
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · exact hv
      · exact congrFun hp j
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa [missingLast,suffix] using hl
  · simpa [missingLast,suffix,wordPrefix,ones] using congrFun hp j.succ

/-- Adjoining the all-one word to a directed cut preserves independence
under two explicit boundary colors. -/
lemma cut_insert_independent {m : ℕ} (c : Word (m+1) → Bool)
    (hfirst : c (missingFirst m) = false) (hlast : c (missingLast m) = true) :
    isIndependent (insert (ones (m+2)) (cut c)) := by
  have safe {w} (hw : w ∈ cut c) : ¬ deBruijnAdj w (ones _) := by
    intro ⟨hne,hs⟩
    obtain ⟨cp,cs⟩ := mem_cut.mp hw
    rcases hs with hs | hs
    · rw [prefix_of_shift_into_ones hne hs,hfirst] at cp
      contradiction
    · rw [suffix_of_shift_out_of_ones hne hs,hlast] at cs
      contradiction
  intro u hu v hv huv
  rcases Finset.mem_insert.mp hu with rfl | hu
  · rcases Finset.mem_insert.mp hv with rfl | hv
    · exact huv.1 rfl
    · exact safe hv ⟨huv.1.symm,huv.2.symm⟩
  · rcases Finset.mem_insert.mp hv with rfl | hv
    · exact safe hu huv
    · exact cut_independent c _ hu _ hv huv

lemma cut_plus_one_le {m : ℕ} (c : Word (m+1) → Bool)
    (hfirst : c (missingFirst m) = false) (hlast : c (missingLast m) = true) :
    (cut c).card + 1 ≤ indepNum (m+2) := by
  have h := le_independence (cut_insert_independent c hfirst hlast)
  rwa [Finset.card_insert_of_notMem (ones_not_mem_cut c)] at h

lemma formula_one : 2 * indepNum 1 + binaryNecklaces 1 = 2^1 + 2 := by
  obtain ⟨S,hS,hc⟩ := maximum_exists 1
  have hub : S.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro u hu v hv
    by_contra hn
    exact hS _ hu _ hv ⟨hn,Or.inl (by intro i hi; omega)⟩
  have single : isIndependent ({ones 1} : Finset (Word 1)) := by
    intro u hu v hv h
    simp only [Finset.mem_singleton] at hu hv
    exact h.1 (hu.trans hv.symm)
  have hlow := le_independence single
  simp only [Finset.card_singleton] at hlow
  have hN : binaryNecklaces 1 = 2 := by decide
  omega

end OddBruijn

namespace OddBruijn
open OMA.S_oeis_a006946 DeBruijnOddChain

def Mono {n : ℕ} (c : Word n → Bool) (w : Word (n+1)) : Prop :=
  c (wordPrefix w) = c (suffix w)

/-- Distinct monochrome words have distinct rotation necklaces. -/
def UniqueMono {n : ℕ} (c : Word n → Bool) : Prop :=
  ∀ (w : Word (n+1)) (k : Fin (n+1)), Mono c w → Mono c ((rotation (n+1) ^ k.val) w) →
    (rotation (n+1) ^ k.val) w = w

lemma prefix_rotate {n : ℕ} (w : Word (n+1)) : wordPrefix (rotation (n+1) w) = suffix w :=
  (shift_iff.mp (shifts_rotate w)).symm

/-- Counting directed transitions and ties. Rotation balances the two directions. -/
theorem cut_balance {n : ℕ} (c : Word n → Bool) :
    2 * (cut c).card + (Finset.univ.filter (fun w : Word (n+1) => c (wordPrefix w) = c (suffix w))).card = 2 ^ (n+1) := by
  classical
  let p := fun w : Word (n+1) => c (wordPrefix w)
  let s := fun w : Word (n+1) => c (suffix w)
  have same : (∑ w, (if s w = true then 1 else 0 : ℕ)) =
      ∑ w, (if p w = true then 1 else 0 : ℕ) := by
    simpa only [p, s, prefix_rotate] using
      Equiv.sum_comp (rotation (n+1)) (fun w : Word (n+1) => if c (wordPrefix w) = true then (1 : ℕ) else 0)
  have localBalance (w : Word (n+1)) :
    2 * (if p w = true ∧ s w = false then 1 else 0 : ℕ) + (if p w = s w then 1 else 0) +
      (if s w = true then 1 else 0) = 1 + (if p w = true then 1 else 0) := by
    cases p w <;> cases s w <;> decide
  have total := Finset.sum_congr (s₁ := Finset.univ) rfl (fun w _ => localBalance w)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, same,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at total
  have h := Nat.add_right_cancel total
  simpa only [p,s,cut,Finset.sum_boole,Nat.cast_id,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_fin] using h

/-- Each monochrome rotation edge labels a different necklace. Constant words are
included in both the domain and the orbit count. -/
theorem mono_le_necklaces {n : ℕ} (c : Word n → Bool) (hu : UniqueMono c) :
    (Finset.univ.filter (fun w : Word (n+1) => c (wordPrefix w) = c (suffix w))).card ≤
      binaryNecklaces (n+1) := by
  classical
  let M := Finset.univ.filter (fun w : Word (n+1) => c (wordPrefix w) = c (suffix w))
  let L := fun w : M => orbitLabel w.val
  have inj : Function.Injective L := by
    intro a b hab
    obtain ⟨k,hk⟩ := exists_rot_of_label_eq hab
    have ha : Mono c a.val := (Finset.mem_filter.mp a.property).2
    have hb : Mono c b.val := (Finset.mem_filter.mp b.property).2
    apply Subtype.ext
    have h := hu b.val k hb (hk ▸ ha)
    exact hk.symm.trans h
  have hc := Fintype.card_le_of_injective L inj
  rwa [Fintype.card_coe,labels_card] at hc

theorem formula_from_coloring {m : ℕ} (ho : Odd (m+2)) (c : Word (m+1) → Bool)
    (hf : c (missingFirst m) = false) (hl : c (missingLast m) = true)
    (hu : UniqueMono c) :
    2 * indepNum (m+2) + binaryNecklaces (m+2) = 2 ^ (m+2) + 2 := by
  have ub := DeBruijnOddUpper.upper_bound (m+2) (by omega) ho
  have lo := cut_plus_one_le c hf hl
  have bal := cut_balance c
  have tie := mono_le_necklaces c hu
  change 2 * (cut c).card + _ = 2 ^ (m+2) at bal
  change _ ≤ binaryNecklaces (m+2) at tie
  omega

theorem odd_from_colorings
    (h : ∀ m : ℕ, Odd (m+2) → ∃ c : Word (m+1) → Bool,
      c (missingFirst m) = false ∧ c (missingLast m) = true ∧ UniqueMono c) :
    OMA.R_oeis_a006946_R2.H1 := by
  rintro (_ | _ | m) hn ho
  · omega
  · exact formula_one
  · obtain ⟨c,hf,hl,hu⟩ := h m ho
    exact formula_from_coloring ho c hf hl hu

end OddBruijn

namespace DeBruijnGeometry

/-- In units of π, a colored point belongs to the closed unit interval indexed by an
integer of the corresponding parity. An integral phase allows either color. -/
lemma colored_interval (x : ℝ) (c : Bool)
    (hp : 0 < Real.sin (Real.pi * x) → c = true)
    (hm : Real.sin (Real.pi * x) < 0 → c = false) :
    ∃ m : ℤ, (m : ℝ) ≤ x ∧ x ≤ (m : ℝ) + 1 ∧ (c = true ↔ Even m) := by
  let m := ⌊x⌋
  have hlo : (m : ℝ) ≤ x := Int.floor_le _
  have hhi : x < (m : ℝ) + 1 := Int.lt_floor_add_one _
  by_cases h : c = true ↔ Even m
  · exact ⟨m, hlo, hhi.le, h⟩
  have hx : x = (m : ℝ) := by
    by_contra hne
    have hu := lt_of_le_of_ne hlo (Ne.symm hne)
    have hsin : 0 < Real.sin (Real.pi * (x - m)) := Real.sin_pos_of_pos_of_lt_pi
      (mul_pos Real.pi_pos (by linarith)) (by nlinarith only [Real.pi_pos, mul_lt_mul_of_pos_left hhi Real.pi_pos])
    have heq : Real.sin (Real.pi * x) = (-1 : ℝ) ^ m * Real.sin (Real.pi * (x - m)) := by
      convert Real.sin_add_int_mul_pi (Real.pi * (x - m)) m using 2
      ring
    rcases Int.even_or_odd m with hev | hod
    · rw [hev.neg_one_zpow, one_mul] at heq
      exact h ⟨fun _ => hev, fun _ => hp (heq ▸ hsin)⟩
    · rw [hod.neg_one_zpow, neg_one_mul] at heq
      have hc := hm (by linarith)
      exact h (by simp [hc, Int.not_even_iff_odd.mpr hod])
  refine ⟨m - 1, ?_, ?_, ?_⟩
  · push_cast; linarith
  · push_cast; linarith
  · simp only [Int.even_iff] at h ⊢
    cases c <;> simp_all <;> omega

/-- A regular (2h+1)-gon viewed in steps of h crosses a line through its center
on every edge except one. Ties at vertices on the line may be colored either way. -/
theorem polygon_equal_edges (h : ℕ) (hh : 0 < h) (u : ℝ) (c : ℕ → Bool)
    (period : c (2*h+1) = c 0)
    (hp : ∀ k : ℕ, 0 < Real.sin (Real.pi * (u + k * ((2*(h:ℝ))/(2*h+1)))) → c k = true)
    (hm : ∀ k : ℕ, Real.sin (Real.pi * (u + k * ((2*(h:ℝ))/(2*h+1)))) < 0 → c k = false) :
    ((Finset.range (2*h+1)).filter fun k => c k = c (k+1)).card = 1 := by
  let n := 2*h+1
  let d : ℝ := (2*h)/(2*h+1 : ℝ)
  let x (k : ℕ) : ℝ := u + k*d
  choose m hlo hhi hcolor using fun k => colored_interval (x k) (c k) (hp k) (hm k)
  have hden : 0 < 2*(h : ℝ)+1 := by positivity
  have hd0 : 0 < d := div_pos (by positivity) hden
  have hd1 : d < 1 := (div_lt_one hden).mpr (by linarith)
  have hstep (k : ℕ) : x (k+1) = x k + d := by simp [x, add_mul, add_assoc]
  have hend : x n = x 0 + 2*(h : ℝ) := by
    simp [x, n, d]
    field_simp
  have step (k : ℕ) : m (k+1) = m k ∨ m (k+1) = m k + 1 := by
    have hl := hlo k
    have hr := hhi k
    have hl' := hlo (k+1)
    have hr' := hhi (k+1)
    rw [hstep] at hl' hr'
    have h1 : m k < m (k+1) + 1 := by exact_mod_cast (show (m k : ℝ) < (m (k+1) : ℝ) + 1 by linarith)
    have h2 : m (k+1) < m k + 2 := by exact_mod_cast (show (m (k+1) : ℝ) < (m k : ℝ) + 2 by linarith)
    omega
  have hsame (j k : ℕ) : c j = c k ↔ (m j % 2 = 0 ↔ m k % 2 = 0) := by
    rw [← Int.even_iff, ← Int.even_iff, ← hcolor, ← hcolor]
    cases c j <;> cases c k <;> simp
  have endLift : m n = m 0 + 2 * (h : ℤ) := by
    have hl := hlo 0
    have hr := hhi 0
    have hl' := hlo n
    have hr' := hhi n
    rw [hend] at hl' hr'
    have low : m 0 + 2*(h : ℤ) ≤ m n + 1 := by exact_mod_cast (show (m 0 : ℝ) + 2*(h : ℝ) ≤ (m n : ℝ) + 1 by linarith)
    have high : m n ≤ m 0 + 2*(h : ℤ) + 1 := by exact_mod_cast (show (m n : ℝ) ≤ (m 0 : ℝ) + 2*(h : ℝ) + 1 by linarith)
    have hp := (hsame n 0).mp period
    omega
  have count (j : ℕ) : (((Finset.range j).filter fun k => c k = c (k+1)).card : ℤ) + (m j - m 0) = j := by
    induction j with
    | zero => simp
    | succ j ih =>
      obtain h | h := step j
      · have hc : c j = c (j+1) := (hsame _ _).mpr (by rw [h])
        have hn : j ∉ (Finset.range j).filter (fun k => c k = c (k+1)) := by simp
        rw [Finset.range_add_one, Finset.filter_insert, if_pos hc, Finset.card_insert_of_notMem hn]
        push_cast
        omega
      · have hc : c j ≠ c (j+1) := fun he => by
          have := (hsame _ _).mp he
          omega
        rw [Finset.range_add_one, Finset.filter_insert, if_neg hc]
        push_cast
        omega
  have hc := count n
  rw [endLift] at hc
  dsimp [n] at hc ⊢
  omega

end DeBruijnGeometry

namespace DeBruijnPhase

/-- The real phase advances towards the opposite half-plane on a regular necklace.
Reflecting the argument in π/2 lets the rotation use a positive step. -/
theorem reflected_phase (v : ℕ → ℂ) (d : ℝ)
    (step : ∀ k, v (k+1) * Complex.exp ((d : ℂ) * Complex.I) = v k) (k : ℕ) :
    (v k).im = ‖v 0‖ * Real.sin (Real.pi - (v 0).arg + (k:ℝ)*d) := by
  have polar (i : ℕ) : v i = (‖v 0‖ : ℂ) *
      Complex.exp ((((v 0).arg - (i:ℝ)*d : ℝ) : ℂ) * Complex.I) := by
    induction i with
    | zero => simp
    | succ i ih =>
      apply mul_right_cancel₀ (Complex.exp_ne_zero ((d:ℂ) * Complex.I))
      rw [step, ih, mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
  rw [polar, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.exp_ofReal_mul_I_im]
  congr 1
  rw [show Real.pi - (v 0).arg + (k:ℝ)*d =
    Real.pi - ((v 0).arg - (k:ℝ)*d) by ring, Real.sin_pi_sub]

end DeBruijnPhase

namespace DeBruijnPhase

theorem regular_orbit (h : ℕ) (hh : 0 < h) {W U : Type*} [Finite W]
    (r : Equiv.Perm W) (state : W → U) (score : U → ℝ) (v : W → ℂ)
    (period : r ^ (2*h+1) = 1)
    (rot : ∀ w, v (r w) * Complex.exp
      (((Real.pi * (2*(h:ℝ)/(2*h+1)) : ℝ) : ℂ)*Complex.I) = v w)
    (im : ∀ w, score (state w) = (v w).im) :
    ∀ c : U → Bool, (∀ u, 0 < score u → c u = true) →
      (∀ u, score u < 0 → c u = false) →
      ∀ x y, ¬ v x = 0 → r.SameCycle x y →
        c (state x) = c (state (r x)) → c (state y) = c (state (r y)) → x = y := by
  intro c pos neg x y hx orbit eqx eqy
  let n := 2*h+1
  let d : ℝ := 2*(h:ℝ)/(2*h+1)
  let seq (k : ℕ) := (r ^ k) x
  let colors (k : ℕ) := c (state (seq k))
  have seq_succ (k) : seq (k+1) = r (seq k) := by
    simp only [seq, pow_succ', Equiv.Perm.mul_apply]
  have seq_zero : seq 0 = x := rfl
  have seq_per : seq n = seq 0 := by simp [seq, n, period]
  let phase : ℝ := (Real.pi - (v x).arg) / Real.pi
  have scale_pos : 0 < ‖v x‖ := norm_pos_iff.mpr hx
  have phases (k : ℕ) :
      score (state (seq k)) = ‖v x‖ * Real.sin (Real.pi * (phase + k * d)) := by
    rw [im, reflected_phase (fun k => v (seq k)) (Real.pi * d) (fun k => by
      rw [seq_succ]; exact rot _) k]
    rw [seq_zero]
    congr 2
    dsimp [phase]
    field_simp [Real.pi_ne_zero]
  have unique := DeBruijnGeometry.polygon_equal_edges h hh phase colors
    (by change c (state (seq n)) = c (state (seq 0)); rw [seq_per])
    (fun k ht => pos _ (by rw [phases]; exact mul_pos scale_pos ht))
    (fun k ht => neg _ (by rw [phases]; exact mul_neg_of_pos_of_neg scale_pos ht))
  obtain ⟨i,hi⟩ := orbit.exists_nat_pow_eq
  let j := i % n
  have hj : j < n := Nat.mod_lt _ (by dsimp [n]; omega)
  have sq : seq j = y := by
    have pe : r ^ j = r ^ i := calc
      r ^ j = r ^ (i % n + n * (i / n)) := by rw [pow_add, pow_mul, period, one_pow, mul_one]
      _ = r ^ i := congrArg (r ^ ·) (Nat.mod_add_div i n)
    exact (congrArg (fun f : Equiv.Perm W => f x) pe).trans hi
  let edges := (Finset.range n).filter fun k => colors k = colors (k+1)
  have mem (k : ℕ) (hk : k < n) (eq : c (state (seq k)) = c (state (r (seq k)))) :
      k ∈ edges :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, by simpa only [colors,seq_succ] using eq⟩
  have zero_mem := mem 0 (by dsimp [n]; omega) (by simpa only [seq_zero] using eqx)
  have j_mem := mem j hj (by simpa only [sq] using eqy)
  have card : edges.card ≤ 1 := unique.le
  have hj0 : 0 = j := Finset.card_le_one.mp card 0 zero_mem j j_mem
  exact (congrArg seq hj0).trans sq

end DeBruijnPhase

namespace DeBruijnFourier

noncomputable def coeff {n : ℕ} (z : ℂ) (w : Fin n → Bool) : ℂ :=
  ∑ j : Fin n, if w j then z ^ j.val else 0

noncomputable def score {m : ℕ} (z : ℂ) (u : Fin m → Bool) : ℂ :=
  ∑ j : Fin m, if u j then z ^ (j.val + 1) else 0

theorem coeff_split {m : ℕ} (z : ℂ) (w : Fin (m+1) → Bool) :
    coeff z w = (if w 0 then 1 else 0) + score z (fun j => w j.succ) := by
  rw [coeff, Fin.sum_univ_succ]
  simp [score, Fin.val_succ]

theorem score_im_suffix {m : ℕ} (z : ℂ) (w : Fin (m+1) → Bool) :
    (score z (fun j => w j.succ)).im = (coeff z w).im := by
  rw [coeff_split]
  cases w 0 <;> simp

theorem zero_suffix_injective {m : ℕ} {z : ℂ} {w v : Fin (m+1) → Bool}
    (hw : coeff z w = 0) (hv : coeff z v = 0)
    (eq : (fun j : Fin m => w j.succ) = fun j => v j.succ) : w = v := by
  rw [coeff_split, eq] at hw
  rw [coeff_split] at hv
  have heads : w 0 = v 0 := by
    by_contra ne
    cases ha : w 0 <;> cases hb : v 0 <;> simp_all
  funext i
  exact Fin.cases heads (fun j => congrFun eq j) i

theorem coeff_rotate_mul {m : ℕ} {z : ℂ} (hz : z^(m+1) = 1)
    (w : Fin (m+1) → Bool) :
    coeff z (fun i => w (finRotate (m+1) i)) * z = coeff z w := by
  rw [coeff, Fin.sum_univ_castSucc, add_mul, Finset.sum_mul, coeff_split, score]
  have rot (i : Fin m) : finRotate (m+1) i.castSucc = i.succ :=
    finRotate_of_lt i.isLt
  simp only [rot, finRotate_last, Fin.val_castSucc, Fin.val_last]
  have term (i : Fin m) :
      (if w i.succ then z ^ i.val else 0) * z = if w i.succ then z^(i.val+1) else 0 := by
    cases w i.succ <;> simp [pow_succ]
  simp_rw [term]
  rw [add_comm]
  congr 1
  cases w 0 <;> simp [← pow_succ, hz]

theorem score_true {m : ℕ} {z : ℂ} (hz : IsPrimitiveRoot z (m+1)) (hm : 0 < m) :
    score z (fun _ : Fin m => true) = -1 := by
  have ge : coeff z (fun _ : Fin (m+1) => true) = 0 := by
    simpa [coeff, Fin.sum_univ_eq_sum_range] using hz.geom_sum_eq_zero (by omega)
  rw [coeff_split] at ge
  simpa using (eq_neg_of_add_eq_zero_left (by simpa [add_comm] using ge :
      score z (fun _ : Fin m => true) + 1 = 0))

theorem score_hole {m : ℕ} (z : ℂ) (i : Fin m) :
    score z (fun j => decide (j ≠ i)) = score z (fun _ : Fin m => true) - z^(i.val+1) := by
  apply eq_sub_iff_add_eq.mpr
  unfold score
  simp only [decide_eq_true_eq, ite_not, ite_true]
  calc
    _ = (∑ j : Fin m, ((if j = i then 0 else z^(j.val+1)) + (if j = i then z^(j.val+1) else 0))) := by
      rw [Finset.sum_add_distrib]
      simp
    _ = _ := Finset.sum_congr rfl fun j _ => by by_cases h : j = i <;> simp [h]

theorem incoming_score_neg {m : ℕ} {z : ℂ} (hz : IsPrimitiveRoot z (m+2))
    (him : 0 < z.im) :
    (score z (fun j : Fin (m+1) => decide (j ≠ 0))).im < 0 := by
  rw [score_hole, score_true hz (by omega)]
  simpa using him

theorem outgoing_score_pos {m : ℕ} {z : ℂ} (hz : IsPrimitiveRoot z (m+2))
    (him : 0 < z.im) :
    0 < (score z (fun j : Fin (m+1) => decide (j ≠ Fin.last m))).im := by
  rw [score_hole, score_true hz (by omega), Fin.val_last]
  have hne := hz.ne_zero (by omega)
  have e : z^(m+1) = z⁻¹ := by
    apply mul_right_cancel₀ hne
    rw [← pow_succ, hz.pow_eq_one, inv_mul_cancel₀ hne]
  rw [e, Complex.sub_im, Complex.inv_im]
  simp only [Complex.neg_im, Complex.one_im, neg_zero, zero_sub, neg_div, neg_neg]
  exact div_pos him (Complex.normSq_pos.mpr hne)

noncomputable def root (h : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((h : ℂ) / (↑(2*h+1 : ℕ) : ℂ)))

theorem primitive_root (h : ℕ) : IsPrimitiveRoot (root h) (2*h+1) :=
  Complex.isPrimitiveRoot_exp_of_coprime h _ (by omega)
    ((Nat.coprime_mul_right_add_right h 1 2).mpr (Nat.coprime_one_right _))

theorem root_as_angle (h : ℕ) :
    root h = Complex.exp (((2 * Real.pi * h / (2*h+1 : ℝ) : ℝ) : ℂ) * Complex.I) := by
  unfold root
  congr 1
  push_cast
  ring

theorem root_im_pos {h : ℕ} (hh : 0 < h) : 0 < (root h).im := by
  rw [root_as_angle, Complex.exp_ofReal_mul_I_im]
  have pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith [Real.pi_pos]

end DeBruijnFourier

namespace DeBruijnFourier

theorem root_as_step (h : ℕ) :
    root h = Complex.exp (((Real.pi * (2*h / (2*h+1) : ℝ) : ℝ) : ℂ) * Complex.I) := by
  rw [root_as_angle]
  congr 3
  ring

end DeBruijnFourier

namespace DeBruijnTieColors

/-- In a finite permutation one can alternate two colors on every cycle except at a
single designated edge. This also applies to cycles of length one. -/
theorem exists_cycle_coloring {W : Type*} [Finite W] (r : Equiv.Perm W) :
    ∃ c : W → Bool, ∀ x y, r.SameCycle x y →
      c x = c (r x) → c y = c (r y) → x = y := by
  classical
  let Q := Quotient (Equiv.Perm.SameCycle.setoid r)
  let label : W → Q := fun w => Quotient.mk _ w
  let rep : W → W := fun w => (label w).out
  have rep_eq {x y : W} (h : r.SameCycle x y) : rep x = rep y :=
    congrArg Quotient.out (Quotient.sound h : label x = label y)
  have connected (x : W) : r.SameCycle (rep x) x := by
    exact Quotient.exact (Quotient.out_eq (label x))
  have reach (x : W) : ∃ k : ℕ, (r ^ k) (rep x) = x :=
    (connected x).exists_nat_pow_eq
  let pos : W → ℕ := fun x => Nat.find (reach x)
  have at_pos (x : W) : (r ^ pos x) (rep x) = x := Nat.find_spec (reach x)
  have next_pos (x : W) (hn : r x ≠ rep x) : pos (r x) = pos x + 1 := by
    have hre : rep (r x) = rep x := rep_eq (by simp [Equiv.Perm.SameCycle.rfl])
    have step (k : ℕ) (v : W) : (r ^ (k + 1)) v = r ((r ^ k) v) := by
      rw [pow_succ', Equiv.Perm.mul_apply]
    have ub : pos (r x) ≤ pos x + 1 := Nat.find_min' (reach (r x)) (by
      rw [hre, step, at_pos])
    have nonzero : pos (r x) ≠ 0 := by
      intro hz
      have e := at_pos (r x)
      rw [hz, pow_zero, hre] at e
      exact hn e.symm
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero nonzero
    have e := at_pos (r x)
    rw [hj, hre, step] at e
    have lb : pos x ≤ j := Nat.find_min' (reach x) (r.injective e)
    omega
  let color : W → Bool := fun x => decide (pos x % 2 = 0)
  have last (x : W) (he : color x = color (r x)) : r x = rep x := by
    by_contra hn
    have h := next_pos x hn
    change decide (pos x % 2 = 0) = decide (pos (r x) % 2 = 0) at he
    simp only [decide_eq_decide] at he
    omega
  exact ⟨color,fun x y h hx hy =>
    r.injective ((last x hx).trans ((rep_eq h).trans (last y hy).symm))⟩

/-- The color of a projected state can be prescribed by its unique zero-coefficient
word. Outside that subset it keeps an arbitrary initial coloring. -/
theorem extend_projected_colors {W U : Type*} (zero : W → Prop) (state : W → U)
    (inj : Set.InjOn state {w | zero w}) (special : W → Bool) (base : U → Bool) :
    ∃ c : U → Bool,
      (∀ w, zero w → c (state w) = special w) ∧
      (∀ u, (∀ w, zero w → state w ≠ u) → c u = base u) := by
  classical
  let c := fun u : U => if h : ∃ w, zero w ∧ state w = u then special h.choose else base u
  refine ⟨c,?_,?_⟩
  · intro w hw
    have hex : ∃ v, zero v ∧ state v = state w := ⟨w,hw,rfl⟩
    exact (dif_pos hex).trans (congrArg special (inj hex.choose_spec.1 hw hex.choose_spec.2))
  · intro u hu
    exact dif_neg (by rintro ⟨w,hw,e⟩; exact hu w hw e)

/-- Glue the two colorings: a signed state may be changed only on the axis.
The zero-coefficient rotations then alternate around their own disjoint cycles. -/
theorem color_orbits {W U : Type*} [Finite W] (r : Equiv.Perm W)
    (state : W → U) (score : U → ℝ) (zero : W → Prop)
    (invariant : ∀ {x y}, r.SameCycle x y → zero x → zero y)
    (injective : Set.InjOn state {w | zero w})
    (on_axis : ∀ x, zero x → score (state x) = 0)
    (regular : ∀ c : U → Bool,
      (∀ u, 0 < score u → c u = true) → (∀ u, score u < 0 → c u = false) →
      ∀ x y, ¬ zero x → r.SameCycle x y →
        c (state x) = c (state (r x)) → c (state y) = c (state (r y)) → x = y) :
    ∃ c : U → Bool, (∀ u, 0 < score u → c u = true) ∧
      (∀ u, score u < 0 → c u = false) ∧ ∀ x y, r.SameCycle x y →
        c (state x) = c (state (r x)) → c (state y) = c (state (r y)) → x = y := by
  classical
  obtain ⟨special, hs⟩ := exists_cycle_coloring r
  obtain ⟨c, hc, base⟩ := extend_projected_colors zero state injective special
    (fun u => decide (0 < score u))
  have away {u : U} (hu : score u ≠ 0) :
      c u = decide (0 < score u) :=
    base u (by rintro w hw rfl; exact hu (on_axis w hw))
  have positive (u) (hu : 0 < score u) : c u = true := by
    rw [away (ne_of_gt hu)]
    exact decide_eq_true hu
  have negative (u) (hu : score u < 0) : c u = false := by
    rw [away (ne_of_lt hu)]
    exact decide_eq_false (not_lt.mpr hu.le)
  refine ⟨c, positive, negative, ?_⟩
  intro x y hxy hx hy
  by_cases hz : zero x
  · have zy := invariant hxy hz
    have stable (w) (hw : zero w) : zero (r w) :=
      invariant ((Equiv.Perm.SameCycle.refl r w).apply_right) hw
    exact hs x y hxy ((hc x hz).symm.trans (hx.trans (hc (r x) (stable x hz))))
      ((hc y zy).symm.trans (hy.trans (hc (r y) (stable y zy))))
  · exact regular c positive negative x y hz hxy hx hy

end DeBruijnTieColors

namespace OddBruijn
open DeBruijnFourier

lemma unique_of_suffix_edges {n : ℕ} (c : Word n → Bool)
    (edges : ∀ x y, (rotation (n+1)).SameCycle x y →
      c (suffix x) = c (suffix (rotation (n+1) x)) →
      c (suffix y) = c (suffix (rotation (n+1) y)) → x = y) : UniqueMono c := by
  let r := rotation (n+1)
  have monoPrev (w : Word (n+1)) (h : Mono c w) :
      c (suffix (r.symm w)) = c (suffix (r (r.symm w))) := by
    have link := prefix_rotate (r.symm w)
    change wordPrefix (r (r.symm w)) = suffix (r.symm w) at link
    rw [← link, Equiv.apply_symm_apply]
    exact h
  intro w k hw hv
  let v := (r ^ k.val) w
  have same : r.SameCycle (r.symm w) (r.symm v) := by
    simpa [v] using Equiv.Perm.SameCycle.refl r w
  have eq := edges (r.symm w) (r.symm v) same (monoPrev _ hw) (monoPrev _ hv)
  exact (r.symm.injective eq).symm

lemma missingFirst_eq (m : ℕ) : missingFirst m = fun j => decide (j ≠ 0) := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j <;> simp [missingFirst]

lemma missingLast_eq (m : ℕ) : missingLast m = fun j => decide (j ≠ Fin.last m) := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [missingLast, Fin.castSucc_ne_last]

/-- The Fourier coloring yields a maximum independent set at every odd order. -/
theorem odd_independence : OMA.R_oeis_a006946_R2.H1 := by
  apply odd_from_colorings
  intro m ho
  obtain ⟨h,he⟩ := ho
  have hn : m+2 = 2*h+1 := by omega
  have hh : 0 < h := by omega
  let z := root h
  let r := rotation (m+2)
  let s := fun u : Word (m+1) => (score z u).im
  let v := fun w : Word (m+2) => coeff z w
  have hz : IsPrimitiveRoot z (m+2) := hn ▸ primitive_root h
  have rot (w) : v (r w) * z = v w := coeff_rotate_mul hz.pow_eq_one w
  have imag (w) : s (suffix w) = (v w).im := score_im_suffix z w
  have period : r ^ (2*h+1) = 1 := hn ▸ DeBruijnOddRuns.rotate_pow_length (m+2)
  have rotExp (w) : v (r w) * Complex.exp (((Real.pi*(2*(h:ℝ)/(2*h+1)) : ℝ):ℂ)*Complex.I) = v w := by
    rw [← root_as_step]
    exact rot w
  have stable {x y} (hxy : r.SameCycle x y) (hx : v x = 0) : v y = 0 := by
    obtain ⟨k,rfl⟩ := hxy.exists_nat_pow_eq
    clear hxy
    induction k with
    | zero => simpa using hx
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact (mul_eq_zero.mp ((rot _).trans ih)).resolve_right (hz.ne_zero (by omega))
  have inj : Set.InjOn suffix {w : Word (m+2) | v w = 0} :=
    fun _ hx _ hy e => zero_suffix_injective hx hy e
  have axis (w) (hw : v w = 0) : s (suffix w) = 0 := by rw [imag, hw, Complex.zero_im]
  obtain ⟨c,cp,cn,ce⟩ := DeBruijnTieColors.color_orbits r suffix s (fun w => v w = 0)
    stable inj axis (DeBruijnPhase.regular_orbit h hh r suffix s v period rotExp imag)
  refine ⟨c, cn _ ?_, cp _ ?_, unique_of_suffix_edges c ce⟩
  · rw [missingFirst_eq]
    exact incoming_score_neg hz (root_im_pos hh)
  · rw [missingLast_eq]
    exact outgoing_score_pos hz (root_im_pos hh)

end OddBruijn

theorem OMA.reusedParent : OMA.R_oeis_a006946_R2.H1 := OddBruijn.odd_independence

end OMA.Reuse6946

theorem OMA.solution : OMA.R_oeis_a006946_R2_H1_R1.H1 := by
  intro n hn hp
  exact le_of_eq (OMA.Reuse6946.OMA.reusedParent n (by omega) (hp.odd_of_ne_two (by omega))).symm
