import OMAStatements.S_mo_288270

open OMA.S_mo_288270

namespace OMA.P_mo_288270

noncomputable section

open Polynomial

/-! ### Part 1: Ordered polynomial ring `ℚ[X]` with `X > ℚ` -/

/-- Wrapper around `Polynomial ℚ` endowed with the infinite-`X` order (`0 < p` iff `0 < p.leadingCoeff`). -/
structure PolyInf : Type where
  val : Polynomial ℚ
  deriving DecidableEq

namespace PolyInf

instance : Zero PolyInf := ⟨⟨0⟩⟩
instance : One PolyInf := ⟨⟨1⟩⟩
instance : Add PolyInf := ⟨fun p q => ⟨p.val + q.val⟩⟩
instance : Sub PolyInf := ⟨fun p q => ⟨p.val - q.val⟩⟩
instance : Neg PolyInf := ⟨fun p => ⟨-p.val⟩⟩
instance : Mul PolyInf := ⟨fun p q => ⟨p.val * q.val⟩⟩
instance : NatCast PolyInf := ⟨fun n => ⟨(n : Polynomial ℚ)⟩⟩
instance : IntCast PolyInf := ⟨fun n => ⟨(n : Polynomial ℚ)⟩⟩

theorem ext {p q : PolyInf} (h : p.val = q.val) : p = q := by
  cases p; cases q; congr

@[simp] theorem val_zero : (0 : PolyInf).val = 0 := rfl
@[simp] theorem val_one : (1 : PolyInf).val = 1 := rfl
@[simp] theorem val_add (p q : PolyInf) : (p + q).val = p.val + q.val := rfl
@[simp] theorem val_sub (p q : PolyInf) : (p - q).val = p.val - q.val := rfl
@[simp] theorem val_neg (p : PolyInf) : (-p).val = -p.val := rfl
@[simp] theorem val_mul (p q : PolyInf) : (p * q).val = p.val * q.val := rfl
@[simp] theorem val_natCast (n : ℕ) : (n : PolyInf).val = (n : Polynomial ℚ) := rfl
@[simp] theorem val_intCast (n : ℤ) : (n : PolyInf).val = (n : Polynomial ℚ) := rfl

instance : CommRing PolyInf where
  add_assoc a b c := ext (add_assoc _ _ _)
  zero_add a := ext (zero_add _)
  add_zero a := ext (add_zero _)
  nsmul := nsmulRec
  add_comm a b := ext (add_comm _ _)
  left_distrib a b c := ext (left_distrib _ _ _)
  right_distrib a b c := ext (right_distrib _ _ _)
  zero_mul a := ext (zero_mul _)
  mul_zero a := ext (mul_zero _)
  mul_assoc a b c := ext (mul_assoc _ _ _)
  one_mul a := ext (one_mul _)
  mul_one a := ext (mul_one _)
  neg_add_cancel a := ext (neg_add_cancel _)
  sub_eq_add_neg a b := ext (sub_eq_add_neg _ _)
  zsmul := zsmulRec
  mul_comm a b := ext (mul_comm _ _)
  natCast_zero := ext Nat.cast_zero
  natCast_succ n := ext (Nat.cast_succ n)
  intCast_ofNat n := ext (Int.cast_natCast n)
  intCast_negSucc n := ext (Int.cast_negSucc n)

instance : Nontrivial PolyInf :=
  ⟨⟨0, 1, fun h => zero_ne_one (congrArg PolyInf.val h)⟩⟩

private theorem leadingCoeff_add_of_natDegree_lt' {p q : Polynomial ℚ}
    (h : p.natDegree < q.natDegree) : (p + q).leadingCoeff = q.leadingCoeff := by
  have hdeg : (p + q).natDegree = q.natDegree :=
    Polynomial.natDegree_add_eq_right_of_natDegree_lt h
  rw [Polynomial.leadingCoeff, hdeg, Polynomial.coeff_add,
    Polynomial.coeff_eq_zero_of_natDegree_lt h, zero_add]
  rfl

private theorem add_leadingCoeff_pos {p q : Polynomial ℚ}
    (hp : 0 < p.leadingCoeff) (hq : 0 < q.leadingCoeff) :
    0 < (p + q).leadingCoeff := by
  rcases lt_trichotomy p.natDegree q.natDegree with hlt | heq | hgt
  · rw [leadingCoeff_add_of_natDegree_lt' hlt]
    exact hq
  · have hp' : 0 < p.coeff q.natDegree := by simpa [Polynomial.leadingCoeff, heq] using hp
    have hq' : 0 < q.coeff q.natDegree := hq
    have hne : p.coeff q.natDegree + q.coeff q.natDegree ≠ 0 := by linarith
    have hdeg : (p + q).natDegree = q.natDegree := by
      apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      · exact (Polynomial.natDegree_add_le p q).trans (by simp [heq])
      · simpa using hne
    rw [Polynomial.leadingCoeff, hdeg, Polynomial.coeff_add]
    exact add_pos hp' hq'
  · rw [add_comm, leadingCoeff_add_of_natDegree_lt' hgt]
    exact hp

instance : LinearOrder PolyInf where
  le p q := 0 ≤ (q.val - p.val).leadingCoeff
  lt p q := 0 < (q.val - p.val).leadingCoeff
  le_refl p := by simp
  le_trans p q r hpq hqr := by
    by_cases hpq0 : q.val - p.val = 0
    · have hpq' : p = q := ext (sub_eq_zero.mp hpq0).symm
      simpa [hpq'] using hqr
    · by_cases hqr0 : r.val - q.val = 0
      · have hqr' : q = r := ext (sub_eq_zero.mp hqr0).symm
        simpa [← hqr'] using hpq
      · have hp : 0 < (q.val - p.val).leadingCoeff :=
          lt_of_le_of_ne hpq (Ne.symm (Polynomial.leadingCoeff_ne_zero.mpr hpq0))
        have hq : 0 < (r.val - q.val).leadingCoeff :=
          lt_of_le_of_ne hqr (Ne.symm (Polynomial.leadingCoeff_ne_zero.mpr hqr0))
        have hsum : (q.val - p.val) + (r.val - q.val) = r.val - p.val := by ring
        rw [← hsum]
        exact le_of_lt (add_leadingCoeff_pos hp hq)
  le_antisymm p q hpq hqp := by
    by_contra hne
    have hsub : q.val - p.val ≠ 0 := fun h => hne (ext (sub_eq_zero.mp h).symm)
    have hsub' : p.val - q.val ≠ 0 := fun h => hne (ext (sub_eq_zero.mp h))
    have hp : 0 < (q.val - p.val).leadingCoeff :=
      lt_of_le_of_ne hpq (Ne.symm (Polynomial.leadingCoeff_ne_zero.mpr hsub))
    have hq : 0 < (p.val - q.val).leadingCoeff :=
      lt_of_le_of_ne hqp (Ne.symm (Polynomial.leadingCoeff_ne_zero.mpr hsub'))
    have hneg : p.val - q.val = -(q.val - p.val) := by ring
    rw [hneg, Polynomial.leadingCoeff_neg] at hq
    linarith
  le_total p q := by
    rcases le_total (0 : ℚ) (q.val - p.val).leadingCoeff with h | h
    · exact Or.inl h
    · right
      have hneg : p.val - q.val = -(q.val - p.val) := by ring
      show 0 ≤ (p.val - q.val).leadingCoeff
      rw [hneg, Polynomial.leadingCoeff_neg]
      linarith
  lt_iff_le_not_ge p q := by
    constructor
    · intro h
      refine ⟨le_of_lt h, ?_⟩
      show ¬ (0 ≤ (p.val - q.val).leadingCoeff)
      have hneg : p.val - q.val = -(q.val - p.val) := by ring
      rw [hneg, Polynomial.leadingCoeff_neg]
      linarith
    · rintro ⟨hle, hnot⟩
      have hneg : p.val - q.val = -(q.val - p.val) := by ring
      have hnot' : ¬ (0 ≤ (p.val - q.val).leadingCoeff) := hnot
      rw [hneg, Polynomial.leadingCoeff_neg] at hnot'
      linarith
  toDecidableLE := Classical.decRel _
  toDecidableEq := inferInstance
  toDecidableLT := Classical.decRel _

private theorem le_iff (p q : PolyInf) : p ≤ q ↔ 0 ≤ (q.val - p.val).leadingCoeff := Iff.rfl
private theorem lt_iff (p q : PolyInf) : p < q ↔ 0 < (q.val - p.val).leadingCoeff := Iff.rfl

instance : ZeroLEOneClass PolyInf where
  zero_le_one := by
    rw [le_iff]
    simp

instance : IsOrderedAddMonoid PolyInf where
  add_le_add_left a b hab c := by
    rw [le_iff] at hab ⊢
    simpa [add_sub_add_right_eq_sub] using hab

instance : IsStrictOrderedRing PolyInf :=
  IsStrictOrderedRing.of_mul_pos fun a b ha hb => by
    rw [lt_iff] at ha hb ⊢
    simp only [val_mul, val_zero, sub_zero, Polynomial.leadingCoeff_mul] at ha hb ⊢
    exact mul_pos ha hb

end PolyInf

/-! ### Part 2: Diagonalization sequence `aSeq p k` over primes `p` -/

private def polyToList (Q : Polynomial ℤ) : List ℤ :=
  if Q = 0 then [] else (List.range (Q.natDegree + 1)).map Q.coeff

private theorem polyToList_injective : Function.Injective polyToList := by
  intro Q₁ Q₂ h
  by_cases h1 : Q₁ = 0 <;> by_cases h2 : Q₂ = 0
  · rw [h1, h2]
  · simp [polyToList, h1, h2] at h
  · simp [polyToList, h1, h2] at h
  · simp only [polyToList, if_neg h1, if_neg h2] at h
    have hlen : Q₁.natDegree + 1 = Q₂.natDegree + 1 := by
      have := congrArg List.length h
      simpa using this
    have hdeg : Q₁.natDegree = Q₂.natDegree := by omega
    ext k
    by_cases hk : k ≤ Q₁.natDegree
    · have hk1 : k < ((List.range (Q₁.natDegree + 1)).map Q₁.coeff).length := by simpa using Nat.lt_succ_of_le hk
      have hk2 : k < ((List.range (Q₂.natDegree + 1)).map Q₂.coeff).length := by
        simpa [hdeg] using Nat.lt_succ_of_le hk
      have helem := congrArg (fun l : List ℤ => l[k]?) h
      simp only [List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk2, Option.some.injEq,
        List.getElem_map, List.getElem_range] at helem
      exact helem
    · have hk1 : Q₁.natDegree < k := lt_of_not_ge hk
      have hk2 : Q₂.natDegree < k := hdeg ▸ hk1
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk1, Polynomial.coeff_eq_zero_of_natDegree_lt hk2]

private instance : Countable (Polynomial ℤ) :=
  polyToList_injective.countable

private def enumPolyRaw : ℕ → Polynomial ℤ :=
  Classical.choose (exists_surjective_nat (Polynomial ℤ))

private theorem enumPolyRaw_surj : Function.Surjective enumPolyRaw :=
  Classical.choose_spec (exists_surjective_nat (Polynomial ℤ))

private def P (m : ℕ) : Polynomial ℤ :=
  if enumPolyRaw m = 0 then 1 else enumPolyRaw m

private theorem P_ne_zero (m : ℕ) : P m ≠ 0 := by
  dsimp [P]
  split_ifs with h
  · exact one_ne_zero
  · exact h

private theorem exists_P_eq (Q : Polynomial ℤ) (hQ : Q ≠ 0) : ∃ m : ℕ, P m = Q := by
  obtain ⟨m, hm⟩ := enumPolyRaw_surj Q
  refine ⟨m, ?_⟩
  dsimp [P]
  rw [if_neg (hm.symm ▸ hQ), hm]

private def K (p : ℕ) : ℕ :=
  if hp : 0 < p then
    ((Finset.range (p + 1)).filter (fun k => ∑ i ∈ Finset.range k, (P i).natDegree < p)).max'
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ p), by simpa using hp⟩⟩
  else 0

private theorem K_spec {p : ℕ} (hp : 0 < p) :
    ∑ i ∈ Finset.range (K p), (P i).natDegree < p := by
  have hmem : K p ∈ (Finset.range (p + 1)).filter (fun k => ∑ i ∈ Finset.range k, (P i).natDegree < p) := by
    unfold K
    rw [dif_pos hp]
    exact Finset.max'_mem _ _
  exact (Finset.mem_filter.mp hmem).2

private theorem le_K {p k : ℕ} (hp : 0 < p) (hkp : k ≤ p)
    (hsum : ∑ i ∈ Finset.range k, (P i).natDegree < p) : k ≤ K p := by
  unfold K
  rw [dif_pos hp]
  exact Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hkp), hsum⟩)

private def badRoots (p : ℕ) [Fact p.Prime] : Finset (ZMod p) :=
  (Finset.range (K p)).biUnion fun i => ((P i).map (Int.castRingHom (ZMod p))).roots.toFinset

private theorem card_badRoots_lt {p : ℕ} (hp : p.Prime) :
    let _ : Fact p.Prime := ⟨hp⟩
    (badRoots p).card < p := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h1 : (badRoots p).card ≤ ∑ i ∈ Finset.range (K p),
      ((P i).map (Int.castRingHom (ZMod p))).roots.toFinset.card :=
    Finset.card_biUnion_le
  have h2 : ∀ i ∈ Finset.range (K p),
      ((P i).map (Int.castRingHom (ZMod p))).roots.toFinset.card ≤ (P i).natDegree := by
    intro i _
    refine (Multiset.toFinset_card_le _).trans ?_
    by_cases h0 : (P i).map (Int.castRingHom (ZMod p)) = 0
    · simp [h0]
    · exact (Polynomial.card_roots' _).trans (Polynomial.natDegree_map_le)
  exact (h1.trans (Finset.sum_le_sum h2)).trans_lt (K_spec hp.pos)

private def initA (p : ℕ) : ℤ :=
  if hp : p.Prime then
    let _ : NeZero p := ⟨hp.ne_zero⟩
    let _ : Fact p.Prime := ⟨hp⟩
    have hlt : (badRoots p).card < (Finset.univ : Finset (ZMod p)).card := by
      rw [Finset.card_univ, ZMod.card]
      exact card_badRoots_lt hp
    (Classical.choose (Finset.exists_mem_notMem_of_card_lt_card hlt)).val
  else 0

private theorem initA_not_dvd {p i : ℕ} (hp : p.Prime) (hi : i < K p)
    (hmap : (P i).map (Int.castRingHom (ZMod p)) ≠ 0) :
    ¬ ((p : ℤ) ∣ (P i).eval (initA p)) := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let _ : Fact p.Prime := ⟨hp⟩
  have hlt : (badRoots p).card < (Finset.univ : Finset (ZMod p)).card := by
    rw [Finset.card_univ, ZMod.card]
    exact card_badRoots_lt hp
  let r := Classical.choose (Finset.exists_mem_notMem_of_card_lt_card hlt)
  have hr : r ∉ badRoots p := (Classical.choose_spec (Finset.exists_mem_notMem_of_card_lt_card hlt)).2
  have hinit : initA p = (r.val : ℤ) := by simp [initA, hp, r]
  intro hdvd
  have heval0 : (((P i).eval (initA p) : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
  have hzero : ((P i).map (Int.castRingHom (ZMod p))).eval r = 0 := by
    rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
    have hsum : (((P i).eval (initA p) : ℤ) : ZMod p) =
        ∑ k ∈ Finset.range ((P i).natDegree + 1), ((P i).coeff k : ZMod p) * r ^ k := by
      rw [Polynomial.eval_eq_sum_range, hinit]
      push_cast
      simp
    simpa [heval0] using hsum.symm
  apply hr
  refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi, ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hmap, Polynomial.IsRoot.def]
  exact hzero

private theorem exists_eval_shift_ne_zero {p : ℕ} (hp : p ≠ 0) (am : ℤ) (Mm : ℕ) (m : ℕ) :
    ∃ t ∈ Finset.range ((P m).natDegree + 1),
      (P m).eval (am + (p : ℤ) ^ Mm * (t : ℤ)) ≠ 0 := by
  by_contra hall
  push Not at hall
  let f : ℕ → ℤ := fun t => am + (p : ℤ) ^ Mm * (t : ℤ)
  have hfinj : Function.Injective f := by
    intro x y hxy
    have hne : ((p : ℤ) ^ Mm) ≠ 0 := pow_ne_zero _ (Int.natCast_ne_zero.mpr hp)
    have hmul : (p : ℤ) ^ Mm * (x : ℤ) = (p : ℤ) ^ Mm * (y : ℤ) := by
      linarith [show am + (p : ℤ) ^ Mm * (x : ℤ) = am + (p : ℤ) ^ Mm * (y : ℤ) from hxy]
    exact Nat.cast_injective (mul_left_cancel₀ hne hmul)
  have hroots : ((Finset.range ((P m).natDegree + 1)).image f).card ≤ (P m).roots.toFinset.card := by
    apply Finset.card_le_card
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (P_ne_zero m), Polynomial.IsRoot.def]
    exact hall t ht
  have hcard1 : ((Finset.range ((P m).natDegree + 1)).image f).card = (P m).natDegree + 1 := by
    rw [Finset.card_image_of_injective _ hfinj, Finset.card_range]
  have hcard2 : (P m).roots.toFinset.card ≤ (P m).natDegree :=
    (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' (P m))
  omega

private def stepPair (p : ℕ) : ℕ → ℤ × ℕ
  | 0 => (initA p, 1)
  | m + 1 =>
    let am := (stepPair p m).1
    let Mm := (stepPair p m).2
    if hp : p = 0 then (am, Mm + 1)
    else
      let t := Classical.choose (exists_eval_shift_ne_zero hp am Mm m)
      let z := (P m).eval (am + (p : ℤ) ^ Mm * (t : ℤ))
      (am + (p : ℤ) ^ Mm * (t : ℤ), max (Mm + 1) (z.natAbs + 1))

private def aSeq (p m : ℕ) : ℤ := (stepPair p m).1
private def MSeq (p m : ℕ) : ℕ := (stepPair p m).2

private theorem MSeq_ge_one (p m : ℕ) : 1 ≤ MSeq p m := by
  induction m with
  | zero => simp [MSeq, stepPair]
  | succ m ih =>
    simp only [MSeq, stepPair]
    split_ifs <;> omega

private theorem MSeq_lt_succ (p m : ℕ) : MSeq p m < MSeq p (m + 1) := by
  simp only [MSeq, stepPair]
  split_ifs <;> omega

private theorem MSeq_mono {p m r : ℕ} (hmr : m ≤ r) : MSeq p m ≤ MSeq p r := by
  induction hmr with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (le_of_lt (MSeq_lt_succ p _))

private theorem le_MSeq (p m : ℕ) : m + 1 ≤ MSeq p m := by
  induction m with
  | zero => simp [MSeq, stepPair]
  | succ m ih =>
    have := MSeq_lt_succ p m
    omega

private theorem aSeq_mod_step (p m : ℕ) :
    ((p : ℤ) ^ MSeq p m) ∣ (aSeq p (m + 1) - aSeq p m) := by
  simp only [aSeq, MSeq, stepPair]
  split_ifs with hp
  · simp
  · refine ⟨((Classical.choose (exists_eval_shift_ne_zero hp (stepPair p m).1 (stepPair p m).2 m) : ℕ) : ℤ), ?_⟩
    ring

private theorem aSeq_mod {p m r : ℕ} (hmr : m ≤ r) :
    ((p : ℤ) ^ MSeq p m) ∣ (aSeq p r - aSeq p m) := by
  induction hmr with
  | refl => simp
  | @step r hmr ih =>
    have hd1 : ((p : ℤ) ^ MSeq p m) ∣ ((p : ℤ) ^ MSeq p r) :=
      pow_dvd_pow (p : ℤ) (MSeq_mono hmr)
    have hd2 : ((p : ℤ) ^ MSeq p m) ∣ (aSeq p (r + 1) - aSeq p r) :=
      hd1.trans (aSeq_mod_step p r)
    have heq : aSeq p (r + 1) - aSeq p m = (aSeq p (r + 1) - aSeq p r) + (aSeq p r - aSeq p m) := by ring
    rw [heq]
    exact dvd_add hd2 ih

private theorem aSeq_mod_p (p r : ℕ) : ((p : ℤ) ∣ aSeq p r - initA p) := by
  have h := aSeq_mod (p := p) (m := 0) (r := r) (Nat.zero_le r)
  simpa [MSeq, aSeq, stepPair] using h

private theorem P_eval_not_dvd {p m r : ℕ} (hp : p.Prime) (hmr : m + 1 ≤ r) :
    ¬ ((p : ℤ) ^ MSeq p (m + 1) ∣ (P m).eval (aSeq p r)) := by
  have hstep : ¬ ((p : ℤ) ^ MSeq p (m + 1) ∣ (P m).eval (aSeq p (m + 1))) := by
    simp only [aSeq, MSeq, stepPair, dif_neg hp.ne_zero]
    set am := (stepPair p m).1
    set Mm := (stepPair p m).2
    set t := Classical.choose (exists_eval_shift_ne_zero hp.ne_zero am Mm m)
    have ht : (P m).eval (am + (p : ℤ) ^ Mm * (t : ℤ)) ≠ 0 :=
      (Classical.choose_spec (exists_eval_shift_ne_zero hp.ne_zero am Mm m)).2
    set z := (P m).eval (am + (p : ℤ) ^ Mm * (t : ℤ))
    intro hdvd
    have hle_abs : ((p : ℤ) ^ max (Mm + 1) (z.natAbs + 1)).natAbs ≤ z.natAbs :=
      Int.natAbs_le_of_dvd_ne_zero hdvd ht
    have hpow1 : z.natAbs < 2 ^ z.natAbs := Nat.lt_two_pow_self
    have hpow0 : 2 ^ z.natAbs < 2 ^ (z.natAbs + 1) :=
      Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)
    have hpow2 : 2 ^ (z.natAbs + 1) ≤ p ^ (z.natAbs + 1) :=
      Nat.pow_le_pow_left hp.two_le _
    have hpow3 : p ^ (z.natAbs + 1) ≤ p ^ max (Mm + 1) (z.natAbs + 1) :=
      Nat.pow_le_pow_right hp.pos (le_max_right _ _)
    have hnat : ((p : ℤ) ^ max (Mm + 1) (z.natAbs + 1)).natAbs = p ^ max (Mm + 1) (z.natAbs + 1) := by
      norm_cast
    rw [hnat] at hle_abs
    omega
  intro hdvd
  apply hstep
  have hdiff : ((p : ℤ) ^ MSeq p (m + 1)) ∣ (aSeq p r - aSeq p (m + 1)) := aSeq_mod hmr
  have heval_diff : (aSeq p r - aSeq p (m + 1)) ∣ ((P m).eval (aSeq p r) - (P m).eval (aSeq p (m + 1))) :=
    Polynomial.sub_dvd_eval_sub (aSeq p r) (aSeq p (m + 1)) (P m)
  have hdvd_diff := hdiff.trans heval_diff
  have heq : (P m).eval (aSeq p (m + 1)) = (P m).eval (aSeq p r) - ((P m).eval (aSeq p r) - (P m).eval (aSeq p (m + 1))) := by ring
  rw [heq]
  exact dvd_sub hdvd hdvd_diff

/-! ### Part 3: Subring `R ⊆ PolyInf` and its basic properties -/

private def inR (f : PolyInf) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ K₀ : ℕ, ∀ k ≥ K₀, ¬ (p ∣ (f.val.eval ((aSeq p k : ℤ) : ℚ)).den)

private theorem not_dvd_add_den {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : ¬ p ∣ x.den) (hy : ¬ p ∣ y.den) : ¬ p ∣ (x + y).den := by
  intro hd
  exact (hp.dvd_mul.mp (hd.trans (Rat.add_den_dvd x y))).elim hx hy

private theorem not_dvd_mul_den {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : ¬ p ∣ x.den) (hy : ¬ p ∣ y.den) : ¬ p ∣ (x * y).den := by
  intro hd
  exact (hp.dvd_mul.mp (hd.trans (Rat.mul_den_dvd x y))).elim hx hy

private def RSubring : Subring PolyInf where
  carrier := { f | inR f }
  zero_mem' := fun p hp => ⟨0, fun _ _ => by simpa using hp.not_dvd_one⟩
  one_mem' := fun p hp => ⟨0, fun _ _ => by simpa using hp.not_dvd_one⟩
  add_mem' {f g} hf hg := fun p hp => by
    obtain ⟨Kf, hKf⟩ := hf p hp
    obtain ⟨Kg, hKg⟩ := hg p hp
    refine ⟨max Kf Kg, fun k hk => ?_⟩
    simp only [PolyInf.val_add, Polynomial.eval_add]
    exact not_dvd_add_den hp (hKf k (le_of_max_le_left hk)) (hKg k (le_of_max_le_right hk))
  neg_mem' {f} hf := fun p hp => by
    obtain ⟨Kf, hKf⟩ := hf p hp
    refine ⟨Kf, fun k hk => ?_⟩
    simpa [Rat.neg_den] using hKf k hk
  mul_mem' {f g} hf hg := fun p hp => by
    obtain ⟨Kf, hKf⟩ := hf p hp
    obtain ⟨Kg, hKg⟩ := hg p hp
    refine ⟨max Kf Kg, fun k hk => ?_⟩
    simp only [PolyInf.val_mul, Polynomial.eval_mul]
    exact not_dvd_mul_den hp (hKf k (le_of_max_le_left hk)) (hKg k (le_of_max_le_right hk))

private abbrev R : Type := RSubring

instance : LinearOrder R := Subtype.instLinearOrder _

private theorem R_le_iff (f g : R) : f ≤ g ↔ 0 ≤ (g.val.val - f.val.val).leadingCoeff := Iff.rfl
private theorem R_lt_iff (f g : R) : f < g ↔ 0 < (g.val.val - f.val.val).leadingCoeff := Iff.rfl

instance : IsOrderedAddMonoid R where
  add_le_add_left a b hab c := by
    rw [R_le_iff] at hab ⊢
    have hsub : ((b + c).val.val - (a + c).val.val) = b.val.val - a.val.val := by
      show (b.val.val + c.val.val) - (a.val.val + c.val.val) = b.val.val - a.val.val
      ring
    rw [hsub]
    exact hab

instance : ZeroLEOneClass R where
  zero_le_one := by
    rw [R_le_iff]
    have hsub : ((1 : R).val.val - (0 : R).val.val) = 1 := by
      show (1 : Polynomial ℚ) - 0 = 1
      ring
    rw [hsub]
    simp

instance : IsStrictOrderedRing R :=
  IsStrictOrderedRing.of_mul_pos fun a b ha hb => by
    rw [R_lt_iff] at ha hb ⊢
    have ha' : 0 < a.val.val.leadingCoeff := by
      have hsub : a.val.val - (0 : R).val.val = a.val.val := by show a.val.val - 0 = a.val.val; ring
      rwa [← hsub]
    have hb' : 0 < b.val.val.leadingCoeff := by
      have hsub : b.val.val - (0 : R).val.val = b.val.val := by show b.val.val - 0 = b.val.val; ring
      rwa [← hsub]
    have hsub : (a * b).val.val - (0 : R).val.val = a.val.val * b.val.val := by
      show a.val.val * b.val.val - 0 = a.val.val * b.val.val; ring
    rw [hsub, Polynomial.leadingCoeff_mul]
    exact mul_pos ha' hb'

private theorem X_inR : inR ⟨Polynomial.X⟩ := fun p hp =>
  ⟨0, fun k _ => by simpa using hp.not_dvd_one⟩

private theorem rat_inR_iff_exists_int (q : ℚ) : inR ⟨Polynomial.C q⟩ ↔ ∃ n : ℤ, q = n := by
  constructor
  · intro hq
    have hden1 : q.den = 1 := by
      by_contra hne
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
      obtain ⟨k, hk⟩ := hq p hp
      exact hk k le_rfl (by simpa using hpd)
    exact ⟨q.num, by rw [← Rat.num_div_den q, hden1]; simp⟩
  · rintro ⟨n, rfl⟩ p hp
    exact ⟨0, fun _ _ => by simpa using hp.not_dvd_one⟩

private theorem R_discrete : IsDiscreteOrderedRing R := by
  refine ⟨zero_lt_one, fun f hf => ?_⟩
  by_contra hlt
  push Not at hlt
  have hf_pos : 0 < f.val.val.leadingCoeff := by
    rw [R_lt_iff] at hf
    have hsub : f.val.val - (0 : R).val.val = f.val.val := by show f.val.val - 0 = f.val.val; ring
    rwa [← hsub]
  have h1f_pos : 0 < (1 - f.val.val).leadingCoeff := by
    rw [R_lt_iff] at hlt
    have hsub : (1 : R).val.val - f.val.val = 1 - f.val.val := rfl
    rwa [← hsub]
  have hdeg0 : f.val.val.natDegree = 0 := by
    by_contra hdeg
    have hpos_deg : 0 < f.val.val.natDegree := Nat.pos_of_ne_zero hdeg
    have h1_lt : (1 : Polynomial ℚ).natDegree < f.val.val.natDegree := by simpa using hpos_deg
    have h1f_lc : (1 - f.val.val).leadingCoeff = -f.val.val.leadingCoeff := by
      rw [sub_eq_add_neg, PolyInf.leadingCoeff_add_of_natDegree_lt' (by simpa using h1_lt)]
      simp
    linarith
  obtain ⟨q, hq⟩ := Polynomial.natDegree_eq_zero.mp hdeg0
  have hq_in : inR ⟨Polynomial.C q⟩ := by
    have heq : (⟨Polynomial.C q⟩ : PolyInf) = f.val := PolyInf.ext hq
    rw [heq]
    exact f.property
  obtain ⟨n, rfl⟩ := (rat_inR_iff_exists_int q).mp hq_in
  have hn0 : (0 : ℚ) < (n : ℚ) := by
    have hlc : 0 < (Polynomial.C (n : ℚ)).leadingCoeff := by simpa [← hq] using hf_pos
    rwa [Polynomial.leadingCoeff_C] at hlc
  have hn1 : (n : ℚ) < 1 := by
    have : 0 < (1 - Polynomial.C (n : ℚ)).leadingCoeff := by simpa [← hq] using h1f_pos
    rw [← map_one Polynomial.C, ← map_sub, Polynomial.leadingCoeff_C] at this
    linarith
  have hn0' : (0 : ℤ) < n := by exact_mod_cast hn0
  have hn1' : n < 1 := by exact_mod_cast hn1
  omega

private theorem R_not_iso_int : IsEmpty (R ≃+* ℤ) := by
  refine ⟨fun e => ?_⟩
  let xR : R := ⟨⟨Polynomial.X⟩, X_inR⟩
  let k : ℤ := e xR
  have heq : e (xR - (k : R)) = 0 := by simp [k]
  have hsub : xR - (k : R) = 0 := e.injective (by simpa using heq)
  have hval : Polynomial.X - (k : Polynomial ℚ) = 0 := by
    have := congrArg (fun z : R => z.val.val) hsub
    simpa [xR] using this
  have hX : Polynomial.X = Polynomial.C (k : ℚ) := by
    have := sub_eq_zero.mp hval
    simpa using this
  have hdeg := congrArg Polynomial.natDegree hX
  simp at hdeg

/-! ### Part 4: Clearing denominators & Euclidean division in `R` -/

private theorem clear_denom (f : Polynomial ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∃ Q : Polynomial ℤ, Q.map (Int.castRingHom ℚ) = Polynomial.C (D : ℚ) * f := by
  let D : ℕ := ∏ i ∈ f.support, (f.coeff i).den
  have hD : 0 < D := Finset.prod_pos fun i _ => (f.coeff i).pos
  refine ⟨D, hD, ∑ i ∈ f.support, Polynomial.monomial i ((D : ℚ) * f.coeff i).num, ?_⟩
  ext n
  simp only [Polynomial.coeff_map, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
    Polynomial.coeff_C_mul]
  by_cases hn : n ∈ f.support
  · rw [Finset.sum_eq_single n (fun i _ hin => by rw [if_neg hin]) (fun h => absurd hn h)]
    simp only [↓reduceIte, eq_intCast]
    have hdvd : (f.coeff n).den ∣ D := Finset.dvd_prod_of_mem _ hn
    rcases hdvd with ⟨m, hm⟩
    have hnz : ((f.coeff n).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (f.coeff n).den_nz
    have hmul_int : (D : ℚ) * f.coeff n = (((m : ℤ) * (f.coeff n).num : ℤ) : ℚ) := by
      let q := f.coeff n
      have hq_eq : (q.den : ℚ) * q = (q.num : ℚ) := by
        have h1 : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
        calc (q.den : ℚ) * q = (q.den : ℚ) * ((q.num : ℚ) / (q.den : ℚ)) := by conv_lhs => rhs; rw [h1]
          _ = (q.num : ℚ) := mul_div_cancel₀ _ hnz
      calc (D : ℚ) * f.coeff n = ((q.den * m : ℕ) : ℚ) * q := by rw [hm]
        _ = (m : ℚ) * ((q.den : ℚ) * q) := by push_cast; ring
        _ = (m : ℚ) * (q.num : ℚ) := by rw [hq_eq]
        _ = (((m : ℤ) * q.num : ℤ) : ℚ) := by push_cast; ring
    rw [hmul_int, Rat.num_intCast]
  · have h0 : f.coeff n = 0 := Polynomial.notMem_support_iff.mp hn
    rw [h0, mul_zero]
    rw [Finset.sum_eq_zero]
    · simp
    · intro i hi
      have hin : i ≠ n := fun h => hn (h ▸ hi)
      rw [if_neg hin]

private theorem div_int_nat_den_dvd (w : ℤ) {D' : ℕ} (hD' : D' ≠ 0) :
    ((w : ℚ) / (D' : ℚ)).den ∣ D' := by
  set q : ℚ := (w : ℚ) / (D' : ℚ)
  have hq_eq : (q.num : ℤ) * (D' : ℤ) = w * (q.den : ℤ) := by
    have h1 : q * (D' : ℚ) = (w : ℚ) := by simp [q, Nat.cast_ne_zero.mpr hD']
    have h2 : ((q.num : ℚ) / (q.den : ℚ)) * (D' : ℚ) = (w : ℚ) := by
      simpa [Rat.num_div_den q] using h1
    have hqden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have h3 : (q.num : ℚ) * (D' : ℚ) = (w : ℚ) * (q.den : ℚ) := by
      field_simp [hqden] at h2 ⊢
      linarith
    exact_mod_cast h3
  have hcop : Nat.Coprime q.den q.num.natAbs := q.reduced.symm
  have hdvd_nat : q.den ∣ q.num.natAbs * D' := by
    have h_abs : (q.num.natAbs * D' : ℕ) = w.natAbs * q.den := by
      have := congrArg Int.natAbs hq_eq
      simpa [Int.natAbs_mul] using this
    rw [h_abs]
    exact dvd_mul_left _ _
  exact hcop.dvd_of_dvd_mul_left hdvd_nat

private theorem not_dvd_den_iff_pow_dvd {z : ℤ} {D : ℕ} (hD : D ≠ 0) {p : ℕ} (hp : p.Prime) :
    ¬ p ∣ ((z : ℚ) / (D : ℚ)).den ↔ ((p : ℤ) ^ (D.factorization p) ∣ z) := by
  let v := D.factorization p
  have hv_dvd : p ^ v ∣ D := Nat.ordProj_dvd D p
  rcases hv_dvd with ⟨D', hD'⟩
  have hpD' : ¬ p ∣ D' := by
    have hcop : (D / p ^ v).Coprime p := (Nat.coprime_ordCompl hp hD).symm
    have hdiv : D / p ^ v = D' := by
      rw [hD', Nat.mul_div_cancel_left _ (pow_pos hp.pos v)]
    rw [hdiv] at hcop
    exact fun hd => hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hd dvd_rfl)
  have hD'_ne : D' ≠ 0 := fun h => hD (by simp [hD', h])
  constructor
  · intro hnd
    set q : ℚ := (z : ℚ) / (D : ℚ)
    have hq_eq : (q.num : ℤ) * (D : ℤ) = z * (q.den : ℤ) := by
      have h1 : q * (D : ℚ) = (z : ℚ) := by simp [q, Nat.cast_ne_zero.mpr hD]
      have h2 : ((q.num : ℚ) / (q.den : ℚ)) * (D : ℚ) = (z : ℚ) := by
        simpa [Rat.num_div_den q] using h1
      have hqden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      have h3 : (q.num : ℚ) * (D : ℚ) = (z : ℚ) * (q.den : ℚ) := by
        field_simp [hqden] at h2 ⊢
        linarith
      exact_mod_cast h3
    have hpow_dvd : ((p : ℤ) ^ v) ∣ z * (q.den : ℤ) := by
      rw [← hq_eq]
      have : ((p : ℤ) ^ v) ∣ (D : ℤ) := by exact_mod_cast (⟨D', hD'⟩ : p ^ v ∣ D)
      exact dvd_mul_of_dvd_right this _
    have hcop : IsCoprime ((p : ℤ) ^ v) (q.den : ℤ) := by
      exact_mod_cast (hp.coprime_iff_not_dvd.mpr hnd).pow_left v
    exact hcop.dvd_of_dvd_mul_right hpow_dvd
  · rintro ⟨w, rfl⟩
    have heq : (((p : ℤ) ^ v * w : ℤ) : ℚ) / (D : ℚ) = (w : ℚ) / (D' : ℚ) := by
      rw [hD']
      push_cast
      have hpz : ((p : ℚ) ^ v) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)
      have hD'q : (D' : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD'_ne
      field_simp [hpz, hD'q]
    rw [heq]
    exact fun hd => hpD' (hd.trans (div_int_nat_den_dvd w hD'_ne))

private theorem eval_clear_denom {f : Polynomial ℚ} {D : ℕ} (hD : D ≠ 0) {Q : Polynomial ℤ}
    (hQ : Q.map (Int.castRingHom ℚ) = Polynomial.C (D : ℚ) * f) (x : ℤ) :
    f.eval (x : ℚ) = ((Q.eval x : ℤ) : ℚ) / (D : ℚ) := by
  have h1 := congrArg (Polynomial.eval (x : ℚ)) hQ
  simp only [Polynomial.eval_map, Polynomial.eval_mul, Polynomial.eval_C] at h1
  have h2 : Polynomial.eval₂ (Int.castRingHom ℚ) (x : ℚ) Q = ((Q.eval x : ℤ) : ℚ) := by
    rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range]
    push_cast
    rfl
  rw [h2] at h1
  have hDq : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD
  field_simp [hDq]
  linarith

private theorem inR_of_clear_denom {f : Polynomial ℚ} {D : ℕ} (hD : D ≠ 0) {Q : Polynomial ℤ}
    (hQ : Q.map (Int.castRingHom ℚ) = Polynomial.C (D : ℚ) * f) :
    inR ⟨f⟩ ↔ ∀ p : ℕ, p.Prime → ∃ K₀ : ℕ, ∀ k ≥ K₀, ((p : ℤ) ^ (D.factorization p) ∣ Q.eval (aSeq p k)) := by
  constructor
  · intro hf p hp
    obtain ⟨K₀, hK₀⟩ := hf p hp
    refine ⟨K₀, fun k hk => ?_⟩
    rw [← not_dvd_den_iff_pow_dvd hD hp, ← eval_clear_denom hD hQ]
    exact hK₀ k hk
  · intro h p hp
    obtain ⟨K₀, hK₀⟩ := h p hp
    refine ⟨K₀, fun k hk => ?_⟩
    rw [eval_clear_denom hD hQ, not_dvd_den_iff_pow_dvd hD hp]
    exact hK₀ k hk

private theorem crt_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (val : ℕ → ℤ) (exp : ℕ → ℕ) :
    ∃ r : ℤ, ∀ p ∈ S, ((p : ℤ) ^ exp p) ∣ (val p - r) := by
  classical
  induction S using Finset.induction with
  | empty => exact ⟨0, fun _ h => absurd h (Finset.notMem_empty _)⟩
  | @insert p S hpS ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    obtain ⟨r₀, hr₀⟩ := ih hS'
    let M : ℕ := ∏ q ∈ S, q ^ exp q
    have hcop : Nat.Coprime (p ^ exp p) M := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hqp : p ≠ q := fun h => hpS (h ▸ hq)
      exact ((hp.coprime_iff_not_dvd.mpr fun hd =>
        hqp ((Nat.prime_dvd_prime_iff_eq hp (hS' q hq)).mp hd)).pow_left _).pow_right _
    have hcopZ : IsCoprime ((p : ℤ) ^ exp p) (M : ℤ) := by exact_mod_cast hcop
    obtain ⟨u, v, huv⟩ := hcopZ
    refine ⟨r₀ + v * (M : ℤ) * (val p - r₀), fun q hq => ?_⟩
    rcases Finset.mem_insert.mp hq with rfl | hqS
    · have heq : val q - (r₀ + v * (M : ℤ) * (val q - r₀)) = (val q - r₀) * (u * (q : ℤ) ^ exp q) := by
        have huv' : v * (M : ℤ) = 1 - u * (q : ℤ) ^ exp q := by linarith
        calc val q - (r₀ + v * (M : ℤ) * (val q - r₀))
            = (1 - v * (M : ℤ)) * (val q - r₀) := by ring
          _ = (u * (q : ℤ) ^ exp q) * (val q - r₀) := by rw [huv']; ring
          _ = (val q - r₀) * (u * (q : ℤ) ^ exp q) := by ring
      rw [heq]
      exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
    · have hqM : ((q : ℤ) ^ exp q) ∣ (M : ℤ) := by
        exact_mod_cast Finset.dvd_prod_of_mem (fun x => x ^ exp x) hqS
      have h1 : ((q : ℤ) ^ exp q) ∣ (val q - r₀) := hr₀ q hqS
      have h2 : ((q : ℤ) ^ exp q) ∣ (v * (M : ℤ) * (val p - r₀)) :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hqM _) _
      have heq : val q - (r₀ + v * (M : ℤ) * (val p - r₀)) = (val q - r₀) - (v * (M : ℤ) * (val p - r₀)) := by ring
      rw [heq]
      exact dvd_sub h1 h2

private theorem R_euclidean : HasEuclideanDivision R := by
  intro A B hB
  wlog hBpos : 0 < B generalizing B
  · have hBneg : 0 < -B := neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hBpos) hB)
    obtain ⟨q, r, hEq, hr0, hrmax⟩ := this (-B) (neg_ne_zero.mpr hB) hBneg
    refine ⟨-q, r, ?_, hr0, ?_⟩
    · calc A = (-B) * q + r := hEq
        _ = B * (-q) + r := by ring
    · simpa [max_comm] using hrmax
  have hmax : max B (-B) = B := max_eq_left (le_trans (neg_nonpos.mpr (le_of_lt hBpos)) (le_of_lt hBpos))
  rw [hmax]
  let A₀ : Polynomial ℚ := A.val.val
  let B₀ : Polynomial ℚ := B.val.val
  have hB₀_ne : B₀ ≠ 0 := fun h => hB (Subtype.ext (PolyInf.ext h))
  have hB₀_lc : 0 < B₀.leadingCoeff := by
    rw [R_lt_iff] at hBpos
    have hsub : B₀ - (0 : R).val.val = B₀ := by show B₀ - 0 = B₀; ring
    rwa [← hsub]
  let Q₀ : Polynomial ℚ := A₀ / B₀
  let R₀ : Polynomial ℚ := A₀ % B₀
  have hdiv : B₀ * Q₀ + R₀ = A₀ := EuclideanDomain.div_add_mod A₀ B₀
  have hdegR₀ : R₀.degree < B₀.degree := Polynomial.degree_mod_lt A₀ hB₀_ne
  obtain ⟨D, hDpos, H, hH⟩ := clear_denom Q₀
  have hD : D ≠ 0 := hDpos.ne'
  obtain ⟨r₀, hr₀⟩ := crt_primes D.primeFactors
    (fun p hp => Nat.prime_of_mem_primeFactors hp)
    (fun p => H.eval (aSeq p (D.factorization p)))
    (fun p => D.factorization p)
  let rInt : ℤ := r₀ % (D : ℤ)
  have hrInt_nonneg : 0 ≤ rInt := Int.emod_nonneg r₀ (Int.natCast_ne_zero.mpr hD)
  have hrInt_lt : rInt < (D : ℤ) := Int.emod_lt_of_pos r₀ (Int.natCast_pos.mpr hDpos)
  let c : ℚ := -(rInt : ℚ) / (D : ℚ)
  have hc_le : c ≤ 0 := by
    dsimp [c]
    rw [neg_div, neg_nonpos]
    exact div_nonneg (by exact_mod_cast hrInt_nonneg) (by exact_mod_cast hDpos.le)
  let Q₁ : Polynomial ℚ := Q₀ + Polynomial.C c
  have hQ₁_in : inR ⟨Q₁⟩ := by
    let H₁ : Polynomial ℤ := H - Polynomial.C rInt
    have hH₁ : H₁.map (Int.castRingHom ℚ) = Polynomial.C (D : ℚ) * Q₁ := by
      have hDq : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD
      have hcd : (D : ℚ) * c = -(rInt : ℚ) := by dsimp [c]; field_simp [hDq]
      dsimp [H₁, Q₁]
      rw [Polynomial.map_sub, hH, Polynomial.map_C, eq_intCast, mul_add, ← map_mul Polynomial.C, hcd, map_neg]
      ring
    rw [inR_of_clear_denom hD hH₁]
    intro p hp
    by_cases hpD : p ∈ D.primeFactors
    · refine ⟨D.factorization p, fun k hk => ?_⟩
      have h1 : ((p : ℤ) ^ (D.factorization p)) ∣ (H.eval (aSeq p (D.factorization p)) - r₀) :=
        hr₀ p hpD
      have h2 : ((p : ℤ) ^ (D.factorization p)) ∣ (r₀ - rInt) := by
        have hD_div : ((p : ℤ) ^ (D.factorization p)) ∣ (D : ℤ) := by
          exact_mod_cast Nat.ordProj_dvd D p
        have hmod : (D : ℤ) ∣ (r₀ - rInt) := by
          refine ⟨r₀ / (D : ℤ), ?_⟩
          have := Int.mul_ediv_add_emod r₀ (D : ℤ)
          dsimp [rInt]
          linarith
        exact hD_div.trans hmod
      have h3 : ((p : ℤ) ^ (D.factorization p)) ∣ (H.eval (aSeq p k) - H.eval (aSeq p (D.factorization p))) := by
        have hle : D.factorization p ≤ MSeq p (D.factorization p) := by
          have := le_MSeq p (D.factorization p)
          omega
        exact (pow_dvd_pow (p : ℤ) hle).trans ((aSeq_mod hk).trans (Polynomial.sub_dvd_eval_sub _ _ H))
      have heq : H₁.eval (aSeq p k) =
          (H.eval (aSeq p k) - H.eval (aSeq p (D.factorization p))) +
          (H.eval (aSeq p (D.factorization p)) - r₀) + (r₀ - rInt) := by
        dsimp [H₁]; simp only [Polynomial.eval_sub, Polynomial.eval_C]; ring
      rw [heq]
      exact dvd_add (dvd_add h3 h1) h2
    · have hv0 : D.factorization p = 0 := by
        by_contra hne
        exact hpD (Nat.mem_primeFactors.mpr ⟨hp, (hp.dvd_iff_one_le_factorization hD).mpr (Nat.pos_of_ne_zero hne), hD⟩)
      refine ⟨0, fun k _ => ?_⟩
      simp [hv0]
  let Q₁R : R := ⟨⟨Q₁⟩, hQ₁_in⟩
  let R₁ : Polynomial ℚ := A₀ - B₀ * Q₁
  have hR₁_eq : R₁ = R₀ - Polynomial.C c * B₀ := by
    dsimp [R₁, Q₁]
    rw [← hdiv]
    ring
  have hR₁_in : inR ⟨R₁⟩ := by
    have : (⟨R₁⟩ : PolyInf) = (A - B * Q₁R).val := PolyInf.ext rfl
    rw [this]
    exact (A - B * Q₁R).property
  let R₁R : R := ⟨⟨R₁⟩, hR₁_in⟩
  have hAdd₁ : A = B * Q₁R + R₁R := Subtype.ext (PolyInf.ext (by show A₀ = B₀ * Q₁ + R₁; dsimp [R₁]; ring))
  by_cases hBdeg0 : B₀.natDegree = 0
  · have hR₀0 : R₀ = 0 := by
      by_contra hnz
      have := Polynomial.natDegree_lt_natDegree hnz hdegR₀
      omega
    refine ⟨Q₁R, R₁R, hAdd₁, ?_, ?_⟩
    · rw [R_le_iff]
      have hsub : R₁R.val.val - (0 : R).val.val = R₁ := by show R₁ - 0 = R₁; ring
      rw [hsub]
      have : R₁ = Polynomial.C (-c) * B₀ := by rw [hR₁_eq, hR₀0, map_neg]; ring
      rw [this, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
      exact mul_nonneg (neg_nonneg.mpr hc_le) hB₀_lc.le
    · rw [R_lt_iff]
      have hsub : B.val.val - R₁R.val.val = B₀ - R₁ := rfl
      rw [hsub]
      have : B₀ - R₁ = Polynomial.C (1 + c) * B₀ := by
        rw [hR₁_eq, hR₀0, map_add, map_one]; ring
      rw [this, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
      have h1c : 0 < 1 + c := by
        have h1 : (rInt : ℚ) < (D : ℚ) := by exact_mod_cast hrInt_lt
        have hD_q : (0 : ℚ) < (D : ℚ) := by exact_mod_cast hDpos
        dsimp [c]
        rw [neg_div, ← sub_eq_add_neg, sub_pos, div_lt_one hD_q]
        exact h1
      exact mul_pos h1c hB₀_lc
  · have hBdeg_pos : 0 < B₀.natDegree := Nat.pos_of_ne_zero hBdeg0
    have hR₀_lt : R₀.natDegree < B₀.natDegree := by
      by_cases hR0 : R₀ = 0
      · simp [hR0, hBdeg_pos]
      · exact Polynomial.natDegree_lt_natDegree hR0 hdegR₀
    by_cases hc0 : c = 0
    · by_cases hR₀_nonneg : 0 ≤ R₀.leadingCoeff
      · refine ⟨Q₁R, R₁R, hAdd₁, ?_, ?_⟩
        · rw [R_le_iff]
          have hsub : R₁R.val.val - (0 : R).val.val = R₁ := by show R₁ - 0 = R₁; ring
          rw [hsub]
          have hR₁' : R₁ = R₀ := by simp [hR₁_eq, hc0]
          rwa [hR₁']
        · rw [R_lt_iff]
          have hsub : B.val.val - R₁R.val.val = B₀ - R₁ := rfl
          rw [hsub]
          have hR₁' : R₁ = R₀ := by simp [hR₁_eq, hc0]
          have hsub_lc : (B₀ - R₀).leadingCoeff = B₀.leadingCoeff := by
            rw [sub_eq_add_neg, add_comm, PolyInf.leadingCoeff_add_of_natDegree_lt' (by simpa using hR₀_lt)]
          rw [hR₁', hsub_lc]
          exact hB₀_lc
      · have hR₀_neg : R₀.leadingCoeff < 0 := lt_of_not_ge hR₀_nonneg
        refine ⟨Q₁R - 1, R₁R + B, ?_, ?_, ?_⟩
        · calc A = B * Q₁R + R₁R := hAdd₁
            _ = B * (Q₁R - 1) + (R₁R + B) := by ring
        · rw [R_le_iff]
          have hsub : (R₁R + B).val.val - (0 : R).val.val = R₁ + B₀ := by show R₁ + B₀ - 0 = R₁ + B₀; ring
          rw [hsub]
          have hsum : R₁ + B₀ = R₀ + B₀ := by simp [hR₁_eq, hc0]
          have hsum_lc : (R₀ + B₀).leadingCoeff = B₀.leadingCoeff :=
            PolyInf.leadingCoeff_add_of_natDegree_lt' hR₀_lt
          rw [hsum, hsum_lc]
          exact hB₀_lc.le
        · rw [R_lt_iff]
          have hsub : B.val.val - (R₁R + B).val.val = -R₀ := by
            show B₀ - (R₁ + B₀) = -R₀
            simp [hR₁_eq, hc0]
          rw [hsub, Polynomial.leadingCoeff_neg]
          linarith
    · refine ⟨Q₁R, R₁R, hAdd₁, ?_, ?_⟩
      · rw [R_le_iff]
        have hsub : R₁R.val.val - (0 : R).val.val = R₁ := by show R₁ - 0 = R₁; ring
        rw [hsub]
        have hlc_prod : (Polynomial.C (-c) * B₀).leadingCoeff = (-c) * B₀.leadingCoeff := by
          rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
        have hdeg_prod : (Polynomial.C (-c) * B₀).natDegree = B₀.natDegree := by
          rw [Polynomial.natDegree_C_mul (neg_ne_zero.mpr hc0)]
        have hR₁' : R₁ = R₀ + Polynomial.C (-c) * B₀ := by
          rw [hR₁_eq, map_neg]; ring
        have hR₁_lc : R₁.leadingCoeff = (-c) * B₀.leadingCoeff := by
          rw [hR₁', PolyInf.leadingCoeff_add_of_natDegree_lt' (hdeg_prod ▸ hR₀_lt), hlc_prod]
        rw [hR₁_lc]
        exact mul_nonneg (neg_nonneg.mpr hc_le) hB₀_lc.le
      · rw [R_lt_iff]
        have hsub : B.val.val - R₁R.val.val = B₀ - R₁ := rfl
        rw [hsub]
        have h1c : 0 < 1 + c := by
          have h1 : (rInt : ℚ) < (D : ℚ) := by exact_mod_cast hrInt_lt
          have hD_q : (0 : ℚ) < (D : ℚ) := by exact_mod_cast hDpos
          dsimp [c]
          rw [neg_div, ← sub_eq_add_neg, sub_pos, div_lt_one hD_q]
          exact h1
        have hdeg_prod : (Polynomial.C (1 + c) * B₀).natDegree = B₀.natDegree := by
          rw [Polynomial.natDegree_C_mul h1c.ne']
        have hdiff : B₀ - R₁ = (-R₀) + Polynomial.C (1 + c) * B₀ := by
          rw [hR₁_eq, map_add, map_one]; ring
        have hdiff_deg : (-R₀).natDegree < (Polynomial.C (1 + c) * B₀).natDegree := by
          rw [Polynomial.natDegree_neg, hdeg_prod]
          exact hR₀_lt
        have hdiff_lc : (B₀ - R₁).leadingCoeff = (1 + c) * B₀.leadingCoeff := by
          rw [hdiff, PolyInf.leadingCoeff_add_of_natDegree_lt' hdiff_deg,
            Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
        rw [hdiff_lc]
        exact mul_pos h1c hB₀_lc

/-! ### Part 5: Atomicity of `R` -/

private theorem R_isUnit_iff (u : R) : IsUnit u ↔ u = 1 ∨ u = -1 := by
  constructor
  · rintro ⟨⟨u', v', huv, hvu⟩, rfl⟩
    change u' * v' = 1 at huv
    have huv0 : u'.val.val * v'.val.val = 1 := by
      have := congrArg (fun z : R => z.val.val) huv
      simpa using this
    have hu_ne : u'.val.val ≠ 0 := left_ne_zero_of_mul_eq_one huv0
    have hv_ne : v'.val.val ≠ 0 := right_ne_zero_of_mul_eq_one huv0
    have hdeg : u'.val.val.natDegree + v'.val.val.natDegree = 0 := by
      rw [← Polynomial.natDegree_mul hu_ne hv_ne, huv0, Polynomial.natDegree_one]
    have hu_deg : u'.val.val.natDegree = 0 := by omega
    have hv_deg : v'.val.val.natDegree = 0 := by omega
    obtain ⟨qu, hqu⟩ := Polynomial.natDegree_eq_zero.mp hu_deg
    obtain ⟨qv, hqv⟩ := Polynomial.natDegree_eq_zero.mp hv_deg
    have hqu_in : inR ⟨Polynomial.C qu⟩ := by
      have : (⟨Polynomial.C qu⟩ : PolyInf) = u'.val := PolyInf.ext hqu
      rw [this]; exact u'.property
    have hqv_in : inR ⟨Polynomial.C qv⟩ := by
      have : (⟨Polynomial.C qv⟩ : PolyInf) = v'.val := PolyInf.ext hqv
      rw [this]; exact v'.property
    obtain ⟨m, rfl⟩ := (rat_inR_iff_exists_int qu).mp hqu_in
    obtain ⟨n, rfl⟩ := (rat_inR_iff_exists_int qv).mp hqv_in
    have hmn : m * n = 1 := by
      have hC : Polynomial.C ((m * n : ℤ) : ℚ) = Polynomial.C (1 : ℚ) := by
        push_cast; rw [map_mul, hqu, hqv, huv0, map_one]
      have := congrArg (fun p : Polynomial ℚ => p.coeff 0) hC
      simp only [Polynomial.coeff_C_zero] at this
      exact_mod_cast this
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hmn with rfl | rfl
    · left; exact Subtype.ext (PolyInf.ext (by simpa using hqu.symm))
    · right; exact Subtype.ext (PolyInf.ext (by simpa using hqu.symm))
  · rintro (rfl | rfl)
    · exact isUnit_one
    · exact isUnit_one.neg

private theorem nat_divisors_bounded (f : R) (hf : f ≠ 0) :
    ∃ M : ℕ, 0 < M ∧ ∀ m : ℕ, 0 < m → ((m : R) ∣ f) → m ∣ M := by
  have hf₀ : f.val.val ≠ 0 := fun h => hf (Subtype.ext (PolyInf.ext h))
  obtain ⟨D, hDpos, Q, hQ⟩ := clear_denom f.val.val
  have hD : D ≠ 0 := hDpos.ne'
  have hQ_ne : Q ≠ 0 := by
    intro h0
    have : Polynomial.C (D : ℚ) * f.val.val = 0 := by simpa [h0] using hQ.symm
    rcases mul_eq_zero.mp this with hC | hff
    · have : (D : ℚ) = 0 := Polynomial.C_eq_zero.mp hC
      exact hD (by exact_mod_cast this)
    · exact hf₀ hff
  obtain ⟨m₀, hm₀⟩ := exists_P_eq Q hQ_ne
  let c_abs : ℕ := Q.leadingCoeff.natAbs
  have hc_pos : 0 < c_abs := Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hQ_ne)
  let B : ℕ := max (m₀ + 1 + ∑ i ∈ Finset.range (m₀ + 1), (P i).natDegree) (c_abs + 1)
  have hp_bound : ∀ p : ℕ, p.Prime → ((p : R) ∣ f) → p ≤ B := by
    intro p hp ⟨g, hg⟩
    by_contra hgt
    push Not at hgt
    have hp_m₀ : m₀ + 1 ≤ p := by omega
    have hp_sum : ∑ i ∈ Finset.range (m₀ + 1), (P i).natDegree < p := by omega
    have hm₀_lt_K : m₀ < K p := lt_of_lt_of_le (Nat.lt_succ_self m₀) (le_K hp.pos hp_m₀ hp_sum)
    have hmap_ne : (P m₀).map (Int.castRingHom (ZMod p)) ≠ 0 := by
      intro h0
      have hcoeff : ((P m₀).map (Int.castRingHom (ZMod p))).coeff Q.natDegree = 0 := by simp [h0]
      rw [Polynomial.coeff_map, hm₀] at hcoeff
      have hdvd : (p : ℤ) ∣ Q.leadingCoeff := by
        let _ : NeZero p := ⟨hp.ne_zero⟩
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcoeff
      have hdvd_nat : p ∣ c_abs := Int.natCast_dvd.mp hdvd
      have hle := Nat.le_of_dvd hc_pos hdvd_nat
      omega
    have hnot_dvd := initA_not_dvd hp hm₀_lt_K hmap_ne
    obtain ⟨Kg, hKg⟩ := g.property p hp
    have hdvd_k : (p : ℤ) ∣ Q.eval (aSeq p Kg) := by
      have hfg : f.val.val = Polynomial.C (p : ℚ) * g.val.val := by
        have := congrArg (fun z : R => z.val.val) hg
        simpa [PolyInf.val_mul, PolyInf.val_natCast, Polynomial.C_eq_natCast] using this
      have heval_f : f.val.val.eval ((aSeq p Kg : ℤ) : ℚ) =
          (p : ℚ) * g.val.val.eval ((aSeq p Kg : ℤ) : ℚ) := by
        rw [hfg, Polynomial.eval_mul, Polynomial.eval_C]
      have heval_Q : ((Q.eval (aSeq p Kg) : ℤ) : ℚ) / (D : ℚ) =
          (p : ℚ) * g.val.val.eval ((aSeq p Kg : ℤ) : ℚ) := by
        rw [← eval_clear_denom hD hQ, heval_f]
      have hden_g : ¬ p ∣ (g.val.val.eval ((aSeq p Kg : ℤ) : ℚ)).den := hKg Kg le_rfl
      set gv : ℚ := g.val.val.eval ((aSeq p Kg : ℤ) : ℚ)
      have hmul_int : (Q.eval (aSeq p Kg) : ℤ) * (gv.den : ℤ) = (D : ℤ) * (p : ℤ) * gv.num := by
        have hgvden : (gv.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr gv.den_nz
        have hDq : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD
        have h1 : ((Q.eval (aSeq p Kg) : ℤ) : ℚ) / (D : ℚ) = (p : ℚ) * ((gv.num : ℚ) / (gv.den : ℚ)) := by
          simpa [Rat.num_div_den gv] using heval_Q
        have h2 : ((Q.eval (aSeq p Kg) : ℤ) : ℚ) * (gv.den : ℚ) = (D : ℚ) * (p : ℚ) * (gv.num : ℚ) := by
          field_simp [hDq, hgvden] at h1 ⊢
          linarith
        exact_mod_cast h2
      have hcop : IsCoprime (p : ℤ) (gv.den : ℤ) := by
        exact_mod_cast hp.coprime_iff_not_dvd.mpr hden_g
      exact hcop.dvd_of_dvd_mul_right ⟨(D : ℤ) * gv.num, by linarith⟩
    have hdiff : (p : ℤ) ∣ (Q.eval (aSeq p Kg) - Q.eval (initA p)) :=
      (aSeq_mod_p p Kg).trans (Polynomial.sub_dvd_eval_sub _ _ Q)
    have hdvd_init : (p : ℤ) ∣ (P m₀).eval (initA p) := by
      rw [hm₀]
      have heq : Q.eval (initA p) = Q.eval (aSeq p Kg) - (Q.eval (aSeq p Kg) - Q.eval (initA p)) := by ring
      rw [heq]
      exact dvd_sub hdvd_k hdiff
    exact hnot_dvd hdvd_init
  have he_bound : ∀ p : ℕ, p.Prime → ∀ e : ℕ, (((p ^ e : ℕ) : R) ∣ f) → e < MSeq p (m₀ + 1) := by
    intro p hp e ⟨g, hg⟩
    by_contra hle
    push Not at hle
    obtain ⟨Kg, hKg⟩ := g.property p hp
    let k := max Kg (m₀ + 1)
    have hk_g : ¬ p ∣ (g.val.val.eval ((aSeq p k : ℤ) : ℚ)).den := hKg k (le_max_left _ _)
    have hfg : f.val.val = Polynomial.C ((p ^ e : ℕ) : ℚ) * g.val.val := by
      have := congrArg (fun z : R => z.val.val) hg
      calc f.val.val = ((p ^ e : ℕ) : R).val.val * g.val.val := this
        _ = ((p ^ e : ℕ) : Polynomial ℚ) * g.val.val := rfl
        _ = Polynomial.C ((p ^ e : ℕ) : ℚ) * g.val.val := by rw [Polynomial.C_eq_natCast]
    have heval_Q : ((Q.eval (aSeq p k) : ℤ) : ℚ) / (D : ℚ) =
        ((p ^ e : ℕ) : ℚ) * g.val.val.eval ((aSeq p k : ℤ) : ℚ) := by
      rw [← eval_clear_denom hD hQ, hfg, Polynomial.eval_mul, Polynomial.eval_C]
    set gv : ℚ := g.val.val.eval ((aSeq p k : ℤ) : ℚ)
    have hmul_int : (Q.eval (aSeq p k) : ℤ) * (gv.den : ℤ) = (D : ℤ) * ((p : ℤ) ^ e) * gv.num := by
      have hgvden : (gv.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr gv.den_nz
      have hDq : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD
      have h1 : ((Q.eval (aSeq p k) : ℤ) : ℚ) / (D : ℚ) = ((p : ℚ) ^ e) * ((gv.num : ℚ) / (gv.den : ℚ)) := by
        simpa [Rat.num_div_den gv] using heval_Q
      have h2 : ((Q.eval (aSeq p k) : ℤ) : ℚ) * (gv.den : ℚ) = (D : ℚ) * ((p : ℚ) ^ e) * (gv.num : ℚ) := by
        field_simp [hDq, hgvden] at h1 ⊢
        linarith
      exact_mod_cast h2
    have hcop : IsCoprime ((p : ℤ) ^ e) (gv.den : ℤ) := by
      exact_mod_cast (hp.coprime_iff_not_dvd.mpr hk_g).pow_left e
    have hdvd_pe : ((p : ℤ) ^ e) ∣ Q.eval (aSeq p k) :=
      hcop.dvd_of_dvd_mul_right ⟨(D : ℤ) * gv.num, by linarith⟩
    have hdvd_M : ((p : ℤ) ^ MSeq p (m₀ + 1)) ∣ (P m₀).eval (aSeq p k) := by
      rw [hm₀]
      exact (pow_dvd_pow (p : ℤ) hle).trans hdvd_pe
    exact P_eval_not_dvd hp (le_max_right _ _) hdvd_M
  let S : Finset ℕ := (Finset.range (B + 1)).filter Nat.Prime
  let M : ℕ := ∏ p ∈ S, p ^ MSeq p (m₀ + 1)
  have hM_pos : 0 < M := Finset.prod_pos fun p hp => pow_pos (Finset.mem_filter.mp hp).2.pos _
  refine ⟨M, hM_pos, fun m hm_pos hm_dvd => ?_⟩
  rw [← Nat.factorization_le_iff_dvd hm_pos.ne' hM_pos.ne']
  intro p
  by_cases hp : p.Prime
  · by_cases hpm : p ∣ m
    · have hpR : (p : R) ∣ f := dvd_trans (Nat.cast_dvd_cast hpm) hm_dvd
      have hpB : p ≤ B := hp_bound p hp hpR
      have hpS : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hpB), hp⟩
      have hpe : (((p ^ m.factorization p : ℕ) : R) ∣ f) :=
        dvd_trans (Nat.cast_dvd_cast (Nat.ordProj_dvd m p)) hm_dvd
      have he_lt : m.factorization p < MSeq p (m₀ + 1) := he_bound p hp _ hpe
      have hpow_dvd : p ^ MSeq p (m₀ + 1) ∣ M := Finset.dvd_prod_of_mem (fun q => q ^ MSeq q (m₀ + 1)) hpS
      have hle_M : MSeq p (m₀ + 1) ≤ M.factorization p := by
        have := (Nat.factorization_le_iff_dvd (pow_pos hp.pos _).ne' hM_pos.ne').mpr hpow_dvd p
        simpa [hp.factorization_pow] using this
      omega
    · rw [Nat.factorization_eq_zero_of_not_dvd hpm]
      exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime m hp]
    exact Nat.zero_le _

private def divs (f : R) (hf : f ≠ 0) : Finset ℕ := by
  classical
  let M := Classical.choose (nat_divisors_bounded f hf)
  exact (Finset.range (M + 1)).filter (fun m => 0 < m ∧ ((m : R) ∣ f))

private theorem mem_divs {f : R} (hf : f ≠ 0) {m : ℕ} :
    m ∈ divs f hf ↔ 0 < m ∧ ((m : R) ∣ f) := by
  classical
  dsimp [divs]
  set M := Classical.choose (nat_divisors_bounded f hf)
  have hM := Classical.choose_spec (nat_divisors_bounded f hf)
  rw [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨_, h⟩; exact h
  · rintro ⟨hm0, hmdvd⟩
    exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hM.1 (hM.2 m hm0 hmdvd)), hm0, hmdvd⟩

private theorem divs_subset_of_dvd {a f : R} (ha : a ≠ 0) (hf : f ≠ 0) (haf : a ∣ f) :
    divs a ha ⊆ divs f hf := by
  intro m hm
  rw [mem_divs] at hm ⊢
  exact ⟨hm.1, hm.2.trans haf⟩

private def complexity (f : R) (hf : f ≠ 0) : ℕ :=
  f.val.val.natDegree + (divs f hf).card

private theorem complexity_lt_of_factor {f a b : R} (hf : f ≠ 0) (hfab : f = a * b)
    (ha_nu : ¬ IsUnit a) (hb_nu : ¬ IsUnit b) :
    have ha : a ≠ 0 := fun h => hf (by simp [hfab, h])
    have hb : b ≠ 0 := fun h => hf (by simp [hfab, h])
    complexity a ha < complexity f hf ∧ complexity b hb < complexity f hf := by
  intro ha hb
  have haf : a ∣ f := ⟨b, hfab⟩
  have hbf : b ∣ f := ⟨a, by rw [hfab, mul_comm]⟩
  have ha₀ : a.val.val ≠ 0 := fun h => ha (Subtype.ext (PolyInf.ext h))
  have hb₀ : b.val.val ≠ 0 := fun h => hb (Subtype.ext (PolyInf.ext h))
  have hf₀ : f.val.val = a.val.val * b.val.val := by
    have := congrArg (fun z : R => z.val.val) hfab
    simpa using this
  have hdeg_sum : f.val.val.natDegree = a.val.val.natDegree + b.val.val.natDegree := by
    rw [hf₀, Polynomial.natDegree_mul ha₀ hb₀]
  have hcard_a : (divs a ha).card ≤ (divs f hf).card :=
    Finset.card_le_card (divs_subset_of_dvd ha hf haf)
  have hcard_b : (divs b hb).card ≤ (divs f hf).card :=
    Finset.card_le_card (divs_subset_of_dvd hb hf hbf)
  have hstrict_of_deg0 : ∀ (x y : R) (hx : x ≠ 0) (hy : y ≠ 0), f = x * y → ¬ IsUnit x →
      x.val.val.natDegree = 0 → (divs y hy).card < (divs f hf).card := by
    intro x y hx hy hxy hx_nu hx_deg
    obtain ⟨q, hq⟩ := Polynomial.natDegree_eq_zero.mp hx_deg
    have hq_in : inR ⟨Polynomial.C q⟩ := by
      have : (⟨Polynomial.C q⟩ : PolyInf) = x.val := PolyInf.ext hq
      rw [this]; exact x.property
    obtain ⟨n, rfl⟩ := (rat_inR_iff_exists_int q).mp hq_in
    have hn_ne0 : n ≠ 0 := fun h => hx (Subtype.ext (PolyInf.ext (by simpa [h] using hq.symm)))
    have hn_ne1 : n ≠ 1 := fun h => hx_nu (by
      have : x = 1 := Subtype.ext (PolyInf.ext (by simpa [h] using hq.symm))
      rw [this]; exact isUnit_one)
    have hn_nem1 : n ≠ -1 := fun h => hx_nu (by
      have : x = -1 := Subtype.ext (PolyInf.ext (by simpa [h] using hq.symm))
      rw [this]; exact isUnit_one.neg)
    have hm_ge2 : 2 ≤ n.natAbs := by omega
    have h1_mem : 1 ∈ divs y hy := (mem_divs hy).mpr ⟨Nat.one_pos, one_dvd y⟩
    let dmax := (divs y hy).max' ⟨1, h1_mem⟩
    have hdmax_mem : dmax ∈ divs y hy := Finset.max'_mem _ _
    have hdmax_spec := (mem_divs hy).mp hdmax_mem
    have hx_dvd : ((n.natAbs : R) ∣ x) := by
      rcases Int.natAbs_eq n with hpos | hneg
      · refine ⟨1, ?_⟩
        apply Subtype.ext; apply PolyInf.ext
        show x.val.val = (n.natAbs : Polynomial ℚ) * 1
        rw [mul_one, ← hq, ← Polynomial.C_eq_natCast]
        congr 1; simpa [Int.cast_natCast] using congrArg (Int.cast : ℤ → ℚ) hpos
      · refine ⟨-1, ?_⟩
        apply Subtype.ext; apply PolyInf.ext
        show x.val.val = (n.natAbs : Polynomial ℚ) * (-1 : Polynomial ℚ)
        rw [← hq, ← Polynomial.C_eq_natCast, hneg]
        simp
    have hnew_mem : n.natAbs * dmax ∈ divs f hf := by
      rw [mem_divs]
      refine ⟨Nat.mul_pos (by omega) hdmax_spec.1, ?_⟩
      rw [hxy, Nat.cast_mul]
      exact mul_dvd_mul hx_dvd hdmax_spec.2
    have hnew_not : n.natAbs * dmax ∉ divs y hy := by
      intro hmem
      have hle : n.natAbs * dmax ≤ dmax := Finset.le_max' _ _ hmem
      nlinarith [hdmax_spec.1]
    exact Finset.card_lt_card (Finset.ssubset_iff_of_subset (divs_subset_of_dvd hy hf ⟨x, by rw [hxy, mul_comm]⟩) |>.mpr
      ⟨n.natAbs * dmax, hnew_mem, hnew_not⟩)
  by_cases ha_deg : a.val.val.natDegree = 0
  · have hcb : (divs b hb).card < (divs f hf).card := hstrict_of_deg0 a b ha hb hfab ha_nu ha_deg
    have hcb_comp : complexity b hb < complexity f hf := by
      unfold complexity; omega
    by_cases hb_deg : b.val.val.natDegree = 0
    · have hca : (divs a ha).card < (divs f hf).card :=
        hstrict_of_deg0 b a hb ha (by rw [hfab, mul_comm]) hb_nu hb_deg
      exact ⟨by unfold complexity; omega, hcb_comp⟩
    · exact ⟨by unfold complexity; omega, hcb_comp⟩
  · by_cases hb_deg : b.val.val.natDegree = 0
    · have hca : (divs a ha).card < (divs f hf).card :=
        hstrict_of_deg0 b a hb ha (by rw [hfab, mul_comm]) hb_nu hb_deg
      exact ⟨by unfold complexity; omega, by unfold complexity; omega⟩
    · exact ⟨by unfold complexity; omega, by unfold complexity; omega⟩

private theorem R_atomic_aux : ∀ N : ℕ, ∀ f : R, (hf : f ≠ 0) → ¬ IsUnit f →
    complexity f hf ≤ N → ∃ l : List R, (∀ p ∈ l, Irreducible p) ∧ l.prod = f := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro f hf hf_nu hle
    by_cases hirr : Irreducible f
    · exact ⟨[f], fun p hp => by simp only [List.mem_singleton] at hp; rwa [hp], by simp⟩
    · have hnot : ∃ a b : R, f = a * b ∧ ¬ IsUnit a ∧ ¬ IsUnit b := by
        by_contra hnone
        push Not at hnone
        apply hirr
        refine ⟨hf_nu, fun a b hab => ?_⟩
        by_contra hboth
        rw [not_or] at hboth
        exact hboth.2 (hnone a b hab hboth.1)
      obtain ⟨a, b, hfab, ha_nu, hb_nu⟩ := hnot
      have ha : a ≠ 0 := fun h => hf (by simp [hfab, h])
      have hb : b ≠ 0 := fun h => hf (by simp [hfab, h])
      obtain ⟨hca, hcb⟩ := complexity_lt_of_factor hf hfab ha_nu hb_nu
      obtain ⟨la, hla_irr, hla_prod⟩ := ih (complexity a ha) (lt_of_lt_of_le hca hle) a ha ha_nu le_rfl
      obtain ⟨lb, hlb_irr, hlb_prod⟩ := ih (complexity b hb) (lt_of_lt_of_le hcb hle) b hb hb_nu le_rfl
      refine ⟨la ++ lb, fun p hp => ?_, by simp [hla_prod, hlb_prod, hfab]⟩
      rcases List.mem_append.mp hp with hp | hp
      · exact hla_irr p hp
      · exact hlb_irr p hp

private theorem R_atomic : IsAtomicRing R := fun f hf hf_nu =>
  R_atomic_aux (complexity f hf) f hf hf_nu le_rfl

end

end OMA.P_mo_288270

theorem OMA.solution : type_of% @OMA.S_mo_288270.main :=
  ⟨OMA.P_mo_288270.R, inferInstance, inferInstance, inferInstance,
    OMA.P_mo_288270.R_discrete, OMA.P_mo_288270.R_euclidean,
    OMA.P_mo_288270.R_atomic, OMA.P_mo_288270.R_not_iso_int⟩
