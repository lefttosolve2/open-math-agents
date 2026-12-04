import OMAStatements.S_mo_471767

namespace OMA.A329369
open OMA.S_mo_471767

-- Removing a row and its image preserves the order on each of the two complements.
def insertP {m : ℕ} (p q : Fin (m+1)) (σ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m+1)) :=
  (finSuccEquiv' p).trans ((Equiv.optionCongr σ).trans (finSuccEquiv' q).symm)

@[simp] lemma insertP_at {m : ℕ} (p q : Fin (m+1)) (σ : Equiv.Perm (Fin m)) :
    insertP p q σ p = q := by simp [insertP]

@[simp] lemma insertP_away {m : ℕ} (p q : Fin (m+1)) (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    insertP p q σ (p.succAbove i) = q.succAbove (σ i) := by
  have h : finSuccEquiv' p (p.succAbove i) = some i := by
    rw [← finSuccEquiv'_symm_some, Equiv.apply_symm_apply]
  simp [insertP, h, finSuccEquiv'_symm_some]

lemma insertP_bij {m : ℕ} (p : Fin (m+1)) : Function.Bijective
    (fun x : Fin (m+1) × Equiv.Perm (Fin m) => insertP p x.1 x.2) := by
  constructor
  · rintro ⟨q, σ⟩ ⟨r, τ⟩ h
    have hq : q = r := by simpa using DFunLike.congr_fun h p
    subst r
    congr 1
    apply Equiv.ext
    intro i
    simpa using DFunLike.congr_fun h (p.succAbove i)
  · intro σ
    let q := σ p
    let er : {a : Fin (m+1) // a ≠ p} ≃ {a : Fin (m+1) // a ≠ q} :=
      σ.subtypeEquiv (fun a => not_congr (σ.injective.eq_iff.symm))
    let τ := (finSuccAboveEquiv p).trans (er.trans (finSuccAboveEquiv q).symm)
    use (q, τ)
    apply Equiv.ext
    intro j
    by_cases hj : j = p
    · subst j
      simp [q]
    · let i := (finSuccAboveEquiv p).symm ⟨j, hj⟩
      have hi : p.succAbove i = j := congrArg Subtype.val ((finSuccAboveEquiv p).apply_symm_apply ⟨j, hj⟩)
      rw [← hi, insertP_away]
      exact congrArg Subtype.val ((finSuccAboveEquiv q).apply_symm_apply (er (finSuccAboveEquiv p i)))

-- The word constrains the rows starting at k, leaving the preceding rows free.
def Good {m : ℕ} (w : List Bool) (k : ℕ) (σ : Equiv.Perm (Fin m)) : Prop :=
  ∀ (i : ℕ) (h : k+i < m) (v : Bool), w[i]? = some v →
    (k+i < (σ ⟨k+i,h⟩).val ↔ v = true)

noncomputable def ct (w : List Bool) (k m : ℕ) : ℕ := Nat.card {σ : Equiv.Perm (Fin m) // Good w k σ}

lemma good_cons {m k : ℕ} (hk : k < m) (v : Bool) (w : List Bool) (σ : Equiv.Perm (Fin m)) :
    Good (v::w) k σ ↔ ((k < (σ ⟨k,hk⟩).val ↔ v = true) ∧ Good w (k+1) σ) := by
  constructor
  · intro H
    refine ⟨H 0 hk v rfl, ?_⟩
    intro i h u hu
    simpa [Nat.add_assoc, Nat.add_comm i 1] using H (i+1) (by omega) u hu
  · rintro ⟨H, H'⟩ i h u hu
    cases i with
    | zero => simpa [Option.some.inj (show some v = some u from hu)] using H
    | succ i => simpa [Nat.add_assoc, Nat.add_comm i 1] using H' i (by omega) u hu

lemma away_le {m k : ℕ} (q : Fin (m+1)) (hq : q.val ≤ k) (i : Fin m) (hi : k ≤ i.val) (z : Fin m) :
    i.val + 1 < (q.succAbove z).val ↔ i.val < z.val := by
  by_cases hz : z.castSucc < q
  · rw [Fin.succAbove_of_castSucc_lt _ _ hz]
    change z.val < q.val at hz
    change i.val + 1 < z.val ↔ i.val < z.val
    omega
  · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt hz)]
    simp

lemma good_insert {m k : ℕ} (hk : k < m+1) (q : Fin (m+1)) (hq : q.val ≤ k)
    (w : List Bool) (σ : Equiv.Perm (Fin m)) :
    Good w (k+1) (insertP ⟨k,hk⟩ q σ) ↔ Good w k σ := by
  have hlocal (j : ℕ) (hj : k + j < m) :
      k+1+j < (insertP ⟨k,hk⟩ q σ ⟨k+1+j, by omega⟩).val ↔ k+j < (σ ⟨k+j,hj⟩).val := by
    let i : Fin m := ⟨k+j,hj⟩
    have e : (⟨k,hk⟩ : Fin (m+1)).succAbove i = ⟨k+1+j, by omega⟩ := by
      rw [Fin.succAbove_of_le_castSucc _ _ (by change k ≤ k+j; omega)]
      apply Fin.ext
      change k+j+1 = k+1+j
      omega
    rw [← e, insertP_away]
    simpa [i, Nat.add_assoc, Nat.add_comm j 1] using away_le q hq i (by change k ≤ k+j; omega) (σ i)
  constructor
  · intro H i hi v hv
    exact (hlocal i hi).symm.trans (H i (by omega) v hv)
  · intro H i hi v hv
    exact (hlocal i (by omega)).trans (H i (by omega) v hv)

lemma ct_false {m k : ℕ} (hk : k < m+1) (w : List Bool) :
    ct (false::w) k (m+1) = (k+1) * ct w k m := by
  let e := Equiv.ofBijective _ (insertP_bij (⟨k,hk⟩ : Fin (m+1)))
  have h (x : Fin (m+1) × Equiv.Perm (Fin m)) :
      (x.1.val ≤ k ∧ Good w k x.2) ↔ Good (false::w) k (e x) := by
    change _ ↔ Good (false::w) k (insertP ⟨k,hk⟩ x.1 x.2)
    rw [good_cons hk]
    simp only [insertP_at, Bool.false_eq_true, iff_false, not_lt]
    exact and_congr_right fun hq => (good_insert hk x.1 hq w x.2).symm
  let f : Fin (k+1) ≃ {q : Fin (m+1) // q.val ≤ k} :=
    { toFun := fun q => ⟨⟨q.val, by omega⟩, by change q.val ≤ k; omega⟩
      invFun := fun q => ⟨q.val.val, by have := q.property; omega⟩
      left_inv := fun q => rfl
      right_inv := fun q => by ext; rfl }
  unfold ct
  rw [← Nat.card_congr (e.subtypeEquiv h),
    Nat.card_congr (@Equiv.subtypeProdEquivProd _ _ (fun q : Fin (m+1) => q.val ≤ k) (Good w k)),
    Nat.card_prod, ← Nat.card_congr f, Nat.card_fin]

lemma ct_split {m k : ℕ} (hk : k < m) (w : List Bool) :
    ct (true::w) k m + ct (false::w) k m = ct w (k+1) m := by
  classical
  let V := {σ : Equiv.Perm (Fin m) // Good w (k+1) σ}
  let p (σ : V) := k < (σ.val ⟨k,hk⟩).val
  have he (v : Bool) :
      Nat.card {σ : V // (p σ ↔ v = true)} = ct (v::w) k m := by
    apply Nat.card_congr
    exact { toFun := fun x => ⟨x.val.val, (good_cons hk _ _ _).2 ⟨x.property, x.val.property⟩⟩
            invFun := fun x => ⟨⟨x.val, ((good_cons hk _ _ _).1 x.property).2⟩,
              ((good_cons hk _ _ _).1 x.property).1⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
  have h := Nat.card_congr (Equiv.sumCompl p)
  rw [Nat.card_sum] at h
  rw [← he true, ← he false]
  change _ = Nat.card V
  simpa only [Bool.false_eq_true, iff_true, iff_false] using h

lemma ct_nil (m k : ℕ) : ct [] k m = m.factorial := by
  have e : {σ : Equiv.Perm (Fin m) // Good [] k σ} ≃ Equiv.Perm (Fin m) :=
    { toFun := Subtype.val
      invFun := fun σ => ⟨σ, by simp [Good]⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simp [ct, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_perm]

def norm : List Bool → ℕ → ℤ
  | [], _ => 1
  | false::w, k => (↑k+1) * norm w k
  | true::w, k => (↑k+2) * norm w (k+1) - (↑k+1) * norm w k

lemma ct_norm (w : List Bool) (k : ℕ) :
    (ct w k (w.length+k+1) : ℤ) = (Nat.factorial (k+1) : ℤ) * norm w k := by
  induction w generalizing k with
  | nil => simp [ct_nil, norm]
  | cons v w ih =>
    have hm : (v::w).length+k+1 = (w.length+k+1)+1 := by simp; omega
    have hf := ct_false (m := w.length+k+1) (k := k) (by omega) w
    have hs := ct_split (m := (w.length+k+1)+1) (k := k) (by omega) w
    have hi := ih (k+1)
    have hM : (w.length+k+1)+1 = w.length+(k+1)+1 := by omega
    have hfi := congrArg (fun x : ℕ => (x : ℤ)) hf
    push_cast at hfi
    rw [ih] at hfi
    cases v
    · rw [hm, hfi, norm]
      ring
    · rw [hm, norm]
      have hsi := congrArg (fun x : ℕ => (x : ℤ)) hs
      push_cast at hsi
      rw [hfi, hM, hi, Nat.factorial_succ (k+1)] at hsi
      push_cast at hsi
      linear_combination hsi

-- A list of gaps specifies successive blocks, starting with the lowest bit.
def enc : List ℕ → ℕ
  | [] => 0
  | r::rs => 2^r * (2 * enc rs+1)

def raw : List ℕ → List Bool
  | [] => []
  | r::rs => List.replicate r false ++ true :: raw rs

lemma odd_val (n : ℕ) : padicValNat 2 (2*n+1) = 0 := by
  have h : ¬ 2 ∣ 2*n+1 := by omega
  have hv := (Nat.pow_dvd_iff_le_padicValNat (p := 2) (k := 1) (n := 2*n+1) (by decide) (by omega))
  simp only [pow_one] at hv
  omega

lemma enc_val (r : ℕ) (rs : List ℕ) : padicValNat 2 (enc (r::rs)) = r := by
  rw [enc, padicValNat_base_pow_mul (by decide) (by omega), odd_val, zero_add]

lemma enc_div (r : ℕ) (n : ℕ) : (2^r * (2*n+1)) / 2^(r+1) = n := by
  rw [pow_succ, Nat.mul_comm (2^r) (2*n+1), Nat.mul_comm (2^r) 2,
    Nat.mul_div_mul_right _ _ (by positivity : 0 < 2^r)]
  omega

lemma enc_surj : Function.Surjective enc := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · exact ⟨[], hn.symm⟩
    · let r := padicValNat 2 n
      have hd : 2 ^ padicValNat 2 n ∣ n := pow_padicValNat_dvd
      obtain ⟨q, hq⟩ := hd
      change n = 2^r * q at hq
      have hodd : ¬ 2 ∣ q := by
        rintro ⟨v, hv⟩
        have he : 2^(r+1) ∣ n := ⟨v, by rw [hq, hv, pow_succ, Nat.mul_assoc]⟩
        have hh := (Nat.pow_dvd_iff_le_padicValNat (p := 2) (by decide) hn).1 he
        change r+1 ≤ r at hh
        omega
      have hle : q ≤ n := by
        rw [hq]
        exact Nat.le_mul_of_pos_left _ (by positivity)
      obtain ⟨rs, hrs⟩ := ih (q/2) (by omega)
      exact ⟨r::rs, by rw [enc, hrs, hq]; congr 1; omega⟩

lemma enc_weight (ds : List ℕ) : (enc ds).bitIndices.length = ds.length := by
  induction ds with
  | nil => simp [enc]
  | cons r rs ih => simp [enc, ih]

lemma enc_size (ds : List ℕ) : (enc ds).size = (raw ds).length := by
  induction ds with
  | nil => simp [enc, raw]
  | cons r rs ih =>
    rw [enc, Nat.mul_comm, ← Nat.shiftLeft_eq_mul_pow,
      Nat.size_shiftLeft (by omega : 2*enc rs+1 ≠ 0)]
    have hb : 2*enc rs+1 = Nat.bit true (enc rs) := by simp [Nat.bit]
    rw [hb, Nat.size_bit (by rw [← hb]; omega), ih]
    simp [raw]
    omega

lemma enc_bit (ds : List ℕ) (j : ℕ) (hj : j < (raw ds).length) :
    (raw ds)[j]? = some ((enc ds).testBit j) := by
  induction ds generalizing j with
  | nil => simp [raw] at hj
  | cons r rs ih =>
    rw [enc, Nat.testBit_two_pow_mul, raw]
    by_cases h : j < r
    · rw [List.getElem?_append_left (by simpa using h)]
      simp [h, show ¬r ≤ j by omega]
    · rw [List.getElem?_append_right (by simpa using Nat.le_of_not_gt h)]
      simp only [List.length_replicate, decide_eq_true (Nat.le_of_not_gt h), Bool.true_and]
      have ht (q : ℕ) : (2*enc rs+1).testBit (q+1) = (enc rs).testBit q := by
        have he := Nat.testBit_two_pow_mul_add (enc rs) (i := 1) (b := 1) (by decide) (q+1)
        simpa using he
      generalize hd : j-r = q
      cases q with
      | zero => simp
      | succ q =>
        simp only [List.getElem?_cons_succ, ht]
        apply ih
        simp [raw] at hj
        omega

lemma forInId {α β : Type} (l : List α) (a : β) (f : β → α → β) :
    forIn (m := Id) l a (fun x s => pure (.yield (f s x))) = l.foldl f a := by
  have h (l : List α) (a : β) : List.foldlM (m := Id)
      (fun s x => match s with
        | ForInStep.yield s => pure (ForInStep.yield (f s x))
        | ForInStep.done s => pure (ForInStep.done s)) (ForInStep.yield a) l = ForInStep.yield (l.foldl f a) := by
    induction l generalizing a with
    | nil => rfl
    | cons x xs ih => rw [List.foldlM_cons, List.foldl_cons]; exact ih (f a x)
  rw [List.forIn_eq_foldlM]
  exact congrArg (fun s : ForInStep β => s.value) (h l a)

lemma idBind {α β : Type} (a : Id α) (f : α → Id β) : a >>= f = f a := rfl

def scanStep (st : ℕ × Array ℕ) (_ : ℕ) : ℕ × Array ℕ :=
  (st.1 / 2 ^ (padicValNat 2 st.1+1), st.2.push (padicValNat 2 st.1+1))

lemma scan_aux (ds : List ℕ) (i : ℕ) (xs : Array ℕ) :
    (List.range' i ds.length).foldl scanStep (enc ds, xs) =
      (0, xs ++ (ds.map (·+1)).toArray) := by
  induction ds generalizing i xs with
  | nil => simp [enc]
  | cons r rs ih =>
    rw [List.length_cons, List.range'_succ, List.foldl_cons]
    simp only [scanStep, enc_val]
    rw [show enc (r::rs) / 2^(r+1) = enc rs from enc_div r (enc rs), ih]
    simp

def innerStep (B d : ℕ) (t : Array ℤ) (j : ℕ) : Array ℤ :=
  let c : ℤ := Int.ofNat (B-j+2)
  t.setIfInBounds (j-1) (t[j-1]?.getD 0 * c^d - t[j]?.getD 0 * (c-1)^d)

def outerStep (len : ℕ) (s : Array ℕ) (t : Array ℤ) (i : ℕ) : Array ℤ :=
  (List.range' 1 (len-i)).foldl (innerStep (len-i) (s[len-i-1]?.getD 0)) t

lemma b_fold (n : ℕ) :
    b n = let len := n.bitIndices.length+1
          let s := ((List.range len).foldl scanStep (2*n+1, Array.emptyWithCapacity len)).2.reverse
          ((List.range' 1 (len-1)).foldl (outerStep len s) (Array.replicate len (1 : ℤ)))[0]?.getD 0 := by
  unfold b
  simp only [forInId, Id.run, idBind]
  rfl

def block (r : ℕ) : List Bool := true :: List.replicate r false

lemma raw_rev (rs : List ℕ) (r : ℕ) :
    (raw (r::rs)).reverse = (raw rs).reverse ++ block r := by
  simp [raw, block, List.append_assoc]

lemma norm_repl (r : ℕ) (w : List Bool) (k : ℕ) :
    norm (List.replicate r false ++ w) k = ((k : ℤ)+1)^r * norm w k := by
  induction r with
  | zero => simp
  | succ r ih => simp [List.replicate_succ, norm, ih, pow_succ]; ring

lemma norm_block (r : ℕ) (w : List Bool) (k : ℕ) :
    norm (block r ++ w) k = norm w (k+1) * ((k : ℤ)+2)^(r+1) - norm w k * ((k : ℤ)+1)^(r+1) := by
  simp only [block, List.cons_append, norm, norm_repl, Nat.cast_add, Nat.cast_one]
  rw [show (k : ℤ)+1+1 = (k : ℤ)+2 by ring]
  rw [pow_succ, pow_succ]
  ring

-- Entries before start have already been updated; later entries still describe w.
lemma inner_correct (B r : ℕ) (w : List Bool) (count start : ℕ) (t : Array ℤ)
    (he : start+count = B) (hs : B < t.size)
    (ht : ∀ j ≤ B, t[j]? = some (if j < start then norm (block r ++ w) (B-1-j) else norm w (B-j))) :
    let u := (List.range' (start+1) count).foldl (innerStep B (r+1)) t
    B < u.size ∧ ∀ j < B, u[j]? = some (norm (block r ++ w) (B-1-j)) := by
  induction count generalizing start t with
  | zero =>
    simp only [List.range'_zero, List.foldl_nil]
    exact ⟨hs, fun j hj => by rw [ht j (by omega), if_pos (by omega)]⟩
  | succ count ih =>
    simp only [List.range'_succ, List.foldl_cons]
    apply ih (start+1) (innerStep B (r+1) t (start+1)) (by omega)
    · simpa [innerStep] using hs
    · intro j hj
      by_cases hjr : j = start
      · subst j
        have hs' : start < B := by omega
        have h1 := ht start hs'.le
        have h2 := ht (start+1) (by omega)
        have hcast : (Int.ofNat (B-(start+1)+2)) = ((B-1-start : ℕ) : ℤ)+2 := by
          have e : B - (start+1) = B - 1 - start := by omega
          rw [e, Int.ofNat_eq_natCast, Nat.cast_add]; rfl
        simp only [innerStep, Nat.add_sub_cancel, Array.getElem?_setIfInBounds, eq_self, if_true,
          if_pos (lt_trans hs' hs), h1, h2, lt_irrefl, if_false, if_neg (by omega : ¬start+1 < start),
          Option.getD_some, if_pos (Nat.lt_succ_self start)]
        rw [norm_block, hcast, show B-start = (B-1-start)+1 by omega,
          show B-(start+1)=B-1-start by omega]
        ring_nf
      · have he' : (j < start+1) = (j < start) := propext (by omega)
        simpa only [innerStep, Nat.add_sub_cancel, Array.getElem?_setIfInBounds, if_neg (Ne.symm hjr), he'] using ht j hj

lemma outer_correct (ds : List ℕ) (len start : ℕ) (s : Array ℕ) (t : Array ℤ) (w : List Bool)
    (he : start+ds.length = len) (hs : ds.length < t.size)
    (hd : ∀ j (hj : j < ds.length), s[len-(start+j)-1]? = some (ds[j]+1))
    (ht : ∀ j ≤ ds.length, t[j]? = some (norm w (ds.length-j))) :
    ((List.range' start ds.length).foldl (outerStep len s) t)[0]? = some (norm ((raw ds).reverse ++ w) 0) := by
  induction ds generalizing start t w with
  | nil => simpa [raw] using ht 0 (by simp)
  | cons r ds ih =>
    let B := ds.length+1
    have hB : len-start = B := by simp [B] at he ⊢; omega
    have hd0 := hd 0 (by simp)
    change s[len-(start+0)-1]? = some (r+1) at hd0
    simp only [Nat.add_zero, hB] at hd0
    have hfirst : outerStep len s t start = (List.range' 1 B).foldl (innerStep B (r+1)) t := by
      simp [outerStep, hd0, hB]
    have hloop := inner_correct B r w B 0 t (by simp) hs (by simpa using ht)
    change B < ((List.range' 1 B).foldl (innerStep B (r+1)) t).size ∧ _ at hloop
    rw [List.length_cons, List.range'_succ, List.foldl_cons, hfirst, raw_rev, List.append_assoc]
    apply ih (start+1) _ (block r ++ w)
    · simp at he; omega
    · exact lt_trans (by simp [B]) hloop.1
    · intro j hj
      have hh := hd (j+1) (by simpa using hj)
      simp only [List.getElem_cons_succ] at hh
      simpa [Nat.add_assoc, Nat.add_comm j 1] using hh
    · intro j hj
      simpa [B] using hloop.2 j (by dsimp [B]; omega)

lemma a_enc (ds : List ℕ) : (a (enc ds) : ℤ) = norm (raw ds).reverse 0 := by
  classical
  have he (σ : Equiv.Perm (Fin ((enc ds).size+1))) :
      ((Finset.univ : Finset (Fin ((enc ds).size+1))).filter (fun p => p < σ p) =
        Finset.univ.filter (fun p => p.val+1 < (enc ds).size+1 ∧ (enc ds).testBit ((enc ds).size+1-(p.val+1)-1) = true)) ↔
      Good (raw ds).reverse 0 σ := by
    simp only [Finset.ext_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    have hv (i : ℕ) (hi : i < (enc ds).size) :
        (raw ds).reverse[i]? = some ((enc ds).testBit ((enc ds).size+1-(i+1)-1)) := by
      rw [List.getElem?_reverse (by rw [← enc_size]; exact hi)]
      rw [← enc_size, show (enc ds).size - 1 - i = (enc ds).size+1-(i+1)-1 by omega]
      apply enc_bit
      rw [← enc_size]
      omega
    constructor
    · intro h i hi v hh
      have hi' : i < (enc ds).size := by
        have hm := List.getElem?_eq_some_iff.mp hh
        simpa [← enc_size] using hm.1
      have e := Option.some.inj ((hv i hi').symm.trans hh)
      subst v
      simpa [Fin.lt_def, show i+1 < (enc ds).size+1 by omega] using h ⟨i, by omega⟩
    · intro h p
      by_cases hp : p.val < (enc ds).size
      · simpa [show p.val+1 < (enc ds).size+1 by omega] using
          h p.val (by simpa using p.isLt) _ (hv p.val hp)
      · have hs := (σ p).isLt
        change (p.val < (σ p).val ↔ _)
        have nh : ¬p.val < (σ p).val := by omega
        have nh' : ¬p.val+1 < (enc ds).size+1 := by omega
        simp [nh, nh']
  have ha : a (enc ds) = ct (raw ds).reverse 0 ((enc ds).size+1) := by
    unfold a ct
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    apply Nat.card_congr
    refine Equiv.subtypeEquivRight ?_
    intro σ
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using he σ
  rw [ha, show (enc ds).size+1 = (raw ds).reverse.length+0+1 by simp [enc_size], ct_norm]
  simp

lemma b_enc (ds : List ℕ) : b (enc ds) = norm (raw ds).reverse 0 := by
  rw [b_fold]
  dsimp only []
  rw [enc_weight, Nat.add_sub_cancel]
  have hscan := scan_aux (0::ds) 0 (Array.emptyWithCapacity (ds.length+1))
  simp only [enc, pow_zero, one_mul, List.length_cons] at hscan
  rw [List.range_eq_range', hscan]
  simp only [Array.emptyWithCapacity_eq, Array.empty_append, List.map_cons, zero_add]
  have hd (j : ℕ) (hj : j < ds.length) :
      (1 :: ds.map (·+1)).toArray.reverse[ds.length+1-(1+j)-1]? = some (ds[j]+1) := by
    have hsz : (1 :: ds.map (·+1)).toArray.size = ds.length+1 := by simp
    rw [Array.getElem?_reverse (by rw [hsz]; omega), hsz, show ds.length+1-1-(ds.length+1-(1+j)-1) = j+1 by omega]
    simp [hj]
  rw [outer_correct ds (ds.length+1) 1 _ _ [] (by omega) (by simp) hd]
  · simp
  · intro j hj
    simp [norm, show j < ds.length+1 by omega]

end OMA.A329369

open OMA.A329369

theorem OMA.solution : type_of% @OMA.S_mo_471767.main := by
  intro n
  obtain ⟨ds, rfl⟩ := enc_surj n
  exact (b_enc ds).trans (a_enc ds).symm