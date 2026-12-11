import OMAStatements.S_mo_185399

namespace OMA.S_mo_185399

section Proofs

variable {R : Type*} [CommRing R] {r : ℕ}

private lemma rootVec_apply (a b p q : Fin (r + 1)) :
    (rootVec (R := R) a b) p q = if a = p ∧ b = q then 1 else 0 := by
  simp [rootVec, Matrix.single]

private lemma simpleCoroot_eq_bracket (i : Fin r) :
    simpleCoroot (R := R) i =
      rootVec i.castSucc i.succ * rootVec i.succ i.castSucc -
      rootVec i.succ i.castSucc * rootVec i.castSucc i.succ := by
  ext p q
  simp only [simpleCoroot, Matrix.sub_apply, Matrix.mul_apply, rootVec_apply]
  have h1 : (∑ x : Fin (r + 1),
      (if i.castSucc = p ∧ i.succ = x then (1 : R) else 0) *
      (if i.succ = x ∧ i.castSucc = q then (1 : R) else 0)) =
      if i.castSucc = p ∧ i.castSucc = q then 1 else 0 := by
    rw [Finset.sum_eq_single i.succ]
    · by_cases hp : i.castSucc = p <;> by_cases hq : i.castSucc = q <;> simp [hp, hq]
    · intro x _ hx
      have hne : ¬ (i.succ = x) := fun h => hx h.symm
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : (∑ x : Fin (r + 1),
      (if i.succ = p ∧ i.castSucc = x then (1 : R) else 0) *
      (if i.castSucc = x ∧ i.succ = q then (1 : R) else 0)) =
      if i.succ = p ∧ i.succ = q then 1 else 0 := by
    rw [Finset.sum_eq_single i.castSucc]
    · by_cases hp : i.succ = p <;> by_cases hq : i.succ = q <;> simp [hp, hq]
    · intro x _ hx
      have hne : ¬ (i.castSucc = x) := fun h => hx h.symm
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1, h2]

private lemma corootDual_simpleCoroot (i j : Fin r) :
    corootDual i (simpleCoroot (R := R) j) = if i = j then 1 else 0 := by
  simp only [corootDual, simpleCoroot, Matrix.sub_apply, rootVec_apply]
  have hcs : j.castSucc ≠ j.succ := fun h => by
    have := congrArg Fin.val h; simp at this
  have hsplit : ∀ k : Fin (r + 1),
      (if k.val ≤ i.val then
        (if j.castSucc = k ∧ j.castSucc = k then (1 : R) else 0) -
        (if j.succ = k ∧ j.succ = k then (1 : R) else 0)
      else 0) =
      (if k = j.castSucc then (if j.val ≤ i.val then (1 : R) else 0) else 0) -
      (if k = j.succ then (if j.val + 1 ≤ i.val then (1 : R) else 0) else 0) := by
    intro k
    by_cases h1 : k = j.castSucc
    · subst h1
      by_cases hle : j.val ≤ i.val <;> simp [hcs, hcs.symm, hle]
    · by_cases h2 : k = j.succ
      · subst h2
        by_cases hle : j.val + 1 ≤ i.val <;> simp [hcs, hcs.symm, hle]
      · have h1' : j.castSucc ≠ k := fun h => h1 h.symm
        have h2' : j.succ ≠ k := fun h => h2 h.symm
        by_cases hle : k.val ≤ i.val <;> simp [h1, h2, h1', h2', hle]
  simp_rw [hsplit]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  by_cases hij : i = j
  · subst hij
    have hnot : ¬ (i.val + 1 ≤ i.val) := by omega
    simp [hnot]
  · simp only [hij, ↓reduceIte]
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    by_cases hle : j.val ≤ i.val
    · have hle2 : j.val + 1 ≤ i.val := by omega
      simp [hle, hle2]
    · have hle2 : ¬ (j.val + 1 ≤ i.val) := by omega
      simp [hle, hle2]

private lemma corootDual_rootVec (i : Fin r) (a b : Fin (r + 1)) (hab : a ≠ b) :
    corootDual i (rootVec (R := R) a b) = 0 := by
  simp only [corootDual, rootVec_apply]
  apply Finset.sum_eq_zero
  intro j _
  split_ifs with h1 h2
  · exact absurd (h2.1.trans h2.2.symm) hab
  · rfl
  · rfl

private lemma rootDual_simpleCoroot (a b : Fin (r + 1)) (j : Fin r) (hab : a ≠ b) :
    rootDual a b (simpleCoroot (R := R) j) = 0 := by
  simp only [rootDual, simpleCoroot, Matrix.sub_apply, rootVec_apply]
  have h1 : ¬ (j.castSucc = a ∧ j.castSucc = b) := fun h => hab (h.1.symm.trans h.2)
  have h2 : ¬ (j.succ = a ∧ j.succ = b) := fun h => hab (h.1.symm.trans h.2)
  simp [h1, h2]

private lemma rootDual_rootVec (a b c d : Fin (r + 1)) :
    rootDual a b (rootVec (R := R) c d) = if a = c ∧ b = d then 1 else 0 := by
  simp only [rootDual, rootVec_apply]
  by_cases ha : a = c <;> by_cases hb : b = d <;> simp [ha, hb, eq_comm]

private lemma diagWeight_corootDual (X : Matrix (Fin (r + 1)) (Fin (r + 1)) R)
    (htr : Matrix.trace X = 0) (j : Fin (r + 1)) :
    diagWeight (fun i => corootDual i X) j = X j j := by
  simp only [diagWeight, corootDual]
  by_cases hj : j.val < r
  · simp only [hj, ↓reduceDIte]
    by_cases hj0 : 0 < j.val
    · simp only [hj0, ↓reduceDIte]
      rw [← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single j]
      · have h1 : ¬ (j.val ≤ j.val - 1) := by omega
        simp [h1]
      · intro k _ hkj
        have hne : k.val ≠ j.val := fun h => hkj (Fin.ext h)
        by_cases hle : k.val ≤ j.val
        · have hle2 : k.val ≤ j.val - 1 := by omega
          simp [hle, hle2]
        · have hle2 : ¬ (k.val ≤ j.val - 1) := by omega
          simp [hle, hle2]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hj0, ↓reduceDIte, sub_zero]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj
        have hne : ¬ (k.val ≤ j.val) := by
          have : k.val ≠ j.val := fun h => hkj (Fin.ext h)
          omega
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hj, ↓reduceDIte]
    have hjr : j.val = r := by omega
    by_cases hj0 : 0 < j.val
    · simp only [hj0, ↓reduceDIte, zero_sub]
      have hsum : (∑ k : Fin (r + 1), X k k) = 0 := htr
      have hpart : (∑ k : Fin (r + 1), if k.val ≤ j.val - 1 then X k k else 0) + X j j =
          ∑ k : Fin (r + 1), X k k := by
        have : X j j = ∑ k : Fin (r + 1), if k = j then X k k else 0 := by simp
        rw [this, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro k _
        by_cases hkj : k = j
        · subst hkj
          have hnot : ¬ (k.val ≤ k.val - 1) := by omega
          simp [hnot]
        · have hle : k.val ≤ j.val - 1 := by
            have : k.val ≠ j.val := fun h => hkj (Fin.ext h)
            have : k.val < r + 1 := k.isLt
            omega
          simp [hkj, hle]
      rw [hsum] at hpart
      calc
        -(∑ k : Fin (r + 1), if k.val ≤ j.val - 1 then X k k else 0)
            = -(∑ k : Fin (r + 1), if k.val ≤ j.val - 1 then X k k else 0) +
              ((∑ k : Fin (r + 1), if k.val ≤ j.val - 1 then X k k else 0) + X j j) := by
                rw [hpart, add_zero]
        _ = X j j := by ring
    · simp only [hj0, ↓reduceDIte, sub_zero]
      have hsum : (∑ k : Fin (r + 1), X k k) = 0 := htr
      have heq : (∑ k : Fin (r + 1), X k k) = X j j := by
        rw [Finset.sum_eq_single j]
        · intro k _ hkj
          have : k.val < r + 1 := k.isLt
          exact absurd (Fin.ext (by omega)) hkj
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [← heq, hsum]

private lemma eq_coordMatrix (X : Matrix (Fin (r + 1)) (Fin (r + 1)) R)
    (htr : Matrix.trace X = 0) :
    X = coordMatrix (fun i => corootDual i X) (fun a b => rootDual a b X) := by
  ext a b
  simp only [coordMatrix, Matrix.of_apply, rootDual]
  split_ifs with hab
  · subst hab; exact (diagWeight_corootDual X htr a).symm
  · rfl

private lemma eq_chevalley_expansion (X : Matrix (Fin (r + 1)) (Fin (r + 1)) R)
    (htr : Matrix.trace X = 0) :
    X = (∑ i : Fin r, corootDual i X • simpleCoroot i) +
        ∑ a : Fin (r + 1), ∑ b : Fin (r + 1),
          if a ≠ b then rootDual a b X • rootVec a b else 0 := by
  ext p q
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hpq : p = q
  · subst hpq
    have hoff : (∑ a : Fin (r + 1), ∑ b : Fin (r + 1),
        (if a ≠ b then rootDual a b X • rootVec (R := R) a b else 0) p p) = 0 := by
      apply Finset.sum_eq_zero; intro a _
      apply Finset.sum_eq_zero; intro b _
      split_ifs with hab
      · simp only [Matrix.smul_apply, rootVec_apply, smul_eq_mul]
        have hnot : ¬ (a = p ∧ b = p) := fun h => hab (h.1.trans h.2.symm)
        simp [hnot]
      · rfl
    rw [hoff, add_zero]
    rw [← diagWeight_corootDual X htr p]
    simp only [diagWeight, simpleCoroot, Matrix.sub_apply, rootVec_apply]
    have hrew : ∀ i : Fin r,
        corootDual i X *
          ((if i.castSucc = p ∧ i.castSucc = p then (1 : R) else 0) -
           (if i.succ = p ∧ i.succ = p then (1 : R) else 0)) =
        (if i.val = p.val then corootDual i X else 0) -
        (if i.val + 1 = p.val then corootDual i X else 0) := by
      intro i
      by_cases h1 : i.val = p.val
      · have hc : i.castSucc = p := Fin.ext h1
        have hs : i.succ ≠ p := fun h => by have := congrArg Fin.val h; simp at this; omega
        simp [hc, hs, h1]
      · have hc : i.castSucc ≠ p := fun h => h1 (congrArg Fin.val h)
        by_cases h2 : i.val + 1 = p.val
        · have hs : i.succ = p := Fin.ext h2
          simp [hc, hs, h1, h2]
        · have hs : i.succ ≠ p := fun h => h2 (congrArg Fin.val h)
          simp [hc, hs, h1, h2]
    simp_rw [hrew, Finset.sum_sub_distrib]
    congr 1
    · by_cases hp : p.val < r
      · simp only [hp, ↓reduceDIte]
        rw [Finset.sum_eq_single (⟨p.val, hp⟩ : Fin r)]
        · simp
        · intro i _ hi
          have : i.val ≠ p.val := fun h => hi (Fin.ext h)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hp, ↓reduceDIte]
        symm
        apply Finset.sum_eq_zero; intro i _
        have : i.val ≠ p.val := by have := i.isLt; omega
        simp [this]
    · by_cases hp0 : 0 < p.val
      · simp only [hp0, ↓reduceDIte]
        rw [Finset.sum_eq_single (⟨p.val - 1, by omega⟩ : Fin r)]
        · have : p.val - 1 + 1 = p.val := by omega
          simp [this]
        · intro i _ hi
          have : i.val + 1 ≠ p.val := fun h => hi (Fin.ext (by dsimp; omega))
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hp0, ↓reduceDIte]
        symm
        apply Finset.sum_eq_zero; intro i _
        have : i.val + 1 ≠ p.val := by omega
        simp [this]
  · have hdiag : (∑ i : Fin r, corootDual i X * simpleCoroot (R := R) i p q) = 0 := by
      apply Finset.sum_eq_zero; intro i _
      have h0 : simpleCoroot (R := R) i p q = 0 := rootDual_simpleCoroot p q i hpq
      rw [h0, mul_zero]
    rw [hdiag, zero_add]
    rw [Finset.sum_eq_single p]
    · rw [Finset.sum_eq_single q]
      · simp [hpq, rootDual, rootVec_apply]
      · intro b _ hbq
        split_ifs with hab
        · simp [rootVec_apply, hbq]
        · rfl
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ hap
      apply Finset.sum_eq_zero; intro b _
      split_ifs with hab
      · simp [rootVec_apply, hap]
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma pow_apply_eq_sum_walks (M : Matrix (Fin (r + 1)) (Fin (r + 1)) R) :
    ∀ (k : ℕ) (a b : Fin (r + 1)),
      (M ^ (k + 1)) a b =
        ∑ w : Fin k → Fin (r + 1),
          (∏ t : Fin k,
            M (Fin.cons (α := fun _ => Fin (r + 1)) a w t.castSucc)
              (Fin.cons (α := fun _ => Fin (r + 1)) a w t.succ)) *
            M (Fin.cons (α := fun _ => Fin (r + 1)) a w (Fin.last k)) b
  | 0, a, b => by
      simp [pow_one]
  | k + 1, a, b => by
      rw [pow_succ, Matrix.mul_apply]
      simp_rw [pow_apply_eq_sum_walks M k a]
      simp_rw [Finset.sum_mul]
      rw [← Fintype.sum_prod_type']
      let e : Fin (r + 1) × (Fin k → Fin (r + 1)) ≃ (Fin (k + 1) → Fin (r + 1)) :=
        { toFun := fun p => Fin.snoc (α := fun _ => Fin (r + 1)) p.2 p.1
          invFun := fun f => (f (Fin.last k), Fin.init f)
          left_inv := fun ⟨c, w⟩ => by
            ext
            · simp [Fin.snoc_last]
            · simp [Fin.init_snoc]
          right_inv := fun f => Fin.snoc_init_self f }
      rw [Fintype.sum_equiv e]
      intro ⟨c, w⟩
      simp only [e, Equiv.coe_fn_mk, Fin.prod_univ_castSucc, mul_assoc]
      have hcons_cast : ∀ t : Fin k,
          Fin.cons (α := fun _ => Fin (r + 1)) a (Fin.snoc (α := fun _ => Fin (r + 1)) w c)
            t.castSucc.castSucc =
          Fin.cons (α := fun _ => Fin (r + 1)) a w t.castSucc := by
        intro t
        cases k with
        | zero => exact Fin.elim0 t
        | succ m =>
          cases t using Fin.cases with
          | zero => rfl
          | succ i =>
            change Fin.snoc (α := fun _ => Fin (r + 1)) w c i.castSucc.castSucc = w i.castSucc
            simp [Fin.snoc_castSucc]
      have hcons_succ : ∀ t : Fin k,
          Fin.cons (α := fun _ => Fin (r + 1)) a (Fin.snoc (α := fun _ => Fin (r + 1)) w c)
            t.castSucc.succ =
          Fin.cons (α := fun _ => Fin (r + 1)) a w t.succ := by
        intro t
        change Fin.snoc (α := fun _ => Fin (r + 1)) w c t.castSucc = w t
        simp [Fin.snoc_castSucc]
      have hcons_last_cast :
          Fin.cons (α := fun _ => Fin (r + 1)) a (Fin.snoc (α := fun _ => Fin (r + 1)) w c)
            (Fin.last k).castSucc =
          Fin.cons (α := fun _ => Fin (r + 1)) a w (Fin.last k) := by
        cases k with
        | zero => rfl
        | succ m =>
          change Fin.snoc (α := fun _ => Fin (r + 1)) w c (Fin.last m).castSucc = w (Fin.last m)
          simp [Fin.snoc_castSucc]
      have hcons_last_succ :
          Fin.cons (α := fun _ => Fin (r + 1)) a (Fin.snoc (α := fun _ => Fin (r + 1)) w c)
            (Fin.last k).succ = c := by
        change Fin.snoc (α := fun _ => Fin (r + 1)) w c (Fin.last k) = c
        simp [Fin.snoc_last]
      have hcons_last :
          Fin.cons (α := fun _ => Fin (r + 1)) a (Fin.snoc (α := fun _ => Fin (r + 1)) w c)
            (Fin.last (k + 1)) = c := by
        change Fin.snoc (α := fun _ => Fin (r + 1)) w c (Fin.last k) = c
        simp [Fin.snoc_last]
      congr 1
      · apply Finset.prod_congr rfl
        intro t _
        rw [hcons_cast t, hcons_succ t]
      · rw [hcons_last_cast, hcons_last_succ, hcons_last]

private lemma trace_pow_eq_closedWalk (M : Matrix (Fin (r + 1)) (Fin (r + 1)) R) (k : ℕ) :
    Matrix.trace (M ^ (k + 1)) =
      ∑ w : Fin (k + 1) → Fin (r + 1),
        ∏ t : Fin (k + 1),
          M (w t) (w ⟨(t.val + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩) := by
  change (∑ a : Fin (r + 1), (M ^ (k + 1)) a a) = _
  simp_rw [pow_apply_eq_sum_walks M k]
  rw [← Fintype.sum_prod_type']
  let e : Fin (r + 1) × (Fin k → Fin (r + 1)) ≃ (Fin (k + 1) → Fin (r + 1)) :=
    { toFun := fun p => Fin.cons (α := fun _ => Fin (r + 1)) p.1 p.2
      invFun := fun f => (f 0, Fin.tail f)
      left_inv := fun ⟨a, w⟩ => by
        ext
        · rfl
        · simp [Fin.tail_cons]
      right_inv := fun f => Fin.cons_self_tail f }
  rw [Fintype.sum_equiv e]
  intro ⟨a, w⟩
  simp only [e, Equiv.coe_fn_mk, Fin.prod_univ_castSucc]
  congr 1
  · apply Finset.prod_congr rfl
    intro t _
    have hmod : (⟨(t.castSucc.val + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩ : Fin (k + 1)) =
        t.succ := by
      apply Fin.ext
      have ht : t.val + 1 < k + 1 := Nat.succ_lt_succ t.isLt
      simp [Nat.mod_eq_of_lt ht]
    rw [hmod]
  · have hmod : (⟨((Fin.last k).val + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩ : Fin (k + 1)) =
        0 := by
      apply Fin.ext
      simp
    rw [hmod]
    rfl

private lemma trace_conj_pow (g : (Matrix (Fin (r + 1)) (Fin (r + 1)) R)ˣ)
    (X : Matrix (Fin (r + 1)) (Fin (r + 1)) R) (k : ℕ) :
    Matrix.trace ((g.val * X * g.inv) ^ k) = Matrix.trace (X ^ k) := by
  have hpow : (g.val * X * g.inv) ^ k = g.val * X ^ k * g.inv := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      calc
        g.val * X ^ k * g.inv * (g.val * X * g.inv)
            = g.val * X ^ k * (g.inv * g.val) * X * g.inv := by simp [Matrix.mul_assoc]
        _ = g.val * (X ^ k * X) * g.inv := by rw [g.inv_val]; simp [Matrix.mul_assoc]
  rw [hpow, Matrix.trace_mul_cycle, g.inv_val, Matrix.one_mul]

private lemma trace_ad_pow (X Y : Matrix (Fin (r + 1)) (Fin (r + 1)) R) (k : ℕ) :
    Matrix.trace (∑ j : Fin (k + 1), X ^ j.val * (Y * X - X * Y) * X ^ (k - j.val)) = 0 := by
  rw [Matrix.trace_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub]
  have h1 : Matrix.trace (X ^ j.val * (Y * X) * X ^ (k - j.val)) =
      Matrix.trace (X ^ (k + 1) * Y) := by
    rw [Matrix.trace_mul_cycle, ← Matrix.mul_assoc, ← pow_add]
    have hj : k - j.val + j.val = k := Nat.sub_add_cancel (Nat.le_of_lt_succ j.isLt)
    rw [hj, Matrix.trace_mul_cycle, ← pow_succ']
  have h2 : Matrix.trace (X ^ j.val * (X * Y) * X ^ (k - j.val)) =
      Matrix.trace (X ^ (k + 1) * Y) := by
    rw [Matrix.trace_mul_cycle, ← Matrix.mul_assoc, ← pow_add]
    have hj : k - j.val + j.val = k := Nat.sub_add_cancel (Nat.le_of_lt_succ j.isLt)
    rw [hj, ← pow_succ]
  rw [h1, h2, sub_self]

private lemma sum_diagWeight_sq (h : Fin r → R) :
    (∑ a : Fin (r + 1), diagWeight h a ^ 2) =
      ∑ i : Fin r, ∑ j : Fin r, cartanEntry (R := R) i j * h i * h j := by
  let p : Fin (r + 1) → R := fun a => if ha : a.val < r then h ⟨a.val, ha⟩ else 0
  let q : Fin (r + 1) → R := fun a => if ha0 : 0 < a.val then h ⟨a.val - 1, by omega⟩ else 0
  have hdw : ∀ a : Fin (r + 1), diagWeight h a ^ 2 = p a ^ 2 + q a ^ 2 - 2 * (p a * q a) := by
    intro a
    change (p a - q a) ^ 2 = p a ^ 2 + q a ^ 2 - 2 * (p a * q a)
    ring
  simp_rw [hdw, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hp : (∑ a : Fin (r + 1), p a ^ 2) = ∑ i : Fin r, h i ^ 2 := by
    rw [Fin.sum_univ_castSucc]
    have hlast : p (Fin.last r) = 0 := by simp [p]
    rw [hlast, zero_pow (by norm_num), add_zero]
    apply Finset.sum_congr rfl
    intro i _
    simp [p]
  have hq : (∑ a : Fin (r + 1), q a ^ 2) = ∑ i : Fin r, h i ^ 2 := by
    rw [Fin.sum_univ_succ]
    have hzero : q 0 = 0 := by simp [q]
    rw [hzero, zero_pow (by norm_num), zero_add]
    apply Finset.sum_congr rfl
    intro i _
    simp [q]
  have hpq : (∑ a : Fin (r + 1), p a * q a) =
      ∑ i : Fin r, if hi : i.val + 1 < r then h ⟨i.val + 1, hi⟩ * h i else 0 := by
    rw [Fin.sum_univ_succ]
    have hzero : q 0 = 0 := by simp [q]
    rw [hzero, mul_zero, zero_add]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i.val + 1 < r <;> simp [p, q, hi]
  rw [hp, hq, hpq]
  have hcartan : ∀ i : Fin r,
      (∑ j : Fin r, cartanEntry (R := R) i j * h i * h j) =
        2 * h i ^ 2 -
        (if hi : i.val + 1 < r then h i * h ⟨i.val + 1, hi⟩ else 0) -
        (if hi0 : 0 < i.val then h i * h ⟨i.val - 1, by omega⟩ else 0) := by
    intro i
    have hsplit : ∀ j : Fin r,
        cartanEntry (R := R) i j * h i * h j =
        (if j = i then 2 * h i ^ 2 else 0) -
        (if i.val + 1 = j.val then h i * h j else 0) -
        (if j.val + 1 = i.val then h i * h j else 0) := by
      intro j
      simp only [cartanEntry]
      by_cases hij : i = j
      · subst hij
        simp; ring
      · have hji : j ≠ i := fun h => hij h.symm
        by_cases h1 : i.val + 1 = j.val
        · have h2 : ¬ (j.val + 1 = i.val) := by omega
          simp [hij, hji, h1, h2]
        · by_cases h2 : j.val + 1 = i.val
          · simp [hij, hji, h1, h2]
          · simp [hij, hji, h1, h2]
    simp_rw [hsplit, Finset.sum_sub_distrib]
    congr 1
    · congr 1
      · simp
      · by_cases hi : i.val + 1 < r
        · simp only [hi, ↓reduceDIte]
          rw [Finset.sum_eq_single (⟨i.val + 1, hi⟩ : Fin r)]
          · simp
          · intro j _ hj
            have : ¬ (i.val + 1 = j.val) := fun h => hj (Fin.ext h.symm)
            simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [hi, ↓reduceDIte]
          apply Finset.sum_eq_zero; intro j _
          have : ¬ (i.val + 1 = j.val) := by have := j.isLt; omega
          simp [this]
    · by_cases hi0 : 0 < i.val
      · simp only [hi0, ↓reduceDIte]
        rw [Finset.sum_eq_single (⟨i.val - 1, by omega⟩ : Fin r)]
        · have : i.val - 1 + 1 = i.val := by omega
          simp [this]
        · intro j _ hj
          have : ¬ (j.val + 1 = i.val) := fun h => hj (Fin.ext (by dsimp; omega))
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hi0, ↓reduceDIte]
        apply Finset.sum_eq_zero; intro j _
        have : ¬ (j.val + 1 = i.val) := by omega
        simp [this]
  simp_rw [hcartan, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hshift :
      (∑ i : Fin r, if hi0 : 0 < i.val then h i * h ⟨i.val - 1, by omega⟩ else 0) =
      ∑ i : Fin r, if hi : i.val + 1 < r then h ⟨i.val + 1, hi⟩ * h i else 0 := by
    cases r with
    | zero => simp
    | succ m =>
      rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
      have h0 : ¬ (0 < (0 : Fin (m + 1)).val) := by simp
      have hlast : ¬ ((Fin.last m).val + 1 < m + 1) := by simp
      simp only [h0, hlast, ↓reduceDIte, zero_add, add_zero]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Fin.val_succ, Nat.succ_pos, ↓reduceDIte, Fin.val_castSucc,
        Nat.succ_lt_succ i.isLt]
      exact congrArg₂ (· * ·) (congrArg h (Fin.ext (by simp))) (congrArg h (Fin.ext (by simp)))
  have hcomm :
      (∑ i : Fin r, if hi : i.val + 1 < r then h i * h ⟨i.val + 1, hi⟩ else 0) =
      ∑ i : Fin r, if hi : i.val + 1 < r then h ⟨i.val + 1, hi⟩ * h i else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> ring
  rw [hshift, hcomm]
  ring

private lemma trace_sq_formula (X : Matrix (Fin (r + 1)) (Fin (r + 1)) R)
    (htr : Matrix.trace X = 0) :
    Matrix.trace (X ^ 2) =
      (∑ i : Fin r, ∑ j : Fin r,
        cartanEntry (R := R) i j * corootDual i X * corootDual j X) +
      ∑ a : Fin (r + 1), ∑ b : Fin (r + 1),
        if a ≠ b then rootDual a b X * rootDual b a X else 0 := by
  change (∑ a : Fin (r + 1), (X ^ 2) a a) = _
  simp_rw [sq, Matrix.mul_apply]
  rw [← sum_diagWeight_sq]
  have hsplit : ∀ a : Fin (r + 1),
      (∑ b : Fin (r + 1), X a b * X b a) =
        diagWeight (fun i => corootDual i X) a ^ 2 +
        ∑ b : Fin (r + 1), if a ≠ b then rootDual a b X * rootDual b a X else 0 := by
    intro a
    rw [diagWeight_corootDual X htr a]
    have hdiag : X a a ^ 2 = ∑ b : Fin (r + 1), if a = b then X a b * X b a else 0 := by
      rw [Finset.sum_eq_single a]
      · simp [sq]
      · intro b _ hba; simp [Ne.symm hba]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hdiag, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hab : a = b <;> simp [hab, rootDual]
  simp_rw [hsplit, Finset.sum_add_distrib]

private lemma trace_cube_formula (X : Matrix (Fin (r + 1)) (Fin (r + 1)) R)
    (htr : Matrix.trace X = 0) :
    Matrix.trace (X ^ 3) =
      (∑ j : Fin (r + 1), diagWeight (fun i => corootDual i X) j ^ 3) +
      3 * (∑ a : Fin (r + 1), ∑ b : Fin (r + 1),
        if a ≠ b then
          diagWeight (fun i => corootDual i X) a * rootDual a b X * rootDual b a X
        else 0) +
      ∑ a : Fin (r + 1), ∑ b : Fin (r + 1), ∑ c : Fin (r + 1),
        if a ≠ b ∧ b ≠ c ∧ c ≠ a then
          rootDual a b X * rootDual b c X * rootDual c a X
        else 0 := by
  have hcube : Matrix.trace (X ^ 3) =
      ∑ a : Fin (r + 1), ∑ b : Fin (r + 1), ∑ c : Fin (r + 1), X a b * X b c * X c a := by
    have h3 : X ^ 3 = X * X * X := by rw [pow_succ, pow_two]
    rw [h3]
    change (∑ a : Fin (r + 1), (X * X * X) a a) = _
    apply Finset.sum_congr rfl; intro a _
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hcube]
  have hpart : ∀ a b c : Fin (r + 1),
      X a b * X b c * X c a =
      (if a = b ∧ b = c then X a a ^ 3 else 0) +
      (if a = b ∧ b ≠ c then X a a * X a c * X c a else 0) +
      (if a ≠ b ∧ b = c then X b b * X b a * X a b else 0) +
      (if a ≠ b ∧ c = a then X a a * X a b * X b a else 0) +
      (if a ≠ b ∧ b ≠ c ∧ c ≠ a then X a b * X b c * X c a else 0) := by
    intro a b c
    by_cases hab : a = b
    · subst hab
      by_cases hbc : a = c
      · subst hbc; simp; ring
      · simp [hbc]
    · by_cases hbc : b = c
      · subst hbc
        have hca : b ≠ a := Ne.symm hab
        simp [hab, hca]; ring
      · by_cases hca : c = a
        · subst hca
          simp [hab, hbc]; ring
        · simp [hab, hbc, hca]
  have hpart_sum :
      (∑ a : Fin (r + 1), ∑ b : Fin (r + 1), ∑ c : Fin (r + 1), X a b * X b c * X c a) =
      ∑ a : Fin (r + 1), ∑ b : Fin (r + 1), ∑ c : Fin (r + 1),
        ((if a = b ∧ b = c then X a a ^ 3 else 0) +
         (if a = b ∧ b ≠ c then X a a * X a c * X c a else 0) +
         (if a ≠ b ∧ b = c then X b b * X b a * X a b else 0) +
         (if a ≠ b ∧ c = a then X a a * X a b * X b a else 0) +
         (if a ≠ b ∧ b ≠ c ∧ c ≠ a then X a b * X b c * X c a else 0)) :=
    Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => hpart a b c
  rw [hpart_sum]
  simp only [Finset.sum_add_distrib]
  have s1 : (∑ a : Fin (r + 1), ∑ b : Fin (r + 1), ∑ c : Fin (r + 1),
      if a = b ∧ b = c then X a a ^ 3 else 0) =
      ∑ j : Fin (r + 1), diagWeight (fun i => corootDual i X) j ^ 3 := by
    apply Finset.sum_congr rfl; intro a _
    rw [diagWeight_corootDual X htr a]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single a]
      · simp
      · intro c _ hca; simp [Ne.symm hca]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro b _ hba
      apply Finset.sum_eq_zero; intro c _
      simp [Ne.symm hba]
    · intro h; exact absurd (Finset.mem_univ _) h
  let S : R := ∑ a : Fin (r + 1), ∑ b : Fin (r + 1),
      if a ≠ b then diagWeight (fun i => corootDual i X) a * rootDual a b X * rootDual b a X else 0
  have s2 : (∑ a : Fin (r + 1), ∑ b : Fin (r + 1), ∑ c : Fin (r + 1),
      if a = b ∧ b ≠ c then X a a * X a c * X c a else 0) = S := by
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.sum_eq_single a]
    · apply Finset.sum_congr rfl; intro c _
      rw [diagWeight_corootDual X htr a]; simp [rootDual]
    · intro b _ hba
      apply Finset.sum_eq_zero; intro c _; simp [Ne.symm hba]
    · intro h; exact absurd (Finset.mem_univ _) h
  have s3 : (∑ a : Fin (r + 1), ∑ b : Fin (r + 1), ∑ c : Fin (r + 1),
      if a ≠ b ∧ b = c then X b b * X b a * X a b else 0) = S := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.sum_eq_single b]
    · by_cases hba : b ≠ a
      · have hab : a ≠ b := Ne.symm hba
        rw [diagWeight_corootDual X htr b]; simp [hba, hab, rootDual]
      · have hab : ¬ (a ≠ b) := fun h => hba (Ne.symm h)
        simp [hba, hab]
    · intro c _ hcb; simp [Ne.symm hcb]
    · intro h; exact absurd (Finset.mem_univ _) h
  have s4 : (∑ a : Fin (r + 1), ∑ b : Fin (r + 1), ∑ c : Fin (r + 1),
      if a ≠ b ∧ c = a then X a a * X a b * X b a else 0) = S := by
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    rw [Finset.sum_eq_single a]
    · rw [diagWeight_corootDual X htr a]; simp [rootDual]
    · intro c _ hca; simp [hca]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [s1, s2, s3, s4]
  change _ = _ + 3 * S + _
  dsimp only [rootDual]
  ring

private lemma diag_pow_apply (X : Matrix (Fin (r + 1)) (Fin (r + 1)) R)
    (hdiag : ∀ a b : Fin (r + 1), a ≠ b → X a b = 0) :
    ∀ (k : ℕ) (a b : Fin (r + 1)),
      (X ^ k) a b = if a = b then X a a ^ k else 0
  | 0, a, b => by simp [Matrix.one_apply]
  | k + 1, a, b => by
      rw [pow_succ, Matrix.mul_apply]
      simp_rw [diag_pow_apply X hdiag k]
      rw [Finset.sum_eq_single a]
      · by_cases hab : a = b
        · subst hab; simp [pow_succ]
        · simp [hab, hdiag a b hab]
      · intro c _ hca; simp [Ne.symm hca]
      · intro h; exact absurd (Finset.mem_univ _) h

private lemma chevalley_restrict (X : Matrix (Fin (r + 1)) (Fin (r + 1)) R)
    (htr : Matrix.trace X = 0)
    (hdiag : ∀ a b : Fin (r + 1), a ≠ b → rootDual a b X = 0) (k : ℕ) :
    Matrix.trace (X ^ (k + 1)) =
      powerSum (k + 1) (diagWeight (fun i => corootDual i X)) := by
  change (∑ j : Fin (r + 1), (X ^ (k + 1)) j j) = _
  simp only [powerSum]
  apply Finset.sum_congr rfl
  intro j _
  rw [diag_pow_apply X hdiag (k + 1) j j, if_pos rfl, diagWeight_corootDual X htr j]

private lemma permMatrix_mul_inv (σ : Equiv.Perm (Fin (r + 1))) :
    permMatrix (R := R) σ * permMatrix σ⁻¹ = 1 := by
  ext a b
  simp only [permMatrix, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (σ⁻¹ a)]
  · by_cases hab : a = b
    · subst hab; simp
    · simp [hab, Ne.symm hab]
  · intro c _ hca
    have hne : σ c ≠ a := fun h => hca (by rw [← h]; exact (σ.symm_apply_apply c).symm)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma weyl_invariance (σ : Equiv.Perm (Fin (r + 1))) :
    permMatrix (R := R) σ * permMatrix σ⁻¹ = 1 ∧
    (∀ (X : Matrix (Fin (r + 1)) (Fin (r + 1)) R) (k : ℕ),
      Matrix.trace ((permMatrix σ * X * permMatrix σ⁻¹) ^ k) = Matrix.trace (X ^ k)) ∧
    (∀ (d : Fin (r + 1) → R) (k : ℕ),
      powerSum k (d ∘ σ) = powerSum k d ∧ elemSym k (d ∘ σ) = elemSym k d) := by
  have hmul : permMatrix (R := R) σ * permMatrix σ⁻¹ = 1 := permMatrix_mul_inv σ
  have hmul' : permMatrix (R := R) σ⁻¹ * permMatrix σ = 1 := by
    simpa using permMatrix_mul_inv (R := R) σ⁻¹
  let g : (Matrix (Fin (r + 1)) (Fin (r + 1)) R)ˣ :=
    ⟨permMatrix σ, permMatrix σ⁻¹, hmul, hmul'⟩
  refine ⟨hmul, fun X k => trace_conj_pow g X k, fun d k => ⟨?_, ?_⟩⟩
  · exact Equiv.sum_comp σ (fun j => d j ^ k)
  · simp only [elemSym]
    refine Finset.sum_bij (fun s _ => s.map σ.toEmbedding) ?_ ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_powersetCard] at hs ⊢
      exact ⟨Finset.subset_univ _, by rw [Finset.card_map, hs.2]⟩
    · intro s₁ _ s₂ _ h
      ext x
      have := Finset.ext_iff.mp h (σ x)
      simpa using this
    · intro t ht
      refine ⟨t.map σ⁻¹.toEmbedding, ?_, ?_⟩
      · simp only [Finset.mem_powersetCard] at ht ⊢
        exact ⟨Finset.subset_univ _, by rw [Finset.card_map, ht.2]⟩
      · ext x
        simp only [Finset.mem_map, Equiv.toEmbedding_apply]
        constructor
        · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
          simpa using hz
        · intro hx
          exact ⟨σ⁻¹ x, ⟨x, hx, rfl⟩, by simp⟩
    · intro s _
      rw [Finset.prod_map]
      rfl

private lemma newton_identity (d : Fin (r + 1) → R) (k : ℕ) :
    (k : R) * elemSym k d =
      ∑ m : Fin k, (-1 : R) ^ m.val *
        elemSym (k - 1 - m.val) d * powerSum (m.val + 1) d := by
  let A : ℕ → R := fun m =>
    ∑ s ∈ (Finset.univ : Finset (Fin (r + 1))).powersetCard (k - 1 - m),
      ∑ j : Fin (r + 1), if j ∉ s then (∏ i ∈ s, d i) * d j ^ (m + 1) else 0
  let B : ℕ → R := fun m =>
    ∑ s ∈ (Finset.univ : Finset (Fin (r + 1))).powersetCard (k - 1 - m),
      ∑ j : Fin (r + 1), if j ∈ s then (∏ i ∈ s, d i) * d j ^ (m + 1) else 0
  have hsplit : ∀ m : Fin k,
      elemSym (k - 1 - m.val) d * powerSum (m.val + 1) d = A m.val + B m.val := by
    intro m
    simp only [elemSym, powerSum, A, B]
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro s _
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    by_cases hj : j ∈ s <;> simp [hj]
  have hBA : ∀ m : ℕ, m + 1 < k → B m = A (m + 1) := by
    intro m hm
    simp only [B, A]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    let S1 := ((Finset.univ : Finset (Fin (r + 1))).powersetCard (k - 1 - m)).filter (fun s => j ∈ s)
    let S2 := ((Finset.univ : Finset (Fin (r + 1))).powersetCard (k - 1 - (m + 1))).filter (fun t => j ∉ t)
    have h1 : (∑ s ∈ (Finset.univ : Finset (Fin (r + 1))).powersetCard (k - 1 - m),
        if j ∈ s then (∏ i ∈ s, d i) * d j ^ (m + 1) else 0) =
        ∑ s ∈ S1, (∏ i ∈ s, d i) * d j ^ (m + 1) := by
      rw [Finset.sum_filter]
    have h2 : (∑ t ∈ (Finset.univ : Finset (Fin (r + 1))).powersetCard (k - 1 - (m + 1)),
        if j ∉ t then (∏ i ∈ t, d i) * d j ^ (m + 1 + 1) else 0) =
        ∑ t ∈ S2, (∏ i ∈ t, d i) * d j ^ (m + 1 + 1) := by
      rw [Finset.sum_filter]
    rw [h1, h2]
    refine Finset.sum_bij (fun s _ => s.erase j) ?_ ?_ ?_ ?_
    · intro s hs
      simp only [S1, S2, Finset.mem_filter, Finset.mem_powersetCard] at hs ⊢
      refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.notMem_erase j s⟩
      rw [Finset.card_erase_of_mem hs.2, hs.1.2]
      omega
    · intro s₁ hs₁ s₂ hs₂ h
      simp only [S1, Finset.mem_filter] at hs₁ hs₂
      rw [← Finset.insert_erase hs₁.2, ← Finset.insert_erase hs₂.2, h]
    · intro t ht
      simp only [S1, S2, Finset.mem_filter, Finset.mem_powersetCard] at ht ⊢
      refine ⟨insert j t, ⟨⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self j t⟩,
        Finset.erase_insert ht.2⟩
      rw [Finset.card_insert_of_notMem ht.2, ht.1.2]
      omega
    · intro s hs
      simp only [S1, Finset.mem_filter] at hs
      rw [← Finset.mul_prod_erase s d hs.2, pow_succ]
      ring
  cases k with
  | zero => simp
  | succ k' =>
    have hBlast : B k' = 0 := by
      simp only [B, Nat.succ_sub_one, Nat.sub_self, Finset.powersetCard_zero, Finset.sum_singleton,
        Finset.notMem_empty, ↓reduceIte, Finset.sum_const_zero]
    have hA0 : A 0 = ((k' + 1 : ℕ) : R) * elemSym (k' + 1) d := by
      simp only [A, elemSym, Nat.succ_sub_one, Nat.sub_zero]
      have hrhs : ((k' + 1 : ℕ) : R) *
          (∑ u ∈ (Finset.univ : Finset (Fin (r + 1))).powersetCard (k' + 1), ∏ i ∈ u, d i) =
          ∑ u ∈ (Finset.univ : Finset (Fin (r + 1))).powersetCard (k' + 1),
            ∑ j : Fin (r + 1), if j ∈ u then ∏ i ∈ u, d i else 0 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro u hu
        simp only [Finset.mem_powersetCard] at hu
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hcard : (Finset.univ.filter (fun j => j ∈ u)).card = k' + 1 := by
          have : Finset.univ.filter (fun j => j ∈ u) = u := by ext x; simp
          rw [this, hu.2]
        rw [hcard]
      rw [hrhs]
      conv_lhs => rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      refine Finset.sum_bij (fun s _ => insert j s) ?_ ?_ ?_ ?_
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_powersetCard] at hs ⊢
        refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self j s⟩
        rw [Finset.card_insert_of_notMem hs.2, hs.1.2]
      · intro s₁ hs₁ s₂ hs₂ h
        simp only [Finset.mem_filter] at hs₁ hs₂
        have := congrArg (fun u => u.erase j) h
        simpa [Finset.erase_insert hs₁.2, Finset.erase_insert hs₂.2] using this
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_powersetCard] at hu ⊢
        refine ⟨u.erase j, ⟨⟨Finset.subset_univ _, ?_⟩, Finset.notMem_erase j u⟩,
          Finset.insert_erase hu.2⟩
        rw [Finset.card_erase_of_mem hu.2, hu.1.2]
        simp
      · intro s hs
        simp only [Finset.mem_filter] at hs
        rw [Finset.prod_insert hs.2, pow_one, mul_comm]
    have htele : ∀ n : ℕ, n ≤ k' →
        (∑ m ∈ Finset.range (n + 1), (-1 : R) ^ m * (A m + B m)) =
        A 0 + (-1 : R) ^ n * B n := by
      intro n hn
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hn), hBA n (by omega)]
        rw [pow_succ]
        ring
    have hsum : (∑ m : Fin (k' + 1), (-1 : R) ^ m.val *
        elemSym (k' + 1 - 1 - m.val) d * powerSum (m.val + 1) d) =
        ∑ m ∈ Finset.range (k' + 1), (-1 : R) ^ m * (A m + B m) := by
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl; intro m _
      rw [mul_assoc, hsplit m]
    rw [hsum, htele k' le_rfl, hBlast, mul_zero, add_zero, hA0]

private theorem main_proof :
    ∀ (R : Type*) [CommRing R] (r : ℕ),
      ((∀ i : Fin r,
          simpleCoroot (R := R) i =
            rootVec i.castSucc i.succ * rootVec i.succ i.castSucc -
            rootVec i.succ i.castSucc * rootVec i.castSucc i.succ) ∧
       (∀ i j : Fin r,
          corootDual i (simpleCoroot (R := R) j) = if i = j then 1 else 0) ∧
       (∀ (i : Fin r) (a b : Fin (r + 1)), a ≠ b →
          corootDual i (rootVec (R := R) a b) = 0) ∧
       (∀ (a b : Fin (r + 1)) (j : Fin r), a ≠ b →
          rootDual a b (simpleCoroot (R := R) j) = 0) ∧
       (∀ (a b c d : Fin (r + 1)),
          rootDual a b (rootVec (R := R) c d) = if a = c ∧ b = d then 1 else 0) ∧
       (∀ X : Matrix (Fin (r + 1)) (Fin (r + 1)) R, Matrix.trace X = 0 →
          X = (∑ i : Fin r, corootDual i X • simpleCoroot i) +
              ∑ a : Fin (r + 1), ∑ b : Fin (r + 1),
                if a ≠ b then rootDual a b X • rootVec a b else 0) ∧
       (∀ X : Matrix (Fin (r + 1)) (Fin (r + 1)) R, Matrix.trace X = 0 →
          X = coordMatrix (fun i => corootDual i X) (fun a b => rootDual a b X))) ∧
      ((∀ (X : Matrix (Fin (r + 1)) (Fin (r + 1)) R), Matrix.trace X = 0 →
          ∀ k : ℕ, Matrix.trace (X ^ (k + 1)) =
            closedWalkPoly k (fun i => corootDual i X) (fun a b => rootDual a b X)) ∧
       (∀ (g : (Matrix (Fin (r + 1)) (Fin (r + 1)) R)ˣ)
          (X : Matrix (Fin (r + 1)) (Fin (r + 1)) R) (k : ℕ),
          Matrix.trace ((g.val * X * g.inv) ^ k) = Matrix.trace (X ^ k)) ∧
       (∀ (X Y : Matrix (Fin (r + 1)) (Fin (r + 1)) R) (k : ℕ),
          Matrix.trace (∑ j : Fin (k + 1),
            X ^ j.val * (Y * X - X * Y) * X ^ (k - j.val)) = 0)) ∧
      ((∀ X : Matrix (Fin (r + 1)) (Fin (r + 1)) R, Matrix.trace X = 0 →
          Matrix.trace (X ^ 2) =
            (∑ i : Fin r, ∑ j : Fin r,
              cartanEntry (R := R) i j * corootDual i X * corootDual j X) +
            ∑ a : Fin (r + 1), ∑ b : Fin (r + 1),
              if a ≠ b then rootDual a b X * rootDual b a X else 0) ∧
       (∀ X : Matrix (Fin (r + 1)) (Fin (r + 1)) R, Matrix.trace X = 0 →
          Matrix.trace (X ^ 3) =
            (∑ j : Fin (r + 1), diagWeight (fun i => corootDual i X) j ^ 3) +
            3 * (∑ a : Fin (r + 1), ∑ b : Fin (r + 1),
              if a ≠ b then
                diagWeight (fun i => corootDual i X) a * rootDual a b X * rootDual b a X
              else 0) +
            ∑ a : Fin (r + 1), ∑ b : Fin (r + 1), ∑ c : Fin (r + 1),
              if a ≠ b ∧ b ≠ c ∧ c ≠ a then
                rootDual a b X * rootDual b c X * rootDual c a X
              else 0)) ∧
      ((∀ X : Matrix (Fin (r + 1)) (Fin (r + 1)) R,
          Matrix.trace X = 0 →
          (∀ a b : Fin (r + 1), a ≠ b → rootDual a b X = 0) →
          ∀ k : ℕ, Matrix.trace (X ^ (k + 1)) =
            powerSum (k + 1) (diagWeight (fun i => corootDual i X))) ∧
       (∀ σ : Equiv.Perm (Fin (r + 1)),
          permMatrix (R := R) σ * permMatrix σ⁻¹ = 1 ∧
          (∀ (X : Matrix (Fin (r + 1)) (Fin (r + 1)) R) (k : ℕ),
            Matrix.trace ((permMatrix σ * X * permMatrix σ⁻¹) ^ k) = Matrix.trace (X ^ k)) ∧
          (∀ (d : Fin (r + 1) → R) (k : ℕ),
            powerSum k (d ∘ σ) = powerSum k d ∧ elemSym k (d ∘ σ) = elemSym k d)) ∧
       (∀ (d : Fin (r + 1) → R) (k : ℕ),
          (k : R) * elemSym k d =
            ∑ m : Fin k, (-1 : R) ^ m.val *
              elemSym (k - 1 - m.val) d * powerSum (m.val + 1) d)) := by
  intro R _ r
  refine ⟨⟨simpleCoroot_eq_bracket, corootDual_simpleCoroot, corootDual_rootVec,
      rootDual_simpleCoroot, rootDual_rootVec, eq_chevalley_expansion, eq_coordMatrix⟩,
    ⟨fun X htr k => by
      rw [trace_pow_eq_closedWalk]
      conv_lhs => rw [eq_coordMatrix X htr]
      rfl,
     trace_conj_pow, trace_ad_pow⟩,
    ⟨trace_sq_formula, trace_cube_formula⟩,
    ⟨chevalley_restrict, weyl_invariance, newton_identity⟩⟩

end Proofs

end OMA.S_mo_185399

theorem OMA.solution : type_of% @OMA.S_mo_185399.main :=
  @OMA.S_mo_185399.main_proof
