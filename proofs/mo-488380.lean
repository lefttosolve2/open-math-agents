import OMAStatements.S_mo_488380

namespace OMA.S_mo_488380

open Finset Matrix Polynomial

noncomputable def DM {r : ℕ} (x : Fin r → ℤ) : Matrix (Fin r) (Fin r) ℤ :=
  Matrix.of fun a b => (descPochhammer ℤ (b : ℕ)).eval (x a)

def VV {r : ℕ} (x : Fin r → ℤ) : ℤ := ∏ i : Fin r, ∏ j ∈ Ioi i, (x j - x i)

lemma VV_eq_det {r : ℕ} (x : Fin r → ℤ) : VV x = (DM x).det := by
  rw [VV, ← Matrix.det_vandermonde,
    Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde x (fun b => descPochhammer ℤ (b:ℕ))
      (fun b => descPochhammer_natDegree _ _) (fun b => monic_descPochhammer _ _)]
  rfl

lemma VV_eq_zero {r : ℕ} (x : Fin r → ℤ) (a b : Fin r) (hab : a ≠ b) (h : x a = x b) :
    VV x = 0 := by
  rw [VV, ← Matrix.det_vandermonde, Matrix.det_vandermonde_eq_zero_iff]
  exact ⟨a, b, h, hab⟩

lemma jacobi {r : ℕ} (M : Matrix (Fin r) (Fin r) ℤ) (d : Fin r → ℤ) :
    ∑ i, (M.updateRow i (fun b => d b * M i b)).det = (∑ b, d b) * M.det := by
  simp only [Matrix.det_apply]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h : ∀ i, ∏ k, (M.updateRow i (fun b => d b * M i b)) (σ k) k
      = d (σ.symm i) * ∏ k, M (σ k) k := by
    intro i
    have : ∀ k, (M.updateRow i (fun b => d b * M i b)) (σ k) k
        = (if k = σ.symm i then d k else 1) * M (σ k) k := by
      intro k
      rw [updateRow_apply]
      by_cases hk : k = σ.symm i
      · subst hk; simp
      · have : σ k ≠ i := by
          intro h; apply hk; rw [← h]; simp
        simp [hk, this]
    simp only [this, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]
  simp only [h]
  have hs : ∑ i, d (σ.symm i) = ∑ b, d b := Equiv.sum_comp σ.symm d
  rw [← hs, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => (mul_smul_comm _ _ _).symm

lemma desc_shift (x : ℤ) (b : ℕ) :
    x * (descPochhammer ℤ b).eval (x - 1) = (descPochhammer ℤ b).eval x * x - b * (descPochhammer ℤ b).eval x := by
  have h1 := descPochhammer_succ_eval (S := ℤ) b x
  have h2 : (descPochhammer ℤ (b+1)).eval x = x * (descPochhammer ℤ b).eval (x - 1) := by
    rw [descPochhammer_succ_left]; simp
  rw [← h2, h1]; ring

lemma key {r : ℕ} (x : Fin r → ℤ) :
    ∑ i, x i * VV (Function.update x i (x i - 1)) = (∑ i, x i - ∑ i : Fin r, ((i : ℕ) : ℤ)) * VV x := by
  simp only [VV_eq_det]
  have hrow : ∀ i, DM (Function.update x i (x i - 1)) =
      (DM x).updateRow i (fun b => (descPochhammer ℤ (b : ℕ)).eval (x i - 1)) := by
    intro i; ext a b
    simp only [DM, updateRow_apply, Matrix.of_apply, Function.update_apply]
    split_ifs <;> simp_all
  have hterm : ∀ i, x i * (DM (Function.update x i (x i - 1))).det =
      x i * (DM x).det - ((DM x).updateRow i (fun b => ((b : ℕ) : ℤ) * DM x i b)).det := by
    intro i
    rw [hrow, ← det_updateRow_smul]
    have : (x i • fun b : Fin r => (descPochhammer ℤ (b : ℕ)).eval (x i - 1)) =
        (x i • DM x i) + ((-1 : ℤ) • fun b : Fin r => ((b : ℕ) : ℤ) * DM x i b) := by
      ext b; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, DM, Matrix.of_apply]
      rw [desc_shift]; ring
    rw [this, det_updateRow_add, det_updateRow_smul, det_updateRow_smul, updateRow_eq_self]
    ring
  simp only [hterm, Finset.sum_sub_distrib, jacobi]
  rw [sub_mul]; congr 1; rw [Finset.sum_mul]

section A
variable {r : ℕ}

def AR {w : Fin r → ℕ} (a b : Cell w) : Prop :=
  (a.1 = b.1 ∧ a.2.val < b.2.val) ∨ (b.1 < a.1 ∧ a.2.val = b.2.val)

lemma tC_eq (p : Fin r → ℕ) : tableauCount p =
    Nat.card {e : Cell p ≃ Fin (∑ i, p i) // ∀ a b, AR a b → e a < e b} := by
  unfold tableauCount
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro T
  constructor
  · rintro ⟨h1, h2⟩ a b (⟨hab, hlt⟩ | ⟨hab, heq⟩)
    · exact h1 a b hab hlt
    · exact h2 b a hab heq.symm
  · intro h
    exact ⟨fun a b hab hlt => h a b (Or.inl ⟨hab, hlt⟩),
      fun a b hab heq => h b a (Or.inr ⟨hab, heq.symm⟩)⟩

lemma tC_eq' (p : Fin r → ℕ) (N : ℕ) (h : ∑ i, p i = N) : tableauCount p =
    Nat.card {e : Cell p ≃ Fin N // ∀ a b, AR a b → e a < e b} := by
  subst h; exact tC_eq p

end A

lemma card_transport {α β : Type*} (R : α → α → Prop) (S : β → β → Prop) (φ : α ≃ β)
    (h : ∀ a b, R a b ↔ S (φ a) (φ b)) (n : ℕ) :
    Nat.card {e : α ≃ Fin n // ∀ a b, R a b → e a < e b} =
    Nat.card {e : β ≃ Fin n // ∀ a b, S a b → e a < e b} := by
  apply Nat.card_congr
  exact {
    toFun := fun e => ⟨φ.symm.trans e.1, fun a b hab => by
      have := e.2 (φ.symm a) (φ.symm b) (by rw [h]; simpa using hab)
      simpa using this⟩
    invFun := fun e => ⟨φ.trans e.1, fun a b hab => e.2 _ _ ((h a b).1 hab)⟩
    left_inv := fun e => by ext x; simp
    right_inv := fun e => by ext x; simp }

lemma card_fiber {α : Type*} [DecidableEq α] (R : α → α → Prop) (n : ℕ) (m : α)
    (hm : ∀ b, ¬ R m b) :
    Nat.card {x : {e : α ≃ Fin (n+1) // ∀ a b, R a b → e a < e b} //
      x.1.symm (Fin.last n) = m} =
    Nat.card {e : {a // a ≠ m} ≃ Fin n // ∀ a b : {a // a ≠ m}, R a.1 b.1 → e a < e b} := by
  apply Nat.card_congr
  have hne : ∀ (e : α ≃ Fin (n+1)), e.symm (Fin.last n) = m → ∀ a : α, a ≠ m →
      e a ≠ Fin.last n := by
    intro e hx a ha h; apply ha; rw [← hx, ← h]; simp
  refine
    { toFun := fun x => ⟨
        { toFun := fun a => (x.1.1 a.1).castPred (hne x.1.1 x.2 a.1 a.2)
          invFun := fun k => ⟨x.1.1.symm k.castSucc, fun h =>
            (Fin.castSucc_lt_last k).ne (x.1.1.symm.injective (h.trans x.2.symm))⟩
          left_inv := fun a => by ext; simp
          right_inv := fun k => by simp }, fun a b hab => by
            simp only [Equiv.coe_fn_mk]
            exact Fin.castPred_lt_castPred_iff.mpr (x.1.2 _ _ hab)⟩
      invFun := fun e => ⟨⟨
        { toFun := fun a => if h : a = m then Fin.last n else (e.1 ⟨a, h⟩).castSucc
          invFun := fun k => if h : k = Fin.last n then m else (e.1.symm (k.castPred h)).1
          left_inv := fun a => by
            by_cases h : a = m
            · simp [h]
            · simp [h, (Fin.castSucc_lt_last _).ne]
          right_inv := fun k => by
            by_cases h : k = Fin.last n
            · simp [h]
            · have h2 := (e.1.symm (k.castPred h)).2
              simp [h, h2] }, fun a b hab => by
            simp only [Equiv.coe_fn_mk]
            by_cases ha : a = m
            · exact absurd (ha ▸ hab) (hm b)
            by_cases hb : b = m
            · simp only [ha, hb, dif_neg, dif_pos, not_false_eq_true]
              exact Fin.castSucc_lt_last _
            · simp only [ha, hb, dif_neg, not_false_eq_true]
              exact Fin.castSucc_lt_castSucc_iff.mpr (e.2 ⟨a, ha⟩ ⟨b, hb⟩ hab)⟩, by
            simp⟩
      left_inv := fun x => by
        apply Subtype.ext; apply Subtype.ext; ext a
        simp only [Equiv.coe_fn_mk]
        by_cases h : a = m
        · subst h
          have := x.2
          rw [Equiv.symm_apply_eq] at this
          simp [← this]
        · simp [h]
      right_inv := fun e => by
        apply Subtype.ext; ext a
        simp [a.2] }

open Classical in
lemma card_remove {α : Type*} [Fintype α] (R : α → α → Prop) (n : ℕ) :
    Nat.card {e : α ≃ Fin (n+1) // ∀ a b, R a b → e a < e b} =
    ∑ m : α, if (∀ b, ¬ R m b) then
      Nat.card {e : {a // a ≠ m} ≃ Fin n // ∀ a b : {a // a ≠ m}, R a.1 b.1 → e a < e b}
      else 0 := by
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv
    (fun x : {e : α ≃ Fin (n+1) // ∀ a b, R a b → e a < e b} => x.1.symm (Fin.last n))),
    Nat.card_sigma]
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs with hm
  · exact card_fiber R n m hm
  · simp only [not_forall, not_not] at hm
    obtain ⟨b, hb⟩ := hm
    rw [Nat.card_eq_zero]
    left
    refine ⟨fun x => ?_⟩
    have h1 := x.1.2 m b hb
    have h2 : x.1.1 m = Fin.last n := by
      have := x.2; rw [Equiv.symm_apply_eq] at this; exact this.symm
    rw [h2] at h1
    exact not_lt.mpr (Fin.le_last _) h1

section C
variable {r : ℕ}

lemma upd_le (p : Fin r → ℕ) (i j : Fin r) : Function.update p i (p i - 1) j ≤ p j := by
  rw [Function.update_apply]; split_ifs with h
  · subst h; omega
  · exact le_rfl

lemma upd_lt (p : Fin r → ℕ) (i : Fin r) (hi : 0 < p i) (a : Cell p)
    (ha : a ≠ ⟨i, ⟨p i - 1, by omega⟩⟩) : a.2.val < Function.update p i (p i - 1) a.1 := by
  obtain ⟨j, l⟩ := a
  have hl := l.2
  by_cases hj : j = i
  · subst hj
    have : l.val ≠ p j - 1 := fun h => ha (Sigma.ext rfl (heq_of_eq (Fin.ext h)))
    simp only [Function.update_self]
    omega
  · simp only [Function.update_of_ne hj]; exact hl

def remEquiv (p : Fin r → ℕ) (i : Fin r) (hi : 0 < p i) :
    {a : Cell p // a ≠ ⟨i, ⟨p i - 1, by omega⟩⟩} ≃ Cell (Function.update p i (p i - 1)) where
  toFun a := ⟨a.1.1, ⟨a.1.2.val, upd_lt p i hi a.1 a.2⟩⟩
  invFun b := ⟨⟨b.1, ⟨b.2.val, lt_of_lt_of_le b.2.2 (upd_le p i b.1)⟩⟩, fun h => by
    have h1 := congrArg (fun s : Cell p => s.1) h
    have h2 := congrArg (fun s : Cell p => s.2.val) h
    simp only at h1 h2
    have h3 : b.2.val < Function.update p i (p i - 1) b.1 := b.2.2
    have h4 : Function.update p i (p i - 1) b.1 = p i - 1 := by rw [h1]; simp
    omega⟩
  left_inv a := rfl
  right_inv b := rfl

lemma tC_zero (p : Fin r → ℕ) (h : ∑ i, p i = 0) : tableauCount p = 1 := by
  rw [tC_eq' p 0 h]
  have hp : ∀ i, p i = 0 := fun i => Finset.sum_eq_zero_iff.mp h i (Finset.mem_univ _)
  have : IsEmpty (Cell p) := ⟨fun a => by have h1 := a.2.2; have h2 := hp a.1; omega⟩
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun x y => Subtype.ext (Equiv.ext fun a => isEmptyElim a)⟩,
    ⟨⟨Equiv.equivOfIsEmpty _ _, fun a => isEmptyElim a⟩⟩⟩

open Classical in
lemma tC_rec (p : Fin r → ℕ) (n : ℕ) (hn : ∑ i, p i = n + 1) :
    tableauCount p = ∑ i, if (0 < p i ∧ ∀ j, j < i → p j < p i) then
      tableauCount (Function.update p i (p i - 1)) else 0 := by
  rw [tC_eq' p (n+1) hn, card_remove, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : 0 < p i
  · rw [Fintype.sum_eq_single (⟨p i - 1, by omega⟩ : Fin (p i))]
    · have hmax : (∀ b : Cell p, ¬ AR (⟨i, ⟨p i - 1, by omega⟩⟩ : Cell p) b) ↔
          (∀ j, j < i → p j < p i) := by
        constructor
        · intro h j hj
          by_contra hc
          exact h ⟨j, ⟨p i - 1, by omega⟩⟩ (Or.inr ⟨hj, rfl⟩)
        · rintro h ⟨j, l⟩ (⟨hj, hl⟩ | ⟨hj, hl⟩)
          · simp only at hj hl; subst hj; have := l.2; omega
          · simp only at hj hl; have := h j hj; have := l.2; omega
      have hsum : ∑ j, Function.update p i (p i - 1) j = n := by
        rw [Finset.sum_update_of_mem (Finset.mem_univ _)]
        have := Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ i) p
        omega
      by_cases hc : ∀ j, j < i → p j < p i
      · rw [if_pos (hmax.2 hc), if_pos ⟨hi, hc⟩, tC_eq' _ n hsum]
        exact card_transport (fun a b : {a : Cell p // a ≠ ⟨i, ⟨p i - 1, by omega⟩⟩} => AR a.1 b.1) AR
          (remEquiv p i hi) (fun a b => Iff.rfl) n
      · rw [if_neg (fun h => hc (hmax.1 h)), if_neg (fun h => hc h.2)]
    · intro k hk
      rw [if_neg]
      intro h
      have : k.val ≠ p i - 1 := fun e => hk (Fin.ext e)
      have := k.2
      exact h ⟨i, ⟨k.val + 1, by omega⟩⟩ (Or.inl ⟨rfl, by simp⟩)
  · have h0 : p i = 0 := by omega
    have : IsEmpty (Fin (p i)) := ⟨fun k => by have := k.2; omega⟩
    simp [hi]

end C

section D
variable {r : ℕ}

lemma valid_upd (w p : Fin r → ℕ) (hv : ValidPrefix w p) (i : Fin r) (hi : 0 < p i) :
    ValidPrefix w (Function.update p i (p i - 1)) ↔ ∀ j, j < i → p j < p i := by
  obtain ⟨h1, h2⟩ := hv
  constructor
  · rintro ⟨_, h4⟩ j hj
    have h5 := h4 j i hj
    rw [Function.update_of_ne (ne_of_lt hj), Function.update_self] at h5
    have h6 := h1 i
    omega
  · intro h
    refine ⟨fun a => le_trans (upd_le p i a) (h1 a), fun a b hab => ?_⟩
    by_cases hb : b = i
    · subst hb
      rw [Function.update_self, Function.update_of_ne (ne_of_lt hab)]
      have := h a hab
      omega
    · rw [Function.update_of_ne hb]
      by_cases ha : a = i
      · subst ha; rw [Function.update_self]; have := h2 a b hab; omega
      · rw [Function.update_of_ne ha]; exact h2 a b hab

lemma sum_upd (p : Fin r → ℕ) (i : Fin r) :
    ∑ j, Function.update p i (p i - 1) j + 1 - (if 0 < p i then 0 else 1) = ∑ j, p j := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ _)]
  have := Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ i) p
  split_ifs <;> omega

open Classical in
lemma pw_eq (w : Fin r → ℕ) : ∀ k (p : Fin r → ℕ), ∑ i, p i = k →
    prefixWays w k p = if ValidPrefix w p then tableauCount p else 0 := by
  intro k
  induction k with
  | zero =>
    intro p hp
    have hp0 : p = 0 := funext fun i => Finset.sum_eq_zero_iff.mp hp i (Finset.mem_univ _)
    have hv : ValidPrefix w p := ⟨fun i => by simp [hp0], fun i j _ => by simp [hp0]⟩
    rw [if_pos hv, tC_zero _ hp]
    simp [prefixWays, hp0]
  | succ n ih =>
    intro p hp
    rw [prefixWays]
    by_cases hv : ValidPrefix w p
    · rw [if_pos hv, if_pos hv, tC_rec p n hp]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : 0 < p i
      · have hsum : ∑ j, Function.update p i (p i - 1) j = n := by
          have := sum_upd p i; rw [if_pos hi] at this; omega
        rw [if_pos hi, ih _ hsum]
        by_cases hc : ∀ j, j < i → p j < p i
        · rw [if_pos ((valid_upd w p hv i hi).2 hc), if_pos ⟨hi, hc⟩]
        · rw [if_neg (fun h => hc ((valid_upd w p hv i hi).1 h)), if_neg (fun h => hc h.2)]
      · rw [if_neg hi, if_neg (fun h => hi h.1)]
    · rw [if_neg hv, if_neg hv]

lemma VV_id : VV (fun i : Fin r => (((i : ℕ)) : ℤ)) = ∏ i : Fin r, (((i : ℕ).factorial : ℕ) : ℤ) := by
  cases r with
  | zero => simp [VV]
  | succ m =>
    rw [VV, ← Matrix.det_vandermonde]
    have := Matrix.det_vandermonde_id_eq_superFactorial (R := ℤ) m
    rw [this, Fin.prod_univ_eq_prod_range (fun i => (((i).factorial : ℕ) : ℤ)) (m+1),
      ← Nat.prod_range_succ_factorial]
    push_cast; rfl

end D

section E
variable {r : ℕ}

lemma term_zero (p : Fin r → ℕ) (hm : Monotone p) (i : Fin r)
    (hc : ¬ (0 < p i ∧ ∀ j, j < i → p j < p i)) :
    ((p i : ℤ) + (i : ℕ)) * VV (Function.update (fun a => (p a : ℤ) + (a : ℕ)) i
      ((p i : ℤ) + (i : ℕ) - 1)) = 0 := by
  by_cases hi0 : (i : ℕ) = 0
  · have : p i = 0 := by
      by_contra h
      exact hc ⟨by omega, fun j hj => absurd hj (by
        have : (j : ℕ) < i := hj; omega)⟩
    rw [this, hi0]; simp
  · set i' : Fin r := ⟨(i : ℕ) - 1, by omega⟩ with hi'
    have hlt : i' < i := by
      show (i : ℕ) - 1 < i; omega
    have hle : p i' ≤ p i := hm hlt.le
    have heq : p i' = p i := by
      by_contra hne
      apply hc
      refine ⟨by omega, fun j hj => ?_⟩
      have : j ≤ i' := by
        show (j : ℕ) ≤ (i : ℕ) - 1
        have : (j : ℕ) < i := hj; omega
      have := hm this
      omega
    rw [VV_eq_zero _ i' i hlt.ne, mul_zero]
    rw [Function.update_of_ne hlt.ne, Function.update_self, heq]
    simp only [hi']
    push_cast [Nat.cast_sub (show 1 ≤ (i : ℕ) by omega)]
    ring

lemma formula : ∀ n (p : Fin r → ℕ), Monotone p → ∑ i, p i = n →
    (tableauCount p : ℤ) * ∏ i, (((p i + i : ℕ).factorial : ℕ) : ℤ) =
      (n.factorial : ℤ) * VV (fun i => ((p i : ℤ) + (i : ℕ))) := by
  intro n
  induction n with
  | zero =>
    intro p hm hp
    have hp0 : ∀ i, p i = 0 := fun i => Finset.sum_eq_zero_iff.mp hp i (Finset.mem_univ _)
    rw [tC_zero p hp]
    simp only [hp0, zero_add, Nat.cast_zero]
    rw [VV_id]; simp
  | succ n ih =>
    intro p hm hp
    rw [tC_rec p n hp]
    push_cast
    rw [Finset.sum_mul]
    have hkey := key (fun i => (p i : ℤ) + (i : ℕ))
    have hsumL : ∑ i, ((p i : ℤ) + (i : ℕ)) - ∑ i : Fin r, ((i : ℕ) : ℤ) = (n + 1 : ℤ) := by
      rw [Finset.sum_add_distrib]
      have : (∑ i, (p i : ℤ)) = ((n + 1 : ℕ) : ℤ) := by rw [← hp]; push_cast; rfl
      rw [this]; push_cast; ring
    calc _ = ∑ i, (n.factorial : ℤ) * (((p i : ℤ) + (i : ℕ)) * VV (Function.update
          (fun a => (p a : ℤ) + (a : ℕ)) i ((p i : ℤ) + (i : ℕ) - 1))) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hc : 0 < p i ∧ ∀ j, j < i → p j < p i
          · rw [if_pos hc]
            obtain ⟨hi, hc⟩ := hc
            set p' := Function.update p i (p i - 1) with hp'
            have hm' : Monotone p' := by
              intro a b hab
              simp only [hp', Function.update_apply]
              split_ifs with h1 h2 h2
              · omega
              · subst h1; have := hm hab; omega
              · subst h2
                rcases lt_or_eq_of_le hab with h | h
                · have := hc a h; omega
                · exact absurd h h1
              · exact hm hab
            have hsum : ∑ j, p' j = n := by
              have := sum_upd p i; rw [if_pos hi, ← hp'] at this; omega
            have hih := ih p' hm' hsum
            have hL : (fun a => (p' a : ℤ) + (a : ℕ)) = Function.update
                (fun a => (p a : ℤ) + (a : ℕ)) i ((p i : ℤ) + (i : ℕ) - 1) := by
              funext a
              simp only [hp', Function.update_apply]
              split_ifs with h
              · subst h; push_cast [Nat.cast_sub (show 1 ≤ p a by omega)]; ring
              · rfl
            rw [hL] at hih
            have hF : ∏ a, (((p a + a : ℕ).factorial : ℕ) : ℤ) =
                ((p i : ℤ) + (i : ℕ)) * ∏ a, (((p' a + a : ℕ).factorial : ℕ) : ℤ) := by
              rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ i),
                Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ i)
                  (fun a => (((p' a + a : ℕ).factorial : ℕ) : ℤ))]
              have hrest : ∏ a ∈ Finset.univ \ {i}, (((p a + a : ℕ).factorial : ℕ) : ℤ) =
                  ∏ a ∈ Finset.univ \ {i}, (((p' a + a : ℕ).factorial : ℕ) : ℤ) := by
                refine Finset.prod_congr rfl fun a ha => ?_
                have : a ≠ i := by simpa using ha
                simp [hp', Function.update_of_ne this]
              rw [hrest]
              have h3 : p i + (i : ℕ) = (p' i + i) + 1 := by
                simp only [hp', Function.update_self]; omega
              rw [h3, Nat.factorial_succ]
              have h4 : ((p' i + (i : ℕ) + 1 : ℕ) : ℤ) = (p i : ℤ) + (i : ℕ) := by
                rw [← h3]; push_cast; ring
              push_cast at h4 ⊢
              rw [h4]; ring
            rw [hF]; linear_combination ((p i : ℤ) + (i : ℕ)) * hih
          · rw [if_neg hc, zero_mul, term_zero p hm i hc, mul_zero]
      _ = (n.factorial : ℤ) * ((n + 1 : ℤ) * VV (fun i => (p i : ℤ) + (i : ℕ))) := by
          rw [← Finset.mul_sum, hkey, hsumL]
      _ = _ := by push_cast [Nat.factorial_succ]; ring

lemma hook_aux (m c : ℕ) :
    (∏ j : Fin c, (m + c - (j : ℕ))) * m.factorial = (c + m).factorial := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Fin.prod_univ_succ]
    have : ∀ j : Fin c, m + (c + 1) - ((j.succ : Fin (c+1)) : ℕ) = m + c - (j : ℕ) := by
      intro j; simp only [Fin.val_succ]; omega
    simp only [this, Fin.val_zero]
    rw [mul_assoc, ih, show c + 1 + m = (c + m) + 1 by omega, Nat.factorial_succ]
    congr 1; omega

lemma hook (r c : ℕ) :
    (∏ i : Fin r, ∏ j : Fin c, (r + c - ((i : ℕ) + j + 1))) * ∏ i : Fin r, (i : ℕ).factorial =
      ∏ i : Fin r, (c + i).factorial := by
  rw [← Equiv.prod_comp Fin.revPerm (fun i : Fin r => (i : ℕ).factorial),
    ← Equiv.prod_comp Fin.revPerm (fun i : Fin r => (c + i).factorial), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Fin.revPerm_apply, Fin.val_rev]
  have hi := i.2
  have : ∀ j : Fin c, r + c - ((i : ℕ) + j + 1) = (r - (i + 1)) + c - j := by
    intro j; omega
  simp only [this]
  exact hook_aux _ _

end E

end OMA.S_mo_488380

theorem OMA.solution : type_of% @OMA.S_mo_488380.main := by
  open OMA.S_mo_488380 in
  classical
  refine ⟨fun r w _ => ?_, fun r c => ?_⟩
  · rw [pw_eq w _ w rfl, if_pos ⟨fun i => le_rfl, fun i j _ => min_le_right _ _⟩]
  · have hf := formula (r * c) (fun _ : Fin r => c) monotone_const (by simp)
    have hV : VV (fun i : Fin r => ((c : ℤ) + ((i : ℕ) : ℤ))) =
        VV (fun i : Fin r => (((i : ℕ)) : ℤ)) := by
      unfold VV; simp
    rw [hV, VV_id] at hf
    have hf' : tableauCount (fun _ : Fin r => c) * ∏ i : Fin r, (c + (i : ℕ)).factorial =
        (r * c).factorial * ∏ i : Fin r, (i : ℕ).factorial := by exact_mod_cast hf
    have hh := hook r c
    have hpos : 0 < ∏ i : Fin r, (i : ℕ).factorial :=
      Finset.prod_pos fun i _ => Nat.factorial_pos _
    apply Nat.eq_of_mul_eq_mul_right hpos
    rw [mul_assoc, hh, hf']
