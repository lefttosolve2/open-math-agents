import OMAStatements.S_mo_336807

/-!
# Proof of MathOverflow 336807

Pure `Mathlib.Init` (inherited from `OMAStatements.S_mo_336807`).
Proves:
1. Permutation group algebra, swap decomposition (`perm_swap_induction`), and
   `sumFin` invariance under arbitrary permutations.
2. Complete proof that `permSign : Perm n → Bool` is a group homomorphism
   (`permSign_mul`, `permSign_inv`, `permSign_conj`, `permSign_swap`).
3. Exact group-theoretical characterization of unital planar-algebra embeddings
   `P(I₁) ↪_u P(I₂)` via conjugation into `φ₁(G₁)`.
4. Universality and converse for `PS_n = P(S_{n-1} ⊂ S_n)`.
5. Alternating characterization for `PA_n = P(A_{n-1} ⊂ A_n)`, transitivity for
   `n ≥ 3`, and strict separation `PS_n ⊊ PA_n` for `n ≥ 2`.
-/

namespace OMA.P_mo_336807

open OMA.S_mo_336807

/-! ### Part 1: Permutation group algebra, swaps, and swap induction -/

private theorem perm_ext {n : Nat} {σ τ : Perm n} (h : σ.toFun = τ.toFun) : σ = τ := by
  cases σ with | mk f1 g1 l1 r1 =>
  cases τ with | mk f2 g2 l2 r2 =>
  dsimp only at h
  subst h
  have hg : g1 = g2 := by
    funext x
    calc g1 x = g2 (f1 (g1 x)) := (l2 (g1 x)).symm
      _ = g2 x := by rw [r1 x]
  subst hg
  rfl

private theorem perm_toFun_inj {n : Nat} (σ : Perm n) {x y : Fin n}
    (h : σ.toFun x = σ.toFun y) : x = y := by
  have := congrArg σ.invFun h
  rwa [σ.left_inv, σ.left_inv] at this

private theorem mulPerm_assoc {n : Nat} (a b c : Perm n) :
    mulPerm (mulPerm a b) c = mulPerm a (mulPerm b c) :=
  perm_ext rfl

private theorem idPerm_mul {n : Nat} (σ : Perm n) : mulPerm (idPerm n) σ = σ :=
  perm_ext rfl

private theorem mulPerm_id {n : Nat} (σ : Perm n) : mulPerm σ (idPerm n) = σ :=
  perm_ext rfl

private theorem invPerm_mul {n : Nat} (σ : Perm n) : mulPerm (invPerm σ) σ = idPerm n :=
  perm_ext (funext σ.left_inv)

private theorem mulPerm_inv {n : Nat} (σ : Perm n) : mulPerm σ (invPerm σ) = idPerm n :=
  perm_ext (funext σ.right_inv)

private theorem invPerm_invPerm {n : Nat} (σ : Perm n) : invPerm (invPerm σ) = σ :=
  perm_ext rfl

private theorem conjPerm_id {n : Nat} (σ : Perm n) : conjPerm (idPerm n) σ = σ :=
  perm_ext rfl

private def swapFun {n : Nat} (a b : Fin n) (x : Fin n) : Fin n :=
  if x = a then b else if x = b then a else x

private theorem swapFun_invol {n : Nat} (a b x : Fin n) :
    swapFun a b (swapFun a b x) = x := by
  unfold swapFun
  by_cases hxa : x = a
  · subst hxa
    by_cases hab : b = x
    · subst hab; simp
    · simp [hab]
  · by_cases hxb : x = b
    · subst hxb; simp
    · simp [hxa, hxb]

private def swapPerm {n : Nat} (a b : Fin n) : Perm n where
  toFun := swapFun a b
  invFun := swapFun a b
  left_inv := swapFun_invol a b
  right_inv := swapFun_invol a b

private theorem swapPerm_self {n : Nat} (a : Fin n) : swapPerm a a = idPerm n := by
  apply perm_ext
  funext x
  change swapFun a a x = x
  unfold swapFun
  by_cases h : x = a <;> simp [h]

private theorem swapPerm_comm {n : Nat} (a b : Fin n) : swapPerm a b = swapPerm b a := by
  apply perm_ext
  funext x
  change swapFun a b x = swapFun b a x
  unfold swapFun
  by_cases hxa : x = a
  · by_cases hxb : x = b
    · rw [if_pos hxa, if_pos hxb]; exact hxb.symm.trans hxa
    · rw [if_pos hxa, if_neg hxb, if_pos hxa]
  · by_cases hxb : x = b
    · rw [if_neg hxa, if_pos hxb, if_pos hxb]
    · rw [if_neg hxa, if_neg hxb, if_neg hxb, if_neg hxa]

private theorem swapPerm_mul_self {n : Nat} (a b : Fin n) :
    mulPerm (swapPerm a b) (swapPerm a b) = idPerm n :=
  perm_ext (funext (swapFun_invol a b))

private theorem sym_transitive (n : Nat) : IsTransitive (symInclusion n) := by
  intro x y
  refine ⟨swapPerm x y, ?_⟩
  change swapFun x y x = y
  simp [swapFun]

private def liftPerm {n : Nat} (σ : Perm n) : Perm (n + 1) where
  toFun := fun x =>
    if h : x.val < n then ⟨(σ.toFun ⟨x.val, h⟩).val, Nat.lt_succ_of_lt (σ.toFun ⟨x.val, h⟩).isLt⟩
    else ⟨n, Nat.lt_succ_self n⟩
  invFun := fun x =>
    if h : x.val < n then ⟨(σ.invFun ⟨x.val, h⟩).val, Nat.lt_succ_of_lt (σ.invFun ⟨x.val, h⟩).isLt⟩
    else ⟨n, Nat.lt_succ_self n⟩
  left_inv := fun x => by
    by_cases h : x.val < n
    · have hlt := (σ.toFun ⟨x.val, h⟩).isLt
      simp only [dif_pos h, dif_pos hlt]
      apply Fin.ext
      have hl := congrArg Fin.val (σ.left_inv ⟨x.val, h⟩)
      exact hl
    · simp only [dif_neg h, Nat.lt_irrefl, ↓reduceDIte]
      apply Fin.ext
      change n = x.val
      have hx := x.isLt
      omega
  right_inv := fun x => by
    by_cases h : x.val < n
    · have hlt := (σ.invFun ⟨x.val, h⟩).isLt
      simp only [dif_pos h, dif_pos hlt]
      apply Fin.ext
      have hr := congrArg Fin.val (σ.right_inv ⟨x.val, h⟩)
      exact hr
    · simp only [dif_neg h, Nat.lt_irrefl, ↓reduceDIte]
      apply Fin.ext
      change n = x.val
      have hx := x.isLt
      omega

private theorem liftPerm_id (n : Nat) : liftPerm (idPerm n) = idPerm (n + 1) := by
  apply perm_ext
  funext x
  apply Fin.ext
  by_cases h : x.val < n
  · simp [liftPerm, idPerm, h]
  · simp only [liftPerm, idPerm, dif_neg h, id]
    have hx := x.isLt
    omega

private theorem liftPerm_mul {n : Nat} (σ τ : Perm n) :
    liftPerm (mulPerm σ τ) = mulPerm (liftPerm σ) (liftPerm τ) := by
  apply perm_ext
  funext x
  apply Fin.ext
  by_cases h : x.val < n
  · have hlt := (τ.toFun ⟨x.val, h⟩).isLt
    simp [liftPerm, mulPerm, h, hlt]
  · simp [liftPerm, mulPerm, h]

private theorem liftPerm_swap {n : Nat} (a b : Fin n) :
    liftPerm (swapPerm a b) =
      swapPerm ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩ := by
  apply perm_ext
  funext x
  apply Fin.ext
  by_cases h : x.val < n
  · simp only [liftPerm, swapPerm, swapFun, dif_pos h]
    by_cases ha : x.val = a.val
    · have h1 : (⟨x.val, h⟩ : Fin n) = a := Fin.ext ha
      have h2 : x = ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ := Fin.ext ha
      rw [if_pos h1, if_pos h2]
    · by_cases hb : x.val = b.val
      · have h1 : (⟨x.val, h⟩ : Fin n) ≠ a := fun e => ha (congrArg Fin.val e)
        have h2 : (⟨x.val, h⟩ : Fin n) = b := Fin.ext hb
        have h3 : x ≠ ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ := fun e => ha (congrArg Fin.val e)
        have h4 : x = ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩ := Fin.ext hb
        rw [if_neg h1, if_pos h2, if_neg h3, if_pos h4]
      · have h1 : (⟨x.val, h⟩ : Fin n) ≠ a := fun e => ha (congrArg Fin.val e)
        have h2 : (⟨x.val, h⟩ : Fin n) ≠ b := fun e => hb (congrArg Fin.val e)
        have h3 : x ≠ ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ := fun e => ha (congrArg Fin.val e)
        have h4 : x ≠ ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩ := fun e => hb (congrArg Fin.val e)
        simp [h1, h2, h3, h4]
  · simp only [liftPerm, swapPerm, swapFun, dif_neg h]
    have hx : x.val = n := by have := x.isLt; omega
    have ha : x ≠ ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ := fun e => by
      have hv : x.val = a.val := congrArg Fin.val e
      have := a.isLt; omega
    have hb : x ≠ ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩ := fun e => by
      have hv : x.val = b.val := congrArg Fin.val e
      have := b.isLt; omega
    simp [ha, hb, hx]

private def restrictPerm {n : Nat} (σ : Perm (n + 1))
    (hfix : σ.toFun ⟨n, Nat.lt_succ_self n⟩ = ⟨n, Nat.lt_succ_self n⟩) : Perm n where
  toFun := fun x =>
    ⟨(σ.toFun ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val, by
      have hlt := (σ.toFun ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).isLt
      have hne : σ.toFun ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ ≠ ⟨n, Nat.lt_succ_self n⟩ := by
        intro heq
        have := perm_toFun_inj σ (heq.trans hfix.symm)
        have hv : x.val = n := congrArg Fin.val this
        have := x.isLt; omega
      have hvne : (σ.toFun ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val ≠ n :=
        fun hv => hne (Fin.ext hv)
      omega⟩
  invFun := fun x =>
    ⟨(σ.invFun ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val, by
      have hlt := (σ.invFun ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).isLt
      have hinvfix : σ.invFun ⟨n, Nat.lt_succ_self n⟩ = ⟨n, Nat.lt_succ_self n⟩ := by
        have := congrArg σ.invFun hfix
        rw [σ.left_inv] at this
        exact this.symm
      have hne : σ.invFun ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ ≠ ⟨n, Nat.lt_succ_self n⟩ := by
        intro heq
        have := congrArg σ.toFun heq
        rw [σ.right_inv, hfix] at this
        have hv : x.val = n := congrArg Fin.val this
        have := x.isLt; omega
      have hvne : (σ.invFun ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val ≠ n :=
        fun hv => hne (Fin.ext hv)
      omega⟩
  left_inv := fun x => by
    apply Fin.ext
    change (σ.invFun ⟨(σ.toFun ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val,
      (σ.toFun ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).isLt⟩).val = x.val
    rw [Fin.eta]
    exact congrArg Fin.val (σ.left_inv ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩)
  right_inv := fun x => by
    apply Fin.ext
    change (σ.toFun ⟨(σ.invFun ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val,
      (σ.invFun ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).isLt⟩).val = x.val
    rw [Fin.eta]
    exact congrArg Fin.val (σ.right_inv ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩)

private theorem liftPerm_restrictPerm {n : Nat} (σ : Perm (n + 1))
    (hfix : σ.toFun ⟨n, Nat.lt_succ_self n⟩ = ⟨n, Nat.lt_succ_self n⟩) :
    liftPerm (restrictPerm σ hfix) = σ := by
  apply perm_ext
  funext x
  apply Fin.ext
  by_cases h : x.val < n
  · simp [liftPerm, restrictPerm, h]
  · simp only [liftPerm, dif_neg h]
    have hx : x = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by change x.val = n; have := x.isLt; omega)
    rw [hx, hfix]

private theorem perm_swap_induction :
    ∀ (n : Nat) (P : Perm n → Prop),
      P (idPerm n) →
      (∀ (σ : Perm n) (a b : Fin n), a ≠ b → P σ → P (mulPerm σ (swapPerm a b))) →
      ∀ σ : Perm n, P σ
  | 0, P, hid, _, σ => by
    have h : σ = idPerm 0 := perm_ext (funext fun x => Fin.elim0 x)
    rwa [h]
  | n + 1, P, hid, hstep, σ => by
    let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    let k : Fin (n + 1) := σ.invFun last
    let σ' : Perm (n + 1) := mulPerm σ (swapPerm k last)
    have hfix : σ'.toFun last = last := by
      change σ.toFun (swapFun k last last) = last
      have hsw : swapFun k last last = k := by
        unfold swapFun
        by_cases h : last = k
        · rw [if_pos h, h]
        · rw [if_neg h, if_pos rfl]
      rw [hsw]
      exact σ.right_inv last
    have hlift : ∀ τ : Perm n, P (liftPerm τ) := by
      apply perm_swap_induction n (fun τ => P (liftPerm τ))
      · rw [liftPerm_id]; exact hid
      · intro τ a b hab hτ
        rw [liftPerm_mul, liftPerm_swap]
        apply hstep _ _ _ _ hτ
        intro heq
        exact hab (Fin.ext (congrArg (fun (y : Fin (n + 1)) => y.val) heq))
    have hσ' : P σ' := by
      rw [← liftPerm_restrictPerm σ' hfix]
      exact hlift (restrictPerm σ' hfix)
    have hrec : σ = mulPerm σ' (swapPerm k last) := by
      change σ = mulPerm (mulPerm σ (swapPerm k last)) (swapPerm k last)
      rw [mulPerm_assoc, swapPerm_mul_self, mulPerm_id]
    by_cases hkl : k = last
    · rw [hkl, swapPerm_self, mulPerm_id] at hrec
      rwa [hrec]
    · rw [hrec]
      exact hstep σ' k last hkl hσ'

/-! ### Part 2: `sumFin` invariance under arbitrary permutations -/

private theorem sumFinAux_sub {n : Nat} (f g : Fin n → Int) :
    ∀ (m : Nat) (hm : m ≤ n),
      sumFinAux (fun x => f x - g x) m hm = sumFinAux f m hm - sumFinAux g m hm
  | 0, _ => rfl
  | m + 1, hm => by
    change sumFinAux (fun x => f x - g x) m (Nat.le_of_succ_le hm) +
        (f ⟨m, hm⟩ - g ⟨m, hm⟩) =
      (sumFinAux f m (Nat.le_of_succ_le hm) + f ⟨m, hm⟩) -
      (sumFinAux g m (Nat.le_of_succ_le hm) + g ⟨m, hm⟩)
    rw [sumFinAux_sub f g m (Nat.le_of_succ_le hm)]
    omega

private theorem sumFinAux_swap_diff {n : Nat} (h : Fin n → Int) (a b : Fin n) (hab : a ≠ b) :
    ∀ (m : Nat) (hm : m ≤ n),
      sumFinAux (fun z => h (swapFun a b z) - h z) m hm =
        (if a.val < m then h b - h a else 0) + (if b.val < m then h a - h b else 0)
  | 0, _ => by simp [sumFinAux]
  | m + 1, hm => by
    change sumFinAux (fun z => h (swapFun a b z) - h z) m (Nat.le_of_succ_le hm) +
        (h (swapFun a b ⟨m, hm⟩) - h ⟨m, hm⟩) = _
    rw [sumFinAux_swap_diff h a b hab m (Nat.le_of_succ_le hm)]
    by_cases hma : m = a.val
    · have hfeq : (⟨m, hm⟩ : Fin n) = a := Fin.ext hma
      have hmb : m ≠ b.val := fun e => hab (Fin.ext (hma.symm.trans e))
      have hsw : swapFun a b ⟨m, hm⟩ = b := by rw [hfeq]; simp [swapFun]
      rw [hsw, hfeq, if_neg (by omega : ¬ a.val < m), if_pos (by omega : a.val < m + 1)]
      by_cases hblt : b.val < m
      · rw [if_pos hblt, if_pos (by omega : b.val < m + 1)]; omega
      · rw [if_neg hblt, if_neg (by omega : ¬ b.val < m + 1)]; omega
    · by_cases hmb : m = b.val
      · have hfeq : (⟨m, hm⟩ : Fin n) = b := Fin.ext hmb
        have hne_a : (⟨m, hm⟩ : Fin n) ≠ a := fun e => hma (congrArg Fin.val e)
        have hsw : swapFun a b ⟨m, hm⟩ = a := by
          unfold swapFun; rw [if_neg hne_a, if_pos hfeq]
        rw [hsw, hfeq, if_neg (by omega : ¬ b.val < m), if_pos (by omega : b.val < m + 1)]
        by_cases halt : a.val < m
        · rw [if_pos halt, if_pos (by omega : a.val < m + 1)]; omega
        · rw [if_neg halt, if_neg (by omega : ¬ a.val < m + 1)]; omega
      · have hne_a : (⟨m, hm⟩ : Fin n) ≠ a := fun e => hma (congrArg Fin.val e)
        have hne_b : (⟨m, hm⟩ : Fin n) ≠ b := fun e => hmb (congrArg Fin.val e)
        have hsw : swapFun a b ⟨m, hm⟩ = ⟨m, hm⟩ := by
          unfold swapFun; rw [if_neg hne_a, if_neg hne_b]
        rw [hsw]
        by_cases halt : a.val < m <;> by_cases hblt : b.val < m
        · rw [if_pos halt, if_pos (by omega : a.val < m + 1),
            if_pos hblt, if_pos (by omega : b.val < m + 1)]; omega
        · rw [if_pos halt, if_pos (by omega : a.val < m + 1),
            if_neg hblt, if_neg (by omega : ¬ b.val < m + 1)]; omega
        · rw [if_neg halt, if_neg (by omega : ¬ a.val < m + 1),
            if_pos hblt, if_pos (by omega : b.val < m + 1)]; omega
        · rw [if_neg halt, if_neg (by omega : ¬ a.val < m + 1),
            if_neg hblt, if_neg (by omega : ¬ b.val < m + 1)]; omega

private theorem sumFin_swap {n : Nat} (h : Fin n → Int) (a b : Fin n) (hab : a ≠ b) :
    sumFin (fun z => h ((swapPerm a b).toFun z)) = sumFin h := by
  change sumFinAux (fun z => h (swapFun a b z)) n (Nat.le_refl n) = sumFinAux h n (Nat.le_refl n)
  have hdiff := sumFinAux_swap_diff h a b hab n (Nat.le_refl n)
  rw [sumFinAux_sub, if_pos a.isLt, if_pos b.isLt] at hdiff
  omega

private theorem sumFin_perm {n : Nat} (β : Perm n) :
    ∀ h : Fin n → Int, sumFin (fun z => h (β.toFun z)) = sumFin h := by
  refine perm_swap_induction n
    (fun σ => ∀ h : Fin n → Int, sumFin (fun z => h (σ.toFun z)) = sumFin h)
    (fun _ => rfl) ?_ β
  intro σ a b hab ih h
  have h1 := sumFin_swap (fun z => h (σ.toFun z)) a b hab
  exact h1.trans (ih h)

/-! ### Part 3: `permSign` is a group homomorphism -/

private theorem xorNat_false (m : Nat) : xorNat (fun _ => false) m = false := by
  induction m with
  | zero => rfl
  | succ k ih => change xor (xorNat (fun _ => false) k) false = false; rw [ih]; rfl

private theorem xorNat_congr {f g : Nat → Bool} {m : Nat}
    (h : ∀ i, i < m → f i = g i) : xorNat f m = xorNat g m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    change xor (xorNat f k) (f k) = xor (xorNat g k) (g k)
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

private theorem xorNat_xor (f g : Nat → Bool) (m : Nat) :
    xorNat (fun i => xor (f i) (g i)) m = xor (xorNat f m) (xorNat g m) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    change xor (xorNat (fun i => xor (f i) (g i)) k) (xor (f k) (g k)) =
      xor (xor (xorNat f k) (f k)) (xor (xorNat g k) (g k))
    rw [ih]
    cases xorNat f k <;> cases xorNat g k <;> cases f k <;> cases g k <;> rfl

private theorem xorNat_single (k : Nat) (b : Bool) :
    ∀ m : Nat, xorNat (fun i => if i = k then b else false) m = if k < m then b else false
  | 0 => rfl
  | m + 1 => by
    change xor (xorNat (fun i => if i = k then b else false) m)
      (if m = k then b else false) = _
    rw [xorNat_single k b m]
    by_cases hlt : k < m
    · have hne : m ≠ k := by omega
      rw [if_pos hlt, if_neg hne, if_pos (by omega : k < m + 1)]
      cases b <;> rfl
    · by_cases heq : m = k
      · rw [if_neg hlt, if_pos heq, if_pos (by omega : k < m + 1)]
        cases b <;> rfl
      · rw [if_neg hlt, if_neg heq, if_neg (by omega : ¬ k < m + 1)]
        rfl

private theorem xorNat_comm (f : Nat → Nat → Bool) (m k : Nat) :
    xorNat (fun i => xorNat (fun j => f i j) k) m =
    xorNat (fun j => xorNat (fun i => f i j) m) k := by
  induction m with
  | zero =>
    change false = xorNat (fun _ => false) k
    exact (xorNat_false k).symm
  | succ m ih =>
    change xor (xorNat (fun i => xorNat (fun j => f i j) k) m) (xorNat (fun j => f m j) k) =
      xorNat (fun j => xor (xorNat (fun i => f i j) m) (f m j)) k
    rw [xorNat_xor, ih]

private theorem permSign_id (n : Nat) : permSign (idPerm n) = false := by
  unfold permSign
  have h1 : ∀ i, i < n →
      xorNat (fun j =>
        if h : i < j ∧ j < n then
          decide (((idPerm n).toFun ⟨j, h.2⟩).val < ((idPerm n).toFun ⟨i, Nat.lt_trans h.1 h.2⟩).val)
        else false) n = false := by
    intro i _
    have h2 : ∀ j, j < n →
        (if h : i < j ∧ j < n then
          decide (((idPerm n).toFun ⟨j, h.2⟩).val < ((idPerm n).toFun ⟨i, Nat.lt_trans h.1 h.2⟩).val)
        else false) = false := by
      intro j _
      by_cases h : i < j ∧ j < n
      · rw [dif_pos h]
        exact decide_eq_false (by change ¬ j < i; omega)
      · rw [dif_neg h]
    rw [xorNat_congr h2, xorNat_false]
  rw [xorNat_congr h1, xorNat_false]

private theorem permSign_swap_right_lt {n : Nat} (σ : Perm n) (a b : Fin n)
    (hab : a.val < b.val) :
    permSign (mulPerm σ (swapPerm a b)) = !(permSign σ) := by
  have hne : a ≠ b := fun h => by have := congrArg Fin.val h; omega
  let inv1 : Nat → Nat → Bool := fun i j =>
    if h : i < j ∧ j < n then
      decide (((mulPerm σ (swapPerm a b)).toFun ⟨j, h.2⟩).val <
        ((mulPerm σ (swapPerm a b)).toFun ⟨i, Nat.lt_trans h.1 h.2⟩).val)
    else false
  let inv0 : Nat → Nat → Bool := fun i j =>
    if h : i < j ∧ j < n then
      decide ((σ.toFun ⟨j, h.2⟩).val < (σ.toFun ⟨i, Nat.lt_trans h.1 h.2⟩).val)
    else false
  let diff : Nat → Nat → Bool := fun i j => xor (inv1 i j) (inv0 i j)
  let t1 : Nat → Nat → Bool := fun i j =>
    if i = a.val ∧ j = b.val then true else false
  let t2 : Nat → Nat → Bool := fun i j =>
    if h : i < a.val then
      if j = a.val ∨ j = b.val then
        xor (decide ((σ.toFun b).val < (σ.toFun ⟨i, Nat.lt_trans h a.isLt⟩).val))
            (decide ((σ.toFun a).val < (σ.toFun ⟨i, Nat.lt_trans h a.isLt⟩).val))
      else false
    else false
  let t3 : Nat → Nat → Bool := fun i j =>
    if h : b.val < j ∧ j < n then
      if i = a.val ∨ i = b.val then
        xor (decide ((σ.toFun ⟨j, h.2⟩).val < (σ.toFun b).val))
            (decide ((σ.toFun ⟨j, h.2⟩).val < (σ.toFun a).val))
      else false
    else false
  let fMid : Nat → Bool := fun c =>
    if h : a.val < c ∧ c < b.val then
      xor (!(decide ((σ.toFun b).val < (σ.toFun ⟨c, Nat.lt_trans h.2 b.isLt⟩).val)))
          (decide ((σ.toFun ⟨c, Nat.lt_trans h.2 b.isLt⟩).val < (σ.toFun a).val))
    else false
  let t4 : Nat → Nat → Bool := fun i j =>
    if a.val < i ∧ i < b.val ∧ j = b.val then fMid i else false
  let t5 : Nat → Nat → Bool := fun i j =>
    if i = a.val ∧ a.val < j ∧ j < b.val then fMid j else false
  have hpoint : ∀ i j, i < n → j < n →
      diff i j = xor (t1 i j) (xor (t2 i j) (xor (t3 i j) (xor (t4 i j) (t5 i j)))) := by
    intro i j hi hj
    have hsw : ∀ (x : Fin n),
        (mulPerm σ (swapPerm a b)).toFun x =
          if x = a then σ.toFun b else if x = b then σ.toFun a else σ.toFun x := by
      intro x
      change σ.toFun (swapFun a b x) = _
      unfold swapFun
      by_cases hxa : x = a
      · rw [if_pos hxa, if_pos hxa]
      · by_cases hxb : x = b
        · rw [if_neg hxa, if_pos hxb, if_neg hxa, if_pos hxb]
        · rw [if_neg hxa, if_neg hxb, if_neg hxa, if_neg hxb]
    by_cases hlt : i < j
    · have hij : i < j ∧ j < n := ⟨hlt, hj⟩
      let fi : Fin n := ⟨i, hi⟩
      let fj : Fin n := ⟨j, hj⟩
      have hdiff_eq : diff i j =
          xor (decide (((mulPerm σ (swapPerm a b)).toFun fj).val <
                ((mulPerm σ (swapPerm a b)).toFun fi).val))
              (decide ((σ.toFun fj).val < (σ.toFun fi).val)) := by
        simp [diff, inv1, inv0, hij, fi, fj]
      rw [hdiff_eq, hsw fi, hsw fj]
      by_cases hia : i = a.val
      · have hfi : fi = a := Fin.ext hia
        by_cases hjb : j = b.val
        · have hfj : fj = b := Fin.ext hjb
          have hba : b ≠ a := hne.symm
          rw [hfi, hfj, if_pos rfl, if_neg hba, if_pos rfl]
          have hσne : (σ.toFun a).val ≠ (σ.toFun b).val := fun hv =>
            hne (perm_toFun_inj σ (Fin.ext hv))
          have ht1 : t1 i j = true := by simp [t1, hia, hjb]
          have ht2 : t2 i j = false := by simp [t2, hia]
          have ht3 : t3 i j = false := by simp [t3, hjb]
          have ht4 : t4 i j = false := by simp [t4, hia]
          have ht5 : t5 i j = false := by simp [t5, hjb]
          rw [ht1, ht2, ht3, ht4, ht5]
          by_cases hltab : (σ.toFun a).val < (σ.toFun b).val
          · have hnot : ¬ (σ.toFun b).val < (σ.toFun a).val := by omega
            simp [hltab, hnot]
          · have hltba : (σ.toFun b).val < (σ.toFun a).val := by omega
            simp [hltab, hltba]
        · have hfj_a : fj ≠ a := fun e => by have : j = a.val := congrArg Fin.val e; omega
          have hfj_b : fj ≠ b := fun e => hjb (congrArg Fin.val e)
          rw [hfi, if_pos rfl, if_neg hfj_a, if_neg hfj_b]
          by_cases hjb_lt : j < b.val
          · have ht1 : t1 i j = false := by simp [t1, hjb]
            have ht2 : t2 i j = false := by simp [t2, hia]
            have ht3 : t3 i j = false := by simp only [t3]; rw [dif_neg (by omega)]
            have ht4 : t4 i j = false := by simp [t4, hia]
            have hmid : a.val < j ∧ j < b.val := ⟨by omega, hjb_lt⟩
            have ht5 : t5 i j =
                xor (!(decide ((σ.toFun b).val < (σ.toFun fj).val)))
                    (decide ((σ.toFun fj).val < (σ.toFun a).val)) := by
              simp [t5, fMid, hia, hmid, fj]
            rw [ht1, ht2, ht3, ht4, ht5]
            have hσne : (σ.toFun fj).val ≠ (σ.toFun b).val := fun hv =>
              hfj_b (perm_toFun_inj σ (Fin.ext hv))
            have hflip : decide ((σ.toFun fj).val < (σ.toFun b).val) =
                !(decide ((σ.toFun b).val < (σ.toFun fj).val)) := by
              by_cases h1 : (σ.toFun b).val < (σ.toFun fj).val
              · have h2 : ¬ (σ.toFun fj).val < (σ.toFun b).val := by omega
                simp [h1, h2]
              · have h2 : (σ.toFun fj).val < (σ.toFun b).val := by omega
                simp [h1, h2]
            rw [hflip]
            cases decide ((σ.toFun b).val < (σ.toFun fj).val) <;>
              cases decide ((σ.toFun fj).val < (σ.toFun a).val) <;> rfl
          · have hbj : b.val < j := by omega
            have ht1 : t1 i j = false := by simp [t1, hjb]
            have ht2 : t2 i j = false := by simp [t2, hia]
            have ht3 : t3 i j =
                xor (decide ((σ.toFun fj).val < (σ.toFun b).val))
                    (decide ((σ.toFun fj).val < (σ.toFun a).val)) := by
              simp [t3, hbj, hj, hia, fj]
            have ht4 : t4 i j = false := by simp [t4, hia]
            have ht5 : t5 i j = false := by simp [t5, (by omega : ¬ j < b.val)]
            rw [ht1, ht2, ht3, ht4, ht5]
            cases decide ((σ.toFun fj).val < (σ.toFun b).val) <;>
              cases decide ((σ.toFun fj).val < (σ.toFun a).val) <;> rfl
      · by_cases hib : i = b.val
        · have hfi_a : fi ≠ a := fun e => hia (congrArg Fin.val e)
          have hfi_b : fi = b := Fin.ext hib
          have hfj_a : fj ≠ a := fun e => by have : j = a.val := congrArg Fin.val e; omega
          have hfj_b : fj ≠ b := fun e => by have : j = b.val := congrArg Fin.val e; omega
          rw [if_neg hfi_a, if_pos hfi_b, if_neg hfj_a, if_neg hfj_b]
          have hbj : b.val < j := by omega
          have ht1 : t1 i j = false := by simp [t1, hia]
          have ht2 : t2 i j = false := by simp only [t2]; rw [dif_neg (by omega)]
          have ht3 : t3 i j =
              xor (decide ((σ.toFun fj).val < (σ.toFun b).val))
                  (decide ((σ.toFun fj).val < (σ.toFun a).val)) := by
            simp [t3, hbj, hj, hib, fj]
          have ht4 : t4 i j = false := by simp only [t4]; rw [if_neg (by omega)]
          have ht5 : t5 i j = false := by simp [t5, hia]
          rw [ht1, ht2, ht3, ht4, ht5, hfi_b]
          cases decide ((σ.toFun fj).val < (σ.toFun a).val) <;>
            cases decide ((σ.toFun fj).val < (σ.toFun b).val) <;> rfl
        · have hfi_a : fi ≠ a := fun e => hia (congrArg Fin.val e)
          have hfi_b : fi ≠ b := fun e => hib (congrArg Fin.val e)
          rw [if_neg hfi_a, if_neg hfi_b]
          by_cases hja : j = a.val
          · have hfj : fj = a := Fin.ext hja
            rw [hfj, if_pos rfl]
            have hia_lt : i < a.val := by omega
            have ht1 : t1 i j = false := by simp [t1, hia]
            have ht2 : t2 i j =
                xor (decide ((σ.toFun b).val < (σ.toFun fi).val))
                    (decide ((σ.toFun a).val < (σ.toFun fi).val)) := by
              simp [t2, hia_lt, hja, fi]
            have ht3 : t3 i j = false := by simp only [t3]; rw [dif_neg (by omega)]
            have ht4 : t4 i j = false := by simp only [t4]; rw [if_neg (by omega)]
            have ht5 : t5 i j = false := by simp [t5, hia]
            rw [ht1, ht2, ht3, ht4, ht5]
            cases decide ((σ.toFun b).val < (σ.toFun fi).val) <;>
              cases decide ((σ.toFun a).val < (σ.toFun fi).val) <;> rfl
          · by_cases hjb : j = b.val
            · have hfj_a : fj ≠ a := fun e => hja (congrArg Fin.val e)
              have hfj_b : fj = b := Fin.ext hjb
              rw [if_neg hfj_a, if_pos hfj_b]
              by_cases hia_lt : i < a.val
              · have ht1 : t1 i j = false := by simp [t1, hia]
                have ht2 : t2 i j =
                    xor (decide ((σ.toFun b).val < (σ.toFun fi).val))
                        (decide ((σ.toFun a).val < (σ.toFun fi).val)) := by
                  simp [t2, hia_lt, hjb, fi]
                have ht3 : t3 i j = false := by simp [t3, hjb]
                have ht4 : t4 i j = false := by simp only [t4]; rw [if_neg (by omega)]
                have ht5 : t5 i j = false := by simp [t5, hia]
                rw [ht1, ht2, ht3, ht4, ht5, hfj_b]
                cases decide ((σ.toFun a).val < (σ.toFun fi).val) <;>
                  cases decide ((σ.toFun b).val < (σ.toFun fi).val) <;> rfl
              · have hmid : a.val < i ∧ i < b.val := ⟨by omega, by omega⟩
                have ht1 : t1 i j = false := by simp [t1, hia]
                have ht2 : t2 i j = false := by simp [t2, hia_lt]
                have ht3 : t3 i j = false := by simp [t3, hjb]
                have ht4 : t4 i j =
                    xor (!(decide ((σ.toFun b).val < (σ.toFun fi).val)))
                        (decide ((σ.toFun fi).val < (σ.toFun a).val)) := by
                  simp [t4, fMid, hmid, hjb, fi]
                have ht5 : t5 i j = false := by simp [t5, hia]
                rw [ht1, ht2, ht3, ht4, ht5]
                have hσne : (σ.toFun a).val ≠ (σ.toFun fi).val := fun hv =>
                  hfi_a (perm_toFun_inj σ (Fin.ext hv.symm))
                have hflip : decide ((σ.toFun a).val < (σ.toFun fi).val) =
                    !(decide ((σ.toFun fi).val < (σ.toFun a).val)) := by
                  by_cases h1 : (σ.toFun fi).val < (σ.toFun a).val
                  · have h2 : ¬ (σ.toFun a).val < (σ.toFun fi).val := by omega
                    simp [h1, h2]
                  · have h2 : (σ.toFun a).val < (σ.toFun fi).val := by omega
                    simp [h1, h2]
                rw [hflip, hfj_b]
                cases decide ((σ.toFun b).val < (σ.toFun fi).val) <;>
                  cases decide ((σ.toFun fi).val < (σ.toFun a).val) <;> rfl
            · have hfj_a : fj ≠ a := fun e => hja (congrArg Fin.val e)
              have hfj_b : fj ≠ b := fun e => hjb (congrArg Fin.val e)
              rw [if_neg hfj_a, if_neg hfj_b]
              have ht1 : t1 i j = false := by simp [t1, hia]
              have ht2 : t2 i j = false := by simp [t2, hja, hjb]
              have ht3 : t3 i j = false := by simp [t3, hia, hib]
              have ht4 : t4 i j = false := by simp [t4, hjb]
              have ht5 : t5 i j = false := by simp [t5, hia]
              rw [ht1, ht2, ht3, ht4, ht5]
              cases decide ((σ.toFun fj).val < (σ.toFun fi).val) <;> rfl
    · have hnot : ¬ (i < j ∧ j < n) := fun h => hlt h.1
      have hdiff0 : diff i j = false := by simp [diff, inv1, inv0, hnot]
      have ht1 : t1 i j = false := by simp only [t1]; rw [if_neg (by omega)]
      have ht2 : t2 i j = false := by
        unfold t2
        by_cases h : i < a.val
        · rw [dif_pos h, if_neg (by omega)]
        · rw [dif_neg h]
      have ht3 : t3 i j = false := by
        unfold t3
        by_cases h : b.val < j ∧ j < n
        · rw [dif_pos h, if_neg (by omega)]
        · rw [dif_neg h]
      have ht4 : t4 i j = false := by simp only [t4]; rw [if_neg (by omega)]
      have ht5 : t5 i j = false := by simp only [t5]; rw [if_neg (by omega)]
      rw [hdiff0, ht1, ht2, ht3, ht4, ht5]
      rfl
  have hsum_t1 : xorNat (fun i => xorNat (fun j => t1 i j) n) n = true := by
    have hinner : ∀ i, i < n →
        xorNat (fun j => t1 i j) n = if i = a.val then true else false := by
      intro i _
      by_cases hia : i = a.val
      · rw [if_pos hia]
        have hcongr : ∀ j, j < n → t1 i j = (if j = b.val then true else false) := by
          intro j _; simp [t1, hia]
        rw [xorNat_congr hcongr, xorNat_single, if_pos b.isLt]
      · rw [if_neg hia]
        have hcongr : ∀ j, j < n → t1 i j = false := by
          intro j _; simp [t1, hia]
        rw [xorNat_congr hcongr, xorNat_false]
    rw [xorNat_congr hinner, xorNat_single, if_pos a.isLt]
  have hsum_t2 : xorNat (fun i => xorNat (fun j => t2 i j) n) n = false := by
    have hinner : ∀ i, i < n → xorNat (fun j => t2 i j) n = false := by
      intro i _
      by_cases hia : i < a.val
      · let c := xor (decide ((σ.toFun b).val < (σ.toFun ⟨i, Nat.lt_trans hia a.isLt⟩).val))
            (decide ((σ.toFun a).val < (σ.toFun ⟨i, Nat.lt_trans hia a.isLt⟩).val))
        have hcongr : ∀ j, j < n →
            t2 i j = xor (if j = a.val then c else false) (if j = b.val then c else false) := by
          intro j _
          simp only [t2, dif_pos hia]
          by_cases hja : j = a.val
          · have hjb : j ≠ b.val := by omega
            rw [if_pos (Or.inl hja), if_pos hja, if_neg hjb]
            change c = xor c false
            cases c <;> rfl
          · by_cases hjb : j = b.val
            · rw [if_pos (Or.inr hjb), if_neg hja, if_pos hjb]
              change c = xor false c
              cases c <;> rfl
            · rw [if_neg (fun o => o.elim hja hjb), if_neg hja, if_neg hjb]; rfl
        rw [xorNat_congr hcongr, xorNat_xor, xorNat_single, xorNat_single,
          if_pos a.isLt, if_pos b.isLt]
        cases c <;> rfl
      · have hcongr : ∀ j, j < n → t2 i j = false := by
          intro j _; simp [t2, hia]
        rw [xorNat_congr hcongr, xorNat_false]
    rw [xorNat_congr hinner, xorNat_false]
  have hsum_t3 : xorNat (fun i => xorNat (fun j => t3 i j) n) n = false := by
    rw [xorNat_comm]
    have hinner : ∀ j, j < n → xorNat (fun i => t3 i j) n = false := by
      intro j hj
      by_cases hbj : b.val < j
      · have hcond : b.val < j ∧ j < n := ⟨hbj, hj⟩
        let c := xor (decide ((σ.toFun ⟨j, hj⟩).val < (σ.toFun b).val))
            (decide ((σ.toFun ⟨j, hj⟩).val < (σ.toFun a).val))
        have hcongr : ∀ i, i < n →
            t3 i j = xor (if i = a.val then c else false) (if i = b.val then c else false) := by
          intro i _
          simp only [t3, dif_pos hcond]
          by_cases hia : i = a.val
          · have hib : i ≠ b.val := by omega
            rw [if_pos (Or.inl hia), if_pos hia, if_neg hib]
            change c = xor c false
            cases c <;> rfl
          · by_cases hib : i = b.val
            · rw [if_pos (Or.inr hib), if_neg hia, if_pos hib]
              change c = xor false c
              cases c <;> rfl
            · rw [if_neg (fun o => o.elim hia hib), if_neg hia, if_neg hib]; rfl
        rw [xorNat_congr hcongr, xorNat_xor, xorNat_single, xorNat_single,
          if_pos a.isLt, if_pos b.isLt]
        cases c <;> rfl
      · have hcongr : ∀ i, i < n → t3 i j = false := by
          intro i _; simp [t3, hbj]
        rw [xorNat_congr hcongr, xorNat_false]
    rw [xorNat_congr hinner, xorNat_false]
  have hsum_t45 :
      xor (xorNat (fun i => xorNat (fun j => t4 i j) n) n)
          (xorNat (fun i => xorNat (fun j => t5 i j) n) n) = false := by
    have h4 : xorNat (fun i => xorNat (fun j => t4 i j) n) n =
        xorNat (fun i => if a.val < i ∧ i < b.val then fMid i else false) n := by
      apply xorNat_congr
      intro i _
      by_cases hmid : a.val < i ∧ i < b.val
      · rw [if_pos hmid]
        have hcongr : ∀ j, j < n → t4 i j = (if j = b.val then fMid i else false) := by
          intro j _; simp [t4, hmid]
        rw [xorNat_congr hcongr, xorNat_single, if_pos b.isLt]
      · rw [if_neg hmid]
        have hcongr : ∀ j, j < n → t4 i j = false := by
          intro j _; simp only [t4]; rw [if_neg (fun h => hmid ⟨h.1, h.2.1⟩)]
        rw [xorNat_congr hcongr, xorNat_false]
    have h5 : xorNat (fun i => xorNat (fun j => t5 i j) n) n =
        xorNat (fun j => if a.val < j ∧ j < b.val then fMid j else false) n := by
      have hinner : ∀ i, i < n →
          xorNat (fun j => t5 i j) n =
            if i = a.val then xorNat (fun j => if a.val < j ∧ j < b.val then fMid j else false) n
            else false := by
        intro i _
        by_cases hia : i = a.val
        · rw [if_pos hia]
          apply xorNat_congr
          intro j _; simp [t5, hia]
        · rw [if_neg hia]
          have hcongr : ∀ j, j < n → t5 i j = false := by
            intro j _; simp [t5, hia]
          rw [xorNat_congr hcongr, xorNat_false]
      rw [xorNat_congr hinner, xorNat_single, if_pos a.isLt]
    rw [h4, h5]
    cases xorNat (fun i => if a.val < i ∧ i < b.val then fMid i else false) n <;> rfl
  have htotal : xor (permSign (mulPerm σ (swapPerm a b))) (permSign σ) = true := by
    change xor (xorNat (fun i => xorNat (fun j => inv1 i j) n) n)
      (xorNat (fun i => xorNat (fun j => inv0 i j) n) n) = true
    rw [← xorNat_xor]
    have hrow : ∀ i, i < n →
        xor (xorNat (fun j => inv1 i j) n) (xorNat (fun j => inv0 i j) n) =
          xor (xorNat (fun j => t1 i j) n)
            (xor (xorNat (fun j => t2 i j) n)
              (xor (xorNat (fun j => t3 i j) n)
                (xor (xorNat (fun j => t4 i j) n)
                     (xorNat (fun j => t5 i j) n)))) := by
      intro i hi
      rw [← xorNat_xor, ← xorNat_xor, ← xorNat_xor, ← xorNat_xor, ← xorNat_xor]
      exact xorNat_congr (fun j hj => hpoint i j hi hj)
    rw [xorNat_congr hrow, xorNat_xor, xorNat_xor, xorNat_xor, xorNat_xor,
      hsum_t1, hsum_t2, hsum_t3, hsum_t45]
    rfl
  cases h1 : permSign (mulPerm σ (swapPerm a b)) <;> cases h0 : permSign σ <;>
    simp [h1, h0] at htotal ⊢

private theorem permSign_swap_right {n : Nat} (σ : Perm n) (a b : Fin n) (hab : a ≠ b) :
    permSign (mulPerm σ (swapPerm a b)) = !(permSign σ) := by
  by_cases hlt : a.val < b.val
  · exact permSign_swap_right_lt σ a b hlt
  · have hgt : b.val < a.val := by
      have : a.val ≠ b.val := fun e => hab (Fin.ext e)
      omega
    rw [swapPerm_comm]
    exact permSign_swap_right_lt σ b a hgt

private theorem permSign_mul {n : Nat} (σ τ : Perm n) :
    permSign (mulPerm σ τ) = xor (permSign σ) (permSign τ) := by
  refine perm_swap_induction n
    (fun τ => ∀ σ : Perm n, permSign (mulPerm σ τ) = xor (permSign σ) (permSign τ))
    (fun σ => by rw [mulPerm_id, permSign_id]; cases permSign σ <;> rfl)
    ?_ τ σ
  intro τ' a b hab ih σ'
  rw [← mulPerm_assoc, permSign_swap_right _ a b hab, permSign_swap_right τ' a b hab, ih σ']
  cases permSign σ' <;> cases permSign τ' <;> rfl

private theorem permSign_inv {n : Nat} (σ : Perm n) :
    permSign (invPerm σ) = permSign σ := by
  have h := permSign_mul (invPerm σ) σ
  rw [invPerm_mul, permSign_id] at h
  cases h1 : permSign (invPerm σ) <;> cases h2 : permSign σ <;> simp [h1, h2] at h ⊢

private theorem permSign_conj {n : Nat} (β σ : Perm n) :
    permSign (conjPerm β σ) = permSign σ := by
  unfold conjPerm
  rw [permSign_mul, permSign_mul, permSign_inv]
  cases permSign β <;> cases permSign σ <;> rfl

private theorem permSign_swap {n : Nat} (a b : Fin n) (hab : a ≠ b) :
    permSign (swapPerm a b) = true := by
  have h := permSign_swap_right (idPerm n) a b hab
  rw [idPerm_mul, permSign_id] at h
  exact h

/-! ### Part 4: Exact group-theoretical characterization of unital planar embeddings -/

private theorem transportBox_ops {n : Nat} (β : Perm n) :
    (∀ (k : Nat) (f g : BoxTensor n k),
      transportBox β f = transportBox β g → f = g) ∧
    (∀ k : Nat, transportBox β (unitBox n k) = unitBox n k) ∧
    (∀ (k : Nat) (f g : BoxTensor n k),
      transportBox β (addBox f g) = addBox (transportBox β f) (transportBox β g)) ∧
    (∀ (k : Nat) (f g : BoxTensor n k),
      transportBox β (mulBox f g) = mulBox (transportBox β f) (transportBox β g)) ∧
    (∀ (k : Nat) (r₁ r₂ : Fin k),
      transportBox β (deltaBox r₁ r₂) = deltaBox r₁ r₂) ∧
    (∀ (f g : BoxTensor n 2),
      transportBox β (contractBox2 f g) =
        contractBox2 (transportBox β f) (transportBox β g)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k f g h
    funext t
    have ht := congrFun h (fun r => β.toFun (t r))
    change f (fun r => β.invFun (β.toFun (t r))) = g (fun r => β.invFun (β.toFun (t r))) at ht
    have hsimp : (fun r => β.invFun (β.toFun (t r))) = t := funext (fun r => β.left_inv (t r))
    rwa [hsimp] at ht
  · intro k; rfl
  · intro k f g; rfl
  · intro k f g; rfl
  · intro k r₁ r₂
    funext t
    change (if β.invFun (t r₁) = β.invFun (t r₂) then (1 : Int) else 0) =
      (if t r₁ = t r₂ then 1 else 0)
    have hiff : (β.invFun (t r₁) = β.invFun (t r₂)) ↔ (t r₁ = t r₂) :=
      ⟨fun h => by have := congrArg β.toFun h; rwa [β.right_inv, β.right_inv] at this,
       fun h => congrArg β.invFun h⟩
    by_cases h : t r₁ = t r₂
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (fun c => h (hiff.mp c)), if_neg h]
  · intro f g
    funext t
    change sumFin (fun z =>
        f (fun r => if r.val = 0 then β.invFun (t ⟨0, by decide⟩) else z) *
        g (fun r => if r.val = 0 then z else β.invFun (t ⟨1, by decide⟩))) =
      sumFin (fun z =>
        f (fun r => β.invFun (if r.val = 0 then t ⟨0, by decide⟩ else z)) *
        g (fun r => β.invFun (if r.val = 0 then z else t ⟨1, by decide⟩)))
    have hrew := sumFin_perm (invPerm β) (fun z =>
        f (fun r => if r.val = 0 then β.invFun (t ⟨0, by decide⟩) else z) *
        g (fun r => if r.val = 0 then z else β.invFun (t ⟨1, by decide⟩)))
    rw [← hrew]
    congr 1
    funext z
    congr 1
    · congr 1; funext r; by_cases hr : r.val = 0 <;> simp [hr, invPerm]
    · congr 1; funext r; by_cases hr : r.val = 0 <;> simp [hr, invPerm]

private theorem extended_question {n : Nat} (I₁ I₂ : CoreFreeInclusion n) :
    HasUnitalPlanarEmbedding I₁ I₂ ↔
      ∃ β : Perm n, ∀ g₂ : I₂.Carrier, ∃ g₁ : I₁.Carrier,
        conjPerm β (I₂.act g₂) = I₁.act g₁ := by
  constructor
  · rintro ⟨β, hinv, _, _, _, _, _, _⟩
    refine ⟨β, ?_⟩
    -- Define the `I₁`-orbit indicator `n`-box tensor on the identity `n`-tuple `id : Fin n → Fin n`.
    let orbBox : BoxTensor n n :=
      fun t => @ite Int (∃ g₁ : I₁.Carrier, (I₁.act g₁).toFun = t)
        (Classical.propDecidable _) 1 0
    have horb_inv : IsInvariantBox I₁ orbBox := by
      intro g t
      change @ite Int (∃ g₁ : I₁.Carrier, (I₁.act g₁).toFun = fun r => (I₁.act g).toFun (t r))
          (Classical.propDecidable _) 1 0 =
        @ite Int (∃ g₁ : I₁.Carrier, (I₁.act g₁).toFun = t)
          (Classical.propDecidable _) 1 0
      have hiff : (∃ g₁ : I₁.Carrier, (I₁.act g₁).toFun = fun r => (I₁.act g).toFun (t r)) ↔
          (∃ g₁ : I₁.Carrier, (I₁.act g₁).toFun = t) := by
        constructor
        · rintro ⟨g₁, hg₁⟩
          refine ⟨I₁.mul (I₁.inv g) g₁, ?_⟩
          rw [I₁.act_mul, I₁.act_inv]
          funext r
          change (I₁.act g).invFun ((I₁.act g₁).toFun r) = t r
          rw [hg₁]
          exact (I₁.act g).left_inv (t r)
        · rintro ⟨g₁, hg₁⟩
          refine ⟨I₁.mul g g₁, ?_⟩
          rw [I₁.act_mul]
          funext r
          change (I₁.act g).toFun ((I₁.act g₁).toFun r) = (I₁.act g).toFun (t r)
          rw [hg₁]
      by_cases hp : ∃ g₁ : I₁.Carrier, (I₁.act g₁).toFun = t
      · rw [if_pos (hiff.mpr hp), if_pos hp]
      · rw [if_neg (fun c => hp (hiff.mp c)), if_neg hp]
    have horb2 : IsInvariantBox I₂ (transportBox β orbBox) := hinv n orbBox horb_inv
    intro g₂
    have heq := horb2 g₂ β.toFun
    have hbase : transportBox β orbBox β.toFun = 1 := by
      change @ite Int (∃ g₁ : I₁.Carrier, (I₁.act g₁).toFun = fun r => β.invFun (β.toFun r))
        (Classical.propDecidable _) 1 0 = 1
      have h1 : ∃ g₁ : I₁.Carrier, (I₁.act g₁).toFun = fun r => β.invFun (β.toFun r) := by
        refine ⟨I₁.one, ?_⟩
        rw [I₁.act_one]
        funext r
        exact (β.left_inv r).symm
      rw [if_pos h1]
    rw [hbase] at heq
    change @ite Int (∃ g₁ : I₁.Carrier,
        (I₁.act g₁).toFun = fun r => β.invFun ((I₂.act g₂).toFun (β.toFun r)))
      (Classical.propDecidable _) 1 0 = 1 at heq
    by_cases hex : ∃ g₁ : I₁.Carrier,
        (I₁.act g₁).toFun = fun r => β.invFun ((I₂.act g₂).toFun (β.toFun r))
    · rcases hex with ⟨g₁, hg₁⟩
      exact ⟨g₁, perm_ext hg₁.symm⟩
    · rw [if_neg hex] at heq
      omega
  · rintro ⟨β, hconj⟩
    refine ⟨β, ?_, transportBox_ops β⟩
    intro k f hf g₂ t
    rcases hconj g₂ with ⟨g₁, hg₁⟩
    change f (fun r => β.invFun ((I₂.act g₂).toFun (t r))) = f (fun r => β.invFun (t r))
    have hrew : (fun r => β.invFun ((I₂.act g₂).toFun (t r))) =
        (fun r => (I₁.act g₁).toFun (β.invFun (t r))) := by
      funext r
      have h1 := congrFun (congrArg Perm.toFun hg₁) (β.invFun (t r))
      change β.invFun ((I₂.act g₂).toFun (β.toFun (β.invFun (t r)))) =
        (I₁.act g₁).toFun (β.invFun (t r)) at h1
      rwa [β.right_inv] at h1
    rw [hrew]
    exact hf g₁ (fun r => β.invFun (t r))

/-! ### Part 5: Question 1 (`PS_n`) and Alternating Question (`PA_n`) -/

private def altInclusion (n : Nat) : CoreFreeInclusion n where
  Carrier := AltPerm n
  one := ⟨idPerm n, permSign_id n⟩
  mul := fun a b => ⟨mulPerm a.1 b.1, by rw [permSign_mul, a.2, b.2]; rfl⟩
  inv := fun a => ⟨invPerm a.1, by rw [permSign_inv, a.2]⟩
  act := Subtype.val
  act_one := rfl
  act_mul := fun _ _ => rfl
  act_inv := fun _ => rfl
  faithful := fun _ _ h => Subtype.ext h

private theorem alt_transitive {n : Nat} (hn : 3 ≤ n) : IsTransitive (altInclusion n) := by
  intro x y
  by_cases hxy : x = y
  · subst hxy
    exact ⟨(altInclusion n).one, rfl⟩
  · -- Pick a third distinct element `z : Fin n` (exists since `n ≥ 3`).
    let z : Fin n :=
      if x.val ≠ 0 ∧ y.val ≠ 0 then ⟨0, by omega⟩
      else if x.val ≠ 1 ∧ y.val ≠ 1 then ⟨1, by omega⟩
      else ⟨2, by omega⟩
    have hzx : z ≠ x := by
      unfold z
      by_cases h0 : x.val ≠ 0 ∧ y.val ≠ 0
      · rw [if_pos h0]; intro e; exact h0.1 (congrArg Fin.val e).symm
      · rw [if_neg h0]
        by_cases h1 : x.val ≠ 1 ∧ y.val ≠ 1
        · rw [if_pos h1]; intro e; exact h1.1 (congrArg Fin.val e).symm
        · rw [if_neg h1]; intro e
          have hx2 : x.val = 2 := (congrArg Fin.val e).symm
          have hne : x.val ≠ y.val := fun hv => hxy (Fin.ext hv)
          omega
    have hzy : z ≠ y := by
      unfold z
      by_cases h0 : x.val ≠ 0 ∧ y.val ≠ 0
      · rw [if_pos h0]; intro e; exact h0.2 (congrArg Fin.val e).symm
      · rw [if_neg h0]
        by_cases h1 : x.val ≠ 1 ∧ y.val ≠ 1
        · rw [if_pos h1]; intro e; exact h1.2 (congrArg Fin.val e).symm
        · rw [if_neg h1]; intro e
          have hy2 : y.val = 2 := (congrArg Fin.val e).symm
          have hne : x.val ≠ y.val := fun hv => hxy (Fin.ext hv)
          omega
    let σ : Perm n := mulPerm (swapPerm x z) (swapPerm x y)
    have hsign : permSign σ = false := by
      rw [permSign_mul, permSign_swap x z hzx.symm, permSign_swap x y hxy]
      rfl
    refine ⟨⟨σ, hsign⟩, ?_⟩
    change swapFun x z (swapFun x y x) = y
    have h1 : swapFun x y x = y := by simp [swapFun]
    rw [h1]
    unfold swapFun
    rw [if_neg (Ne.symm hxy), if_neg hzy.symm]

end OMA.P_mo_336807

theorem OMA.solution : type_of% @OMA.S_mo_336807.main := by
  intro n
  refine ⟨?_, OMA.P_mo_336807.sym_transitive n, ?_, ?_⟩
  · intro I₁ I₂
    exact OMA.P_mo_336807.extended_question I₁ I₂
  · intro I
    constructor
    · rw [OMA.P_mo_336807.extended_question]
      exact ⟨OMA.S_mo_336807.idPerm n, fun g => ⟨I.act g, OMA.P_mo_336807.conjPerm_id _⟩⟩
    · rw [OMA.P_mo_336807.extended_question]
      constructor
      · rintro ⟨β, h⟩ σ
        rcases h (OMA.S_mo_336807.conjPerm (OMA.S_mo_336807.invPerm β) σ) with ⟨g, hg⟩
        refine ⟨g, ?_⟩
        rw [← hg]
        change OMA.S_mo_336807.mulPerm (OMA.S_mo_336807.invPerm β)
            (OMA.S_mo_336807.mulPerm
              (OMA.S_mo_336807.mulPerm β (OMA.S_mo_336807.mulPerm σ (OMA.S_mo_336807.invPerm β))) β) = σ
        rw [OMA.P_mo_336807.mulPerm_assoc, OMA.P_mo_336807.mulPerm_assoc,
          OMA.P_mo_336807.invPerm_mul, OMA.P_mo_336807.mulPerm_id,
          ← OMA.P_mo_336807.mulPerm_assoc, OMA.P_mo_336807.invPerm_mul,
          OMA.P_mo_336807.idPerm_mul]
      · intro hsurj
        exact ⟨OMA.S_mo_336807.idPerm n, fun σ => by
          rcases hsurj σ with ⟨g, hg⟩
          exact ⟨g, (OMA.P_mo_336807.conjPerm_id σ).trans hg.symm⟩⟩
  · refine ⟨OMA.P_mo_336807.altInclusion n, ⟨rfl, fun _ => rfl⟩,
      OMA.P_mo_336807.alt_transitive, ?_, ?_⟩
    · intro I
      rw [OMA.P_mo_336807.extended_question]
      constructor
      · rintro ⟨β, h⟩ g
        rcases h g with ⟨a, ha⟩
        have hs := congrArg OMA.S_mo_336807.permSign ha
        rw [OMA.P_mo_336807.permSign_conj] at hs
        exact hs.trans a.2
      · intro heven
        refine ⟨OMA.S_mo_336807.idPerm n, fun g => ?_⟩
        exact ⟨⟨I.act g, heven g⟩, OMA.P_mo_336807.conjPerm_id _⟩
    · intro hn hEmb
      rw [OMA.P_mo_336807.extended_question] at hEmb
      rcases hEmb with ⟨β, h⟩
      let a : Fin n := ⟨0, by omega⟩
      let b : Fin n := ⟨1, by omega⟩
      have hab : a ≠ b := fun e => by have hv : (0 : Nat) = 1 := congrArg Fin.val e; omega
      rcases h (OMA.P_mo_336807.swapPerm a b) with ⟨ev, hev⟩
      have hs := congrArg OMA.S_mo_336807.permSign hev
      change OMA.S_mo_336807.permSign (OMA.S_mo_336807.conjPerm β (OMA.P_mo_336807.swapPerm a b)) =
        OMA.S_mo_336807.permSign ev.1 at hs
      rw [OMA.P_mo_336807.permSign_conj, OMA.P_mo_336807.permSign_swap a b hab] at hs
      have hfalse := ev.2
      rw [← hs] at hfalse
      cases hfalse
