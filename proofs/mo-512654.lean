import OMAStatements.S_mo_512654

open scoped BigOperators
open OMA.S_mo_512654
namespace OMA.WalshProof

noncomputable def avg {α : Type} [Fintype α] (f : α → ℝ) : ℝ := (∑ x, f x) / Fintype.card α
lemma avg_equiv {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) (f : β → ℝ) : avg (fun x => f (e x)) = avg f := by unfold avg; rw [Equiv.sum_comp, Fintype.card_congr e]
lemma avg_prod {α β : Type} [Fintype α] [Fintype β] (f : α → ℝ) (g : β → ℝ) :
    avg (fun x : α × β => f x.1 * g x.2) = avg f * avg g := by
  simp only [avg, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← Finset.mul_sum, ← Finset.sum_mul, div_mul_div_comm]
lemma avg_add {α : Type} [Fintype α] (f g : α → ℝ) : avg (fun x => f x + g x) = avg f + avg g := by simp [avg, Finset.sum_add_distrib, add_div]
lemma avg_mul {α : Type} [Fintype α] (c : ℝ) (f : α → ℝ) : avg (fun x => c * f x) = c * avg f := by simp only [avg, ← Finset.mul_sum, mul_div_assoc]
lemma avg_sum {α β : Type} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    avg (fun x => ∑ y, f x y) = ∑ y, avg (fun x => f x y) := by
  simp only [avg, ← Finset.sum_div]; congr 1; exact Finset.sum_comm
lemma avg_le {α : Type} [Fintype α] {f g : α → ℝ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g := by
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => h x)) (by positivity)
lemma avg_const {α : Type} [Fintype α] [Nonempty α] (c : ℝ) : avg (fun _ : α => c) = c := by
  have h : (Fintype.card α : ℝ) ≠ 0 := by positivity
  simp [avg, h, nsmul_eq_mul, mul_div_cancel_left₀]
lemma avg_cs {α : Type} [Fintype α] (f g : α → ℝ) : avg (fun x => f x * g x) ^ 2 ≤ avg (fun x => f x ^ 2) * avg (fun x => g x ^ 2) := by
  simpa only [avg, div_pow, div_mul_div_comm, ← pow_two] using
    div_le_div_of_nonneg_right (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g) (by positivity : 0 ≤ (Fintype.card α : ℝ)^2)
lemma avg_anti {α : Type} [Fintype α] (e : α ≃ α) (f : α → ℝ) (h : ∀ x, f (e x) = - f x) : avg f = 0 := by
  have he := avg_equiv e f
  simp only [h] at he
  have hh : avg (fun x => -f x) = -avg f := by simp [avg, Finset.sum_neg_distrib, neg_div]
  linarith
lemma avg_sq_sum {α β : Type} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    avg (fun x => (∑ y, f x y)^2) = ∑ j, ∑ k, avg (fun x => f x j * f x k) := by
  simp only [pow_two, Finset.sum_mul, Finset.mul_sum, avg_sum]
  exact Finset.sum_comm

def invol {α : Type} (f : α → α) (h : Function.Involutive f) : α ≃ α := ⟨f, f, h, h⟩
def flip {α : Type} (p : α → Bool) : (α → Bool) ≃ (α → Bool) :=
  invol (fun x i => x i ^^ p i) (by intro x; funext i; change ((x i ^^ p i) ^^ p i) = x i; cases x i <;> cases p i <;> rfl)
abbrev pm (b : Bool) : ℤ := if b then 1 else -1
noncomputable def tie (n : ℤ) : ℝ := if n = 0 then 1 else 0
noncomputable def sc (n : ℤ) : ℝ := if 0 ≤ n then 1 else -1
noncomputable def oddsc (n : ℤ) : ℝ := sc n - tie n
lemma oddsc_neg (n : ℤ) : oddsc (-n) = -oddsc n := by
  by_cases h : n = 0
  · simp [oddsc, sc, tie, h]
  simp only [oddsc, tie, h, neg_eq_zero, if_false, sub_zero, sc]
  split <;> split <;> simp_all <;> omega

lemma sum_pm {α : Type} [Fintype α] (x : α → Bool) :
    (∑ i, pm (x i)) = 2 * ((Finset.univ.filter fun i => x i = true).card : ℤ) - Fintype.card α := by
  classical
  have hh : ∑ _i : α, (1 : ℤ) = Fintype.card α := by simp
  rw [← hh, ← Finset.sum_boole, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  cases x i <;> norm_num

noncomputable def p (n : ℕ) : ℝ := (n.centralBinom : ℝ) / 2^(2*n)
lemma walk {α : Type} [Fintype α] [DecidableEq α] (n : ℕ) (hn : Fintype.card α = 2*n) :
    avg (fun x : α → Bool => tie (∑ i, pm (x i))) = p n := by
  classical
  unfold avg p
  rw [Fintype.card_fun]
  simp only [Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat, hn]
  congr 1
  rw [Nat.centralBinom, ← hn, ← Finset.card_univ (α := α), ← Finset.card_powersetCard]
  simp only [tie, sum_pm]
  have hf : ∀ x : α → Bool, 2 * ((Finset.univ.filter fun i => x i = true).card : ℤ) - ↑(Fintype.card α) = 0 ↔
      (Finset.univ.filter fun i => x i = true).card = n := by intro x; rw [hn]; push_cast; omega
  simp only [hf, Finset.sum_boole]
  congr 1
  apply Finset.card_bij (fun x _ => Finset.univ.filter (fun i => x i = true))
  · intro x hx
    simpa only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_filter, Finset.mem_univ] using hx
  · intro x hx y hy h
    funext i
    have hi := Finset.ext_iff.mp h i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    cases hxi : x i <;> cases hyi : y i <;> simp_all
  · intro s hs
    have hc := (Finset.mem_powersetCard.mp hs).2
    have he : Finset.univ.filter (fun i : α => decide (i ∈ s) = true) = s := by ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
    refine ⟨fun i => decide (i ∈ s), ?_, he⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, he, hc]

lemma p_succ (n : ℕ) : p (n+1) * (2*(n:ℝ)+2) = p n * (2*(n:ℝ)+1) := by
  have h := congrArg (fun a : ℕ => (a : ℝ)) (Nat.succ_mul_centralBinom_succ n)
  push_cast at h
  unfold p
  rw [show 2*(n+1) = 2*n+2 by omega, pow_add]
  field_simp
  linarith

lemma p_bounds (n : ℕ) :
    0 ≤ p n ∧ (2 * (n : ℝ)+1) * p n ^ 2 ≤ 1 ∧ (n ≠ 0 → 1 ≤ 4 * (n : ℝ) * p n ^ 2) := by
  constructor
  · unfold p; positivity
  induction n with
  | zero => norm_num [p, Nat.centralBinom]
  | succ n ih =>
    have hn0 : 0 ≤ (n:ℝ) := by positivity
    have he := p_succ n
    have hd : 0 < 2*(n:ℝ)+2 := by positivity
    have hh : p (n+1) = p n * (2*(n:ℝ)+1) / (2*(n:ℝ)+2) := (eq_div_iff (ne_of_gt hd)).2 he
    push_cast
    rw [hh]
    constructor
    · rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      have hg : (2*(n:ℝ)+3) * (2*(n:ℝ)+1) ≤ (2*(n:ℝ)+2)^2 := by nlinarith
      have H := mul_le_mul_of_nonneg_right hg (show 0 ≤ (2*(n:ℝ)+1)*p n^2 by positivity)
      have G := mul_le_mul_of_nonneg_right ih.1 (show 0 ≤ (2*(n:ℝ)+2)^2 by positivity)
      nlinarith only [H, G]
    · intro _
      rcases eq_or_ne n 0 with rfl | hn
      · norm_num [p, Nat.centralBinom]
      · rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
        have hg : (n:ℝ) * (2*(n:ℝ)+2)^2 ≤ ((n:ℝ)+1) * (2*(n:ℝ)+1)^2 := by nlinarith
        have H := mul_le_mul_of_nonneg_right hg (show 0 ≤ 4*p n^2 by positivity)
        have G := mul_le_mul_of_nonneg_right (ih.2 hn) (show 0 ≤ (2*(n:ℝ)+2)^2 by positivity)
        nlinarith only [H, G]

lemma split_sum {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P] (f : α → ℤ) :
    ∑ i : α, f i = (∑ i : {a // P a}, f i) + ∑ i : {a // ¬ P a}, f i := by
  classical
  rw [← (Equiv.sumCompl P).sum_comp f, Fintype.sum_sum_type]
  rfl

lemma pair_walk {α : Type} [Fintype α] [DecidableEq α] (P : α → Prop) [DecidablePred P] (w : α → ℤ)
    (h : ∀ i, w i = if P i then 1 else -1) :
    avg (fun x : α → Bool => tie (∑ i, pm (x i)) * tie (∑ i, pm (x i) * w i)) =
      avg (fun x : {a // P a} → Bool => tie (∑ i, pm (x i))) *
        avg (fun x : {a // ¬P a} → Bool => tie (∑ i, pm (x i))) := by
  rw [← avg_prod, ← avg_equiv (Equiv.piEquivPiSubtypeProd P (fun _ => Bool))]
  congr 1
  funext x
  have h1 := split_sum P (fun i => pm (x i))
  have h2 := split_sum P (fun i => pm (x i) * w i)
  have hp (i : {a // P a}) : w i = 1 := by rw [h, if_pos i.prop]
  have hn (i : {a // ¬ P a}) : w i = -1 := by rw [h, if_neg i.prop]
  simp only [hp, hn, mul_one, mul_neg, Finset.sum_neg_distrib] at h2
  rw [h1, h2]
  change tie (_ + _) * tie (_ + -_) = tie (∑ i : {a // P a}, pm (x i)) * tie (∑ i : {a // ¬P a}, pm (x i))
  generalize (∑ i : {a // P a}, pm (x i)) = A
  generalize (∑ i : {a // ¬P a}, pm (x i)) = B
  unfold tie
  split <;> split <;> split <;> split <;> first | omega | norm_num

lemma mean_walk {α : Type} [Fintype α] [DecidableEq α] (z : α) (a : (α → Bool) → ℤ)
    (ae : ∀ x, a x = ∑ i, pm (x i)) (he : Even (Fintype.card α)) :
    avg (fun x => if x z = true then sc (a x) else 0) = avg (fun x => tie (a x)) := by
  classical
  let e := flip (fun _ : α => true)
  let f := flip (fun i : α => decide (i ≠ z))
  have ez (x : α → Bool) : e x z = !x z := by change (x z ^^ true) = _; cases x z <;> rfl
  have fz (x : α → Bool) : f x z = x z := by change (x z ^^ decide (z ≠ z)) = _; simp
  have Ea (x : α → Bool) : a (e x) = -a x := by
    rw [ae, ae, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change pm (x i ^^ true) = -pm (x i)
    cases x i <;> decide
  have Fa (x : α → Bool) (hx : x z = true) : a (f x) = 2 - a x := by
    have hh : a (f x) + a x = 2 := by
      rw [ae, ae, ← Finset.sum_add_distrib]
      rw [Finset.sum_eq_single z]
      · simp [fz, hx, pm]
      · intro i _ hi
        change pm (x i ^^ decide (i ≠ z)) + pm (x i) = 0
        cases x i <;> norm_num [hi, pm]
      · simp
    omega
  have pa (x : α → Bool) : a x % 2 = 0 := by
    rw [ae, sum_pm]
    obtain ⟨b,hb⟩ := he
    rw [hb]; push_cast; omega
  have point (n : ℤ) (h : n % 2 = 0) : sc n + sc (2 - n) = 2 * (tie n + tie (2-n)) := by
    unfold sc tie
    split <;> split <;> split <;> split <;> first | omega | norm_num
  have H₁ := avg_equiv f (fun x => if x z = true then sc (a x) else 0)
  have H₂ := avg_equiv f (fun x => if x z = true then tie (a x) else 0)
  have H₃ := avg_equiv e (fun x => if x z = true then tie (a x) else 0)
  have heq : avg (fun x => (if x z = true then sc (a x) else 0) +
      (if f x z = true then sc (a (f x)) else 0)) =
      avg (fun x => 2 * ((if x z = true then tie (a x) else 0) +
       (if f x z = true then tie (a (f x)) else 0))) := by
    congr 1; funext x
    by_cases hx : x z = true
    · simp [fz, hx, Fa x hx, point _ (pa x)]
    · simp [fz, hx]
  have heq' : avg (fun x => (if x z = true then tie (a x) else 0) +
      (if e x z = true then tie (a (e x)) else 0)) = avg (fun x => tie (a x)) := by
    congr 1; funext x
    simp only [ez, Ea, tie, neg_eq_zero]
    cases x z <;> simp
  rw [avg_add, avg_mul, avg_add, H₁, H₂] at heq
  rw [avg_add, H₃] at heq'
  linarith

abbrev I (m : ℕ) := Fin (2^m)
abbrev zeroI (m : ℕ) : I m := ⟨0, by positivity⟩

def xperm {m : ℕ} (u : I m) : I m ≃ I m :=
  invol (fun t => ⟨t.val ^^^ u.val, Nat.xor_lt_two_pow t.isLt u.isLt⟩) (by
    intro t; apply Fin.ext; change (t.val ^^^ u.val) ^^^ u.val = t.val; simp)
lemma xperm_inv {m : ℕ} (u t : I m) : xperm u (xperm u t) = t := (xperm u).left_inv t

lemma indices_sep {m : ℕ} {k j : I m} (h : k ≠ j) : ∃ i : Fin m, indexBits k i ≠ indexBits j i := by
  contrapose! h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < m
  · have H := h ⟨i, hi⟩
    unfold indexBits at H
    cases hk : k.val.testBit i <;> cases hj : j.val.testBit i <;> simp_all
  · have hm : 2^m ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le k.isLt hm), Nat.testBit_lt_two_pow (lt_of_lt_of_le j.isLt hm)]
lemma row_cases {m : ℕ} (k t : I m) : walshEntry k t = 1 ∨ walshEntry k t = -1 := by
  let a := ∑ i : Fin m, indexBits k i * indexBits t i
  change (-1 : ℤ)^a.val = 1 ∨ (-1 : ℤ)^a.val = -1
  have hh := ZMod.val_lt a
  rcases (show a.val = 0 ∨ a.val = 1 by omega) with H | H <;> simp [H]
lemma row_sq {m : ℕ} (k t : I m) : walshEntry k t * walshEntry k t = 1 := by
  rcases row_cases k t with h | h <;> norm_num [h]
lemma row_zero {m : ℕ} (k : I m) : walshEntry k (zeroI m) = 1 := by simp [walshEntry, indexBits]
lemma row_add {m : ℕ} (k t u : I m) : walshEntry k (xperm u t) = walshEntry k t * walshEntry k u := by
  have H (i : Fin m) : indexBits (xperm u t) i = indexBits t i + indexBits u i := by
    unfold indexBits
    change (if (t.val ^^^ u.val).testBit i.val then 1 else 0) = _
    rw [Nat.testBit_xor]
    cases t.val.testBit i.val <;> cases u.val.testBit i.val <;> simp <;> decide
  unfold walshEntry
  simp only [H, mul_add, Finset.sum_add_distrib]
  generalize ∑ i : Fin m, indexBits k i * indexBits t i = a
  generalize ∑ i : Fin m, indexBits k i * indexBits u i = b
  revert a b
  decide
lemma mask_bit {m : ℕ} (i j : Fin m) : indexBits (⟨2^i.val, Nat.pow_lt_pow_right (by decide) i.isLt⟩ : I m) j = if i = j then 1 else 0 := by
  simp [indexBits, Nat.testBit_two_pow, Fin.ext_iff, eq_comm]
lemma row_sep {m : ℕ} {k j : I m} (h : k ≠ j) : ∃ u : I m, walshEntry k u ≠ walshEntry j u := by
  obtain ⟨i, hi⟩ := indices_sep h
  refine ⟨⟨2^i.val, Nat.pow_lt_pow_right (by decide) i.isLt⟩, ?_⟩
  have H (v : I m) : (∑ a : Fin m, indexBits v a * indexBits (⟨2^i.val, Nat.pow_lt_pow_right (by decide) i.isLt⟩ : I m) a) = indexBits v i := by
    simp [mask_bit, mul_ite]
  simp only [walshEntry, H]
  have hh : Function.Injective (fun a : ZMod 2 => (-1 : ℤ)^a.val) := by decide
  exact fun he => hi (hh he)

noncomputable def twist {m : ℕ} (k : I m) : (I m → Bool) ≃ (I m → Bool) := flip (fun t => decide (walshEntry k t = -1))
lemma twist_val {m : ℕ} (k t : I m) (x : I m → Bool) : pm (twist k x t) = pm (x t) * walshEntry k t := by
  change pm (x t ^^ decide (walshEntry k t = -1)) = _
  rcases row_cases k t with h | h <;> cases x t <;> norm_num [h, pm]
lemma twist_zero {m : ℕ} (k : I m) (x : I m → Bool) : twist k x (zeroI m) = x (zeroI m) := by
  change (x (zeroI m) ^^ decide (walshEntry k (zeroI m) = -1)) = _
  simp only [row_zero]
  generalize x (zeroI m) = b
  cases b <;> decide
lemma wtwist {m : ℕ} (k : I m) (x : I m → Bool) : walshTransform x k = ∑ t, pm (twist k x t) := by
  simp only [twist_val, walshTransform]
lemma wperm {m : ℕ} (k u : I m) (x : I m → Bool) :
    walshTransform (fun t => x (xperm u t)) k = walshTransform x k * walshEntry k u := by
  unfold walshTransform
  rw [Finset.sum_mul]
  calc
    _ = ∑ t, pm (x (xperm u t)) * (walshEntry k (xperm u t) * walshEntry k u) := by
      apply Finset.sum_congr rfl
      intro t _
      rw [row_add, mul_assoc, row_sq, mul_one]
    _ = _ := (xperm u).sum_comp (fun t => pm (x t) * (walshEntry k t * walshEntry k u)) |>.trans (by apply Finset.sum_congr rfl; intro t _; ring)

lemma odd_pair {m : ℕ} {k j : I m} (h : k ≠ j) :
    avg (fun x => oddsc (walshTransform x k) * oddsc (walshTransform x j)) = 0 := by
  obtain ⟨u, hu⟩ := row_sep h
  let e : (I m → Bool) ≃ (I m → Bool) := invol (fun x t => x (xperm u t)) (by intro x; funext t; change x (xperm u (xperm u t)) = x t; rw [xperm_inv])
  apply avg_anti e
  intro x
  change oddsc (walshTransform (fun t => x (xperm u t)) k) * oddsc (walshTransform (fun t => x (xperm u t)) j) = _
  rw [wperm, wperm]
  rcases row_cases k u with hk|hk <;> rcases row_cases j u with hj|hj <;> simp_all [oddsc_neg]

lemma zero_pair {m : ℕ} {k j : I m} (h : k ≠ j) (n : ℕ) (hn : 2^m = 4*n) :
    avg (fun x => tie (walshTransform x k) * tie (walshTransform x j)) = p n ^ 2 := by
  classical
  let w (t : I m) := walshEntry k t * walshEntry j t
  let P (t : I m) := w t = 1
  have hw (t : I m) : w t = 1 ∨ w t = -1 := by
    rcases row_cases k t with hk|hk <;> rcases row_cases j t with hj|hj <;> norm_num [w, hk, hj]
  have hp (t : I m) : w t = if P t then 1 else -1 := by
    rcases hw t with H | H <;> norm_num [P, H]
  obtain ⟨u, hu⟩ := row_sep h
  have hswap (t : I m) : w (xperm u t) = - w t := by
    unfold w
    rw [row_add, row_add]
    rcases row_cases k u with hk|hk <;> rcases row_cases j u with hj|hj <;> simp_all
  have ha (t : I m) : P (xperm u t) ↔ ¬ P t := by
    change w (xperm u t) = 1 ↔ w t ≠ 1
    rw [hswap]
    rcases hw t with H | H <;> norm_num [H]
  let e : {a // P a} ≃ {a // ¬P a} :=
    ⟨fun t => ⟨xperm u t, fun ht => (ha t).mp ht t.prop⟩,
     fun t => ⟨xperm u t, (ha t).mpr t.prop⟩,
     fun t => Subtype.ext (xperm_inv u t), fun t => Subtype.ext (xperm_inv u t)⟩
  have hc := Fintype.card_congr e
  have hd := Fintype.card_congr (Equiv.sumCompl P)
  rw [Fintype.card_sum, Fintype.card_fin] at hd
  have hj (x : I m → Bool) : walshTransform x j = ∑ t, pm (twist k x t) * w t := by
    unfold walshTransform
    apply Finset.sum_congr rfl
    intro t _
    change pm (x t) * walshEntry j t = pm (twist k x t) * w t
    rw [twist_val]
    unfold w
    linear_combination -(pm (x t) * walshEntry j t) * row_sq k t
  let f (x : I m → Bool) := tie (∑ t, pm (x t)) * tie (∑ t, pm (x t) * w t)
  have he : (fun x => tie (walshTransform x k) * tie (walshTransform x j)) = (fun x => f (twist k x)) := by
    funext x; rw [hj, wtwist k]
  rw [he, avg_equiv (twist k) f]
  unfold f
  rw [pair_walk P w hp, walk (α := {a // P a}) n (by omega), walk (α := {a // ¬P a}) n (by omega), pow_two]

noncomputable def stat {α : Type} [Fintype α] (x : α → Bool) : ℝ := ∑ i, (if x i then 1 else -1)
noncomputable def svec {m : ℕ} (x : I m → Bool) (k : I m) : Bool := decide (0 ≤ walshTransform x k)
lemma stat_svec {m : ℕ} (x : I m → Bool) : stat (svec x) = ∑ k, sc (walshTransform x k) := by simp [stat, svec, sc]

lemma wmean {m n : ℕ} (hn : 2^m = 4*n) :
    avg (fun x : I m → Bool => if x (zeroI m) = true then stat (svec x) else 0) = (↑(2^m : ℕ):ℝ) * p (2*n) := by
  have hc : Fintype.card (I m) = 2*(2*n) := by simp only [Fintype.card_fin]; omega
  have hp (k : I m) : avg (fun x => if x (zeroI m) = true then sc (walshTransform x k) else 0) = p (2*n) := by
    let f (y : I m → Bool) := if y (zeroI m) = true then sc (∑ t, pm (y t)) else 0
    have he : (fun x => if x (zeroI m) = true then sc (walshTransform x k) else 0) = (fun x => f (twist k x)) := by
      funext x; unfold f; rw [twist_zero, ← wtwist]
    rw [he, avg_equiv (twist k) f]
    unfold f
    rw [mean_walk (zeroI m) _ (fun _ => rfl) (by refine ⟨2*n, ?_⟩; omega), walk (2*n) hc]
  simp only [stat_svec]
  have he (x : I m → Bool) : (if x (zeroI m) = true then ∑ k, sc (walshTransform x k) else 0) = ∑ k, if x (zeroI m) = true then sc (walshTransform x k) else 0 := by
    by_cases h : x (zeroI m) = true
    · simp only [if_pos h]
    · simp only [if_neg h, Finset.sum_const_zero]
  simp only [he, avg_sum, hp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma wmoment {m n : ℕ} (hn : 2^m = 4*n) :
    avg (fun x : I m → Bool => stat (svec x)^2) ≤ 8 * (↑(2^m : ℕ):ℝ) := by
  classical
  let N : ℝ := (↑(2^m : ℕ):ℝ)
  have hN : 0 < N := by dsimp [N]; positivity
  let F (x : I m → Bool) (k : I m) := oddsc (walshTransform x k)
  let G (x : I m → Bool) (k : I m) := tie (walshTransform x k)
  have hf : avg (fun x => (∑ k, F x k)^2) ≤ N := by
    rw [avg_sq_sum]
    calc
      _ ≤ ∑ k : I m, ∑ j : I m, (if j = k then 1 else 0) := by
        apply Finset.sum_le_sum; intro k _; apply Finset.sum_le_sum; intro j _
        by_cases h : j = k
        · subst j; rw [if_pos rfl, ← avg_const (α := I m → Bool) 1]
          apply avg_le; intro x; dsimp [F, oddsc, sc, tie]; split <;> split <;> first | omega | norm_num
        · rw [if_neg h, odd_pair (Ne.symm h)]
      _ = N := by simp [N]
  have hu : p n ^ 2 ≤ 2/N := by
    apply (le_div_iff₀ hN).2
    dsimp [N]; rw [hn]; push_cast
    nlinarith [(p_bounds n).2.1, sq_nonneg (p n)]
  have hg : avg (fun x => (∑ k, G x k)^2) ≤ 3*N := by
    rw [avg_sq_sum]
    calc
      _ ≤ ∑ k : I m, ∑ j : I m, ((if j = k then 1 else 0) + 2/N) := by
        apply Finset.sum_le_sum; intro k _; apply Finset.sum_le_sum; intro j _
        by_cases h : j = k
        · subst j; rw [if_pos rfl]
          calc
            _ ≤ (1:ℝ) := by
              rw [← avg_const (α := I m → Bool) 1]
              apply avg_le; intro x; dsimp [G, tie]; split <;> norm_num
            _ ≤ _ := le_add_of_nonneg_right (by positivity)
        · change avg (fun x => tie (walshTransform x k) * tie (walshTransform x j)) ≤ _
          rwa [if_neg h, zero_add, zero_pair (Ne.symm h) n hn]
      _ = 3*N := by
        have hc : (Fintype.card (I m) : ℝ) = N := by simp only [N, Fintype.card_fin]
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc]
        field_simp
        <;> ring
  have hh : avg (fun x : I m → Bool => stat (svec x)^2) ≤ avg (fun x => 2*((∑ k, F x k)^2+(∑ k, G x k)^2)) := by
    apply avg_le; intro x
    have he : stat (svec x) = (∑ k, F x k) + ∑ k, G x k := by
      rw [stat_svec, ← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro k _; simp [F, G, oddsc]
    rw [he]; nlinarith [sq_nonneg ((∑ k, F x k)-(∑ k, G x k))]
  rw [avg_mul, avg_add] at hh
  change _ ≤ 8*N
  linarith only [hh, hf, hg]

lemma stat_max {α : Type} [Fintype α] [DecidableEq α] : avg (fun y : α → Bool => max (stat y) 0) ^ 2 ≤ (Fintype.card α : ℝ)/4 := by
  let F (y : α → Bool) (i : α) : ℝ := if y i then 1 else -1
  have hf (j k : α) (h : j ≠ k) : avg (fun y => F y j * F y k) = 0 := by
    apply avg_anti (flip (fun i => decide (i = j)))
    intro y
    change (if (y j ^^ decide (j = j)) then (1:ℝ) else -1) * (if (y k ^^ decide (k = j)) then (1:ℝ) else -1) = _
    cases hj : y j <;> cases hk : y k <;> norm_num [F, hj, hk, Ne.symm h]
  have hf' (j : α) : avg (fun y => F y j * F y j) = 1 := by
    rw [← avg_const (α := α → Bool) 1]
    congr 1; funext y; cases h : y j <;> norm_num [F, h]
  have H : avg (fun y : α → Bool => (stat y)^2) = Fintype.card α := by
    change avg (fun y => (∑ j, F y j)^2) = _
    rw [avg_sq_sum]
    have E (j k : α) : avg (fun y => F y j * F y k) = if k = j then 1 else 0 := by
      by_cases h : k = j
      · subst k; simp [hf']
      · simp [h, hf _ _ (Ne.symm h)]
    simp [E]
  have hzero : avg (stat (α := α)) = 0 := by
    apply avg_anti (flip (fun _ => true))
    intro y; unfold stat; rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro i _
    change (if y i ^^ true then (1:ℝ) else -1) = -(if y i then 1 else -1)
    cases y i <;> norm_num
  have he (y : α → Bool) : max (stat y) 0 = (1/2) * (stat y + |stat y|) := by
    rcases le_total 0 (stat y) with h|h
    · rw [max_eq_left h, abs_of_nonneg h]; ring
    · rw [max_eq_right h, abs_of_nonpos h]; ring
  simp only [he, avg_mul, avg_add, hzero, zero_add]
  have hc := avg_cs (fun _ : α → Bool => 1) (fun y => |stat y|)
  simp only [one_mul, one_pow, avg_const, sq_abs, H] at hc
  nlinarith

lemma card_split {α : Type} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x => ¬p x).card = s.card := by
  classical
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  · rw [Finset.disjoint_left]; intro x hx hy; exact (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hx).2

lemma loss_mass (d : List Bool → List Bool) (m : ℕ) :
    avg (fun x : I m → Bool => if x (zeroI m) = true ∧ d (signWord x) ≠ List.ofFn x then 1 else 0) = (1 - successProbability d m) / 2 := by
  classical
  let U : Finset (I m → Bool) := Finset.univ
  let A := U.filter (fun x => x (zeroI m) = true)
  let B := U.filter (fun x => ¬ x (zeroI m) = true)
  let G := A.filter (fun x => d (signWord x) = List.ofFn x)
  let L := A.filter (fun x => d (signWord x) ≠ List.ofFn x)
  have hAB : A.card = B.card := by
    apply Finset.card_bij (fun x _ i => !x i)
    · intro x hx; have h := (Finset.mem_filter.mp hx).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change (!x (zeroI m)) ≠ true; rw [h]; decide⟩
    · intro x hx y hy he; funext i
      have hh := congrArg Bool.not (congrFun he i)
      simpa only [Bool.not_not] using hh
    · intro y hy
      have h := (Finset.mem_filter.mp hy).2
      refine ⟨fun i => !y i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by funext i; simp⟩
      cases hy0 : y (zeroI m) <;> simp_all
  have hA : A.card + A.card = Fintype.card (I m → Bool) := by
    nth_rw 2 [hAB]
    exact card_split U (fun x => x (zeroI m) = true)
  have hL : G.card + L.card = A.card := card_split _ _
  have hpos : (A.card : ℝ) ≠ 0 := by
    have : 0 < A.card := Finset.card_pos.mpr ⟨fun _ => true, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    positivity
  have hf : U.filter (fun x => x (zeroI m) = true ∧ d (signWord x) ≠ List.ofFn x) = L := by
    ext; simp only [L, A, Finset.mem_filter]; tauto
  unfold avg
  rw [Finset.sum_boole]
  change (↑(U.filter _).card : ℝ) / _ = _
  rw [hf, ← hA]
  change (L.card : ℝ) / (↑(A.card + A.card) : ℝ) = (1 - (G.card : ℝ) / A.card) / 2
  push_cast
  have he := congrArg (fun k : ℕ => (k : ℝ)) hL
  push_cast at he
  field_simp
  linarith

lemma success_mass (d : List Bool → List Bool) (m : ℕ) :
    avg (fun x : I m → Bool => if x (zeroI m) = true ∧ d (signWord x) = List.ofFn x then stat (svec x) else 0) ≤ avg (fun y : I m → Bool => max (stat y) 0) := by
  classical
  unfold avg
  apply div_le_div_of_nonneg_right _ (by positivity)
  let G := Finset.univ.filter (fun x : I m → Bool => x (zeroI m) = true ∧ d (signWord x) = List.ofFn x)
  have hi : Set.InjOn (svec (m := m)) ↑G := by
    intro x hx y hy h
    have hx' := (Finset.mem_filter.mp hx).2.2
    have hy' := (Finset.mem_filter.mp hy).2.2
    have he : signWord x = signWord y := congrArg List.ofFn h
    rw [he, hy'] at hx'
    exact List.ofFn_injective hx'.symm
  rw [← Finset.sum_filter]
  change (∑ x ∈ G, stat (svec x)) ≤ _
  calc
    _ ≤ ∑ x ∈ G, max (stat (svec x)) 0 := Finset.sum_le_sum (fun _ _ => le_max_left _ _)
    _ = ∑ y ∈ G.image svec, max (stat y) 0 := by rw [Finset.sum_image hi]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => le_max_right _ _)

lemma partition_score (h p : Prop) [Decidable h] [Decidable p] (t : ℝ) :
    (if h then t else 0) = (if h ∧ ¬ p then (1:ℝ) else 0) * t + (if h ∧ p then t else 0) := by
  by_cases hx : h <;> by_cases hp : p <;> simp [hx, hp]

lemma bound (d : List Bool → List Bool) (m n : ℕ) (hn : 2^m = 4*n) (hn0 : n ≠ 0) :
    successProbability d m ≤ 1 - 1/512 := by
  classical
  by_contra! hsucc
  let N : ℝ := (↑(2^m : ℕ):ℝ)
  have hN : 0 < N := by dsimp [N]; positivity
  let v (x : I m → Bool) := stat (svec x)
  let L (x : I m → Bool) : ℝ := if x (zeroI m) = true ∧ d (signWord x) ≠ List.ofFn x then 1 else 0
  let A := avg (fun x => L x * v x)
  let B := avg (fun y : I m → Bool => max (stat y) 0)
  let C := N * p (2*n)
  have hC : 0 ≤ C := mul_nonneg hN.le (p_bounds _).1
  have hC2 : N/2 ≤ C^2 := by
    have hl := (p_bounds (2*n)).2.2 (by omega)
    push_cast at hl
    have hnR : N = 4*(n:ℝ) := by dsimp [N]; rw [hn]; push_cast; rfl
    have H := mul_le_mul_of_nonneg_left hl (show 0 ≤ N/2 by positivity)
    dsimp [C]; rw [hnR] at H ⊢; nlinarith only [H]
  have hC0 : 0 < C := by by_contra! hh; have : C = 0 := le_antisymm hh hC; rw [this] at hC2; nlinarith
  have hB2 : B^2 ≤ N/4 := by simpa only [B, N, Fintype.card_fin] using stat_max (α := I m)
  have hA2 : A^2 ≤ N/128 := by
    have hL2 (x : I m → Bool) : L x ^ 2 = L x := by unfold L; split <;> norm_num
    have hL : avg L = (1 - successProbability d m)/2 := loss_mass d m
    have hh : avg L ≤ 1/1024 := by rw [hL]; linarith
    have hz : 0 ≤ avg (fun x => v x ^ 2) := by unfold avg; positivity
    calc
      _ ≤ (avg L) * avg (fun x => v x ^ 2) := by simpa only [A, hL2] using avg_cs L v
      _ ≤ (1/1024) * (8*N) := mul_le_mul hh (wmoment hn) hz (by norm_num)
      _ = _ := by ring
  have hB : B ≤ (3/4)*C := by
    by_contra! h
    have hb := mul_self_lt_mul_self (show 0 ≤ (3/4)*C by positivity) h
    nlinarith only [hb, hB2, hC2, hN]
  have hA : A ≤ (1/8)*C := by
    by_contra! h
    have ha := mul_self_lt_mul_self (show 0 ≤ (1/8)*C by positivity) h
    nlinarith only [ha, hA2, hC2]
  have hCB : C ≤ A+B := by
    have he : avg (fun x => if x (zeroI m) = true then v x else 0) =
        avg (fun x => L x * v x + (if x (zeroI m) = true ∧ d (signWord x) = List.ofFn x then v x else 0)) := by
      congr 1; funext x
      exact partition_score (x (zeroI m) = true) (d (signWord x) = List.ofFn x) (v x)
    rw [wmean hn, avg_add] at he
    exact he.le.trans (add_le_add (le_refl A) (success_mass d m))
  linarith

end OMA.WalshProof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_512654.main) := by
  rintro ⟨d, _, ht⟩
  have H : ∀ᶠ m : ℕ in Filter.atTop, 1 - (1/512 : ℝ) < successProbability d m :=
    ht.eventually (show Set.Ioi (1 - (1/512 : ℝ)) ∈ nhds (1 : ℝ) from Ioi_mem_nhds (by norm_num))
  obtain ⟨b, hb⟩ := Filter.eventually_atTop.mp H
  have h := hb (b+2) (by omega)
  have hn : 2^(b+2) = 4*2^b := by rw [pow_add]; norm_num; omega
  exact (not_lt_of_ge (OMA.WalshProof.bound d (b+2) (2^b) hn (by positivity))) h
