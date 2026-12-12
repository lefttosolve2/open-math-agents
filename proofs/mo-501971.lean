import OMAStatements.S_mo_501971

open OMA.S_mo_501971

private def sumList {α : Type} (l : List α) (f : α → Int) : Int :=
  l.foldl (fun acc x => acc + f x) 0

private theorem foldl_add_shift {α : Type} (l : List α) (f : α → Int) (init : Int) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [ih (init + f x), ih (f x), Int.add_assoc]

private theorem sumList_nil {α : Type} (f : α → Int) : sumList [] f = 0 := rfl

private theorem sumList_cons {α : Type} (x : α) (xs : List α) (f : α → Int) :
    sumList (x :: xs) f = f x + sumList xs f := by
  simp only [sumList, List.foldl_cons, Int.zero_add]
  exact foldl_add_shift xs f (f x)

private theorem sumList_congr {α : Type} {l : List α} {f g : α → Int}
    (h : ∀ x ∈ l, f x = g x) : sumList l f = sumList l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [sumList_cons, sumList_cons, h x List.mem_cons_self,
        ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

private theorem sumList_add {α : Type} (l : List α) (f g : α → Int) :
    sumList l (fun x => f x + g x) = sumList l f + sumList l g := by
  induction l with
  | nil => simp [sumList_nil]
  | cons x xs ih =>
    rw [sumList_cons, sumList_cons, sumList_cons, ih]
    omega

private theorem sumList_sub {α : Type} (l : List α) (f g : α → Int) :
    sumList l (fun x => f x - g x) = sumList l f - sumList l g := by
  induction l with
  | nil => simp [sumList_nil]
  | cons x xs ih =>
    rw [sumList_cons, sumList_cons, sumList_cons, ih]
    omega

private theorem sumList_mul_left {α : Type} (l : List α) (c : Int) (f : α → Int) :
    c * sumList l f = sumList l (fun x => c * f x) := by
  induction l with
  | nil => simp [sumList_nil]
  | cons x xs ih =>
    rw [sumList_cons, sumList_cons, Int.mul_add, ih]

private theorem sumList_mul_right {α : Type} (l : List α) (f : α → Int) (c : Int) :
    sumList l f * c = sumList l (fun x => f x * c) := by
  induction l with
  | nil => simp [sumList_nil]
  | cons x xs ih =>
    rw [sumList_cons, sumList_cons, Int.add_mul, ih]

private theorem sumList_nonneg {α : Type} {l : List α} {f : α → Int}
    (h : ∀ x ∈ l, 0 ≤ f x) : 0 ≤ sumList l f := by
  induction l with
  | nil => simp [sumList_nil]
  | cons x xs ih =>
    rw [sumList_cons]
    have hx := h x List.mem_cons_self
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    omega

private theorem sumList_le {α : Type} {l : List α} {f g : α → Int}
    (h : ∀ x ∈ l, f x ≤ g x) : sumList l f ≤ sumList l g := by
  induction l with
  | nil => simp [sumList_nil]
  | cons x xs ih =>
    rw [sumList_cons, sumList_cons]
    have hx := h x List.mem_cons_self
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    omega

private theorem sumList_pos_of_mem {α : Type} {l : List α} {f : α → Int}
    (hnonneg : ∀ x ∈ l, 0 ≤ f x) {x₀ : α} (hmem : x₀ ∈ l) (hpos : 0 < f x₀) :
    0 < sumList l f := by
  induction l with
  | nil => cases hmem
  | cons x xs ih =>
    rw [sumList_cons]
    have hxs_nonneg : 0 ≤ sumList xs f :=
      sumList_nonneg (fun y hy => hnonneg y (List.mem_cons_of_mem x hy))
    have hx_nonneg : 0 ≤ f x := hnonneg x List.mem_cons_self
    cases List.mem_cons.mp hmem with
    | inl heq =>
      rw [heq] at hpos
      omega
    | inr htail =>
      have htail_pos := ih (fun y hy => hnonneg y (List.mem_cons_of_mem x hy)) htail
      omega

private theorem sumList_single_le {α : Type} {l : List α} {f : α → Int}
    (hnonneg : ∀ x ∈ l, 0 ≤ f x) {x₀ : α} (hmem : x₀ ∈ l) :
    f x₀ ≤ sumList l f := by
  induction l with
  | nil => cases hmem
  | cons x xs ih =>
    rw [sumList_cons]
    have hxs_nonneg : 0 ≤ sumList xs f :=
      sumList_nonneg (fun y hy => hnonneg y (List.mem_cons_of_mem x hy))
    have hx_nonneg : 0 ≤ f x := hnonneg x List.mem_cons_self
    cases List.mem_cons.mp hmem with
    | inl heq =>
      rw [heq]
      omega
    | inr htail =>
      have htail_le := ih (fun y hy => hnonneg y (List.mem_cons_of_mem x hy)) htail
      omega

private theorem sumList_eq_zero_iff {α : Type} {l : List α} {f : α → Int}
    (hnonneg : ∀ x ∈ l, 0 ≤ f x) :
    sumList l f = 0 ↔ ∀ x ∈ l, f x = 0 := by
  induction l with
  | nil => simp [sumList_nil]
  | cons x xs ih =>
    rw [sumList_cons]
    have hx : 0 ≤ f x := hnonneg x List.mem_cons_self
    have hxs_all : ∀ y ∈ xs, 0 ≤ f y := fun y hy => hnonneg y (List.mem_cons_of_mem x hy)
    have hxs : 0 ≤ sumList xs f := sumList_nonneg hxs_all
    constructor
    · intro h0 y hy
      have hx0 : f x = 0 := by omega
      have hxs0 : sumList xs f = 0 := by omega
      cases List.mem_cons.mp hy with
      | inl heq => rw [heq]; exact hx0
      | inr htail => exact (ih hxs_all).mp hxs0 y htail
    · intro hall
      have hx0 : f x = 0 := hall x List.mem_cons_self
      have hxs0 : sumList xs f = 0 :=
        (ih hxs_all).mpr (fun y hy => hall y (List.mem_cons_of_mem x hy))
      omega

private theorem sumList_comm {α β : Type} (l₁ : List α) (l₂ : List β) (f : α → β → Int) :
    sumList l₁ (fun x => sumList l₂ (fun y => f x y)) =
      sumList l₂ (fun y => sumList l₁ (fun x => f x y)) := by
  induction l₁ with
  | nil =>
    rw [sumList_nil]
    have h0 : sumList l₂ (fun _ => (0 : Int)) = 0 := by
      induction l₂ with
      | nil => rfl
      | cons y ys ihy => rw [sumList_cons, ihy]; rfl
    exact h0.symm
  | cons x xs ih =>
    rw [sumList_cons, ih]
    have hsplit : sumList l₂ (fun y => sumList (x :: xs) (fun x' => f x' y)) =
        sumList l₂ (fun y => f x y + sumList xs (fun x' => f x' y)) :=
      sumList_congr (fun y _ => sumList_cons x xs (fun x' => f x' y))
    rw [hsplit, sumList_add]

private theorem int_pow_pos {x : Int} (hx : 0 < x) : ∀ n : Nat, 0 < x ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Int.pow_succ]
    exact Int.mul_pos (int_pow_pos hx n) hx

private theorem int_pow_le_pow {x y : Int} (hx : 0 ≤ x) (hxy : x ≤ y) :
    ∀ n : Nat, x ^ n ≤ y ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Int.pow_succ, Int.pow_succ]
    have hxn : 0 ≤ x ^ n := by
      induction n with
      | zero => simp
      | succ k ihk => rw [Int.pow_succ]; exact Int.mul_nonneg ihk hx
    exact Int.mul_le_mul (int_pow_le_pow hx hxy n) hxy hx
      (Int.le_trans hxn (int_pow_le_pow hx hxy n))

private theorem wTerm_nonneg {N : Nat} (r a : Fin N → Nat) (R p q : Nat)
    (hp : 0 < p) (hq : 0 < q) (j : Fin N) : 0 ≤ wTerm r a R p q j := by
  unfold wTerm
  have hp' : (0 : Int) < (p : Int) := by omega
  have hq' : (0 : Int) < (q : Int) := by omega
  exact Int.mul_nonneg
    (Int.mul_nonneg (Int.natCast_nonneg (a j)) (Int.le_of_lt (int_pow_pos hp' _)))
    (Int.le_of_lt (int_pow_pos hq' _))

private theorem wTerm_pos {N : Nat} (r a : Fin N → Nat) (R p q : Nat)
    (hp : 0 < p) (hq : 0 < q) {j : Fin N} (haj : 0 < a j) : 0 < wTerm r a R p q j := by
  unfold wTerm
  have hp' : (0 : Int) < (p : Int) := by omega
  have hq' : (0 : Int) < (q : Int) := by omega
  have ha' : (0 : Int) < (a j : Int) := by omega
  exact Int.mul_pos (Int.mul_pos ha' (int_pow_pos hp' _)) (int_pow_pos hq' _)

private theorem kn_part1 {N R : Nat} (r a : Fin N → Nat)
    (hpos : ∃ j, 0 < a j) (p q : Nat) (hp : 0 < p) (hq : 0 < q) :
    0 < knNormSq N r a R p q ∧
    knMomentNum N r a R p q * knMomentNum N r a R p q ≤
      knSecondNum N r a R p q * knNormSq N r a R p q ∧
    (knMomentNum N r a R p q * knMomentNum N r a R p q =
      knSecondNum N r a R p q * knNormSq N r a R p q ↔
      ∀ j k : Fin N, 0 < a j → 0 < a k → r j = r k) := by
  let L : List (Fin N) := List.finRange N
  let W : Fin N → Int := wTerm r a R p q
  let S : Int := knNormSq N r a R p q
  let M : Int := knMomentNum N r a R p q
  let Q : Int := knSecondNum N r a R p q
  have hS_pos : 0 < S := by
    rcases hpos with ⟨j₀, hj₀⟩
    exact sumList_pos_of_mem (fun j _ => wTerm_nonneg r a R p q hp hq j)
      (List.mem_finRange j₀) (wTerm_pos r a R p q hp hq hj₀)
  have hlagrange : 2 * (Q * S - M * M) =
      sumList L (fun j => sumList L (fun k =>
        W j * W k * ((r j : Int) - (r k : Int)) * ((r j : Int) - (r k : Int)))) := by
    have hterm : ∀ j k : Fin N,
        W j * W k * ((r j : Int) - (r k : Int)) * ((r j : Int) - (r k : Int)) =
          ((r j : Int) * (r j : Int) * W j) * W k + W j * ((r k : Int) * (r k : Int) * W k) -
            2 * (((r j : Int) * W j) * ((r k : Int) * W k)) := by
      intro j k
      have h1 : ((r j : Int) - (r k : Int)) * ((r j : Int) - (r k : Int)) =
          (r j : Int) * (r j : Int) + (r k : Int) * (r k : Int) - 2 * ((r j : Int) * (r k : Int)) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
        have hcomm : (r k : Int) * (r j : Int) = (r j : Int) * (r k : Int) := Int.mul_comm _ _
        rw [hcomm]
        omega
      rw [Int.mul_assoc (W j * W k), h1, Int.mul_sub, Int.mul_add]
      have ha : W j * W k * ((r j : Int) * (r j : Int)) =
          ((r j : Int) * (r j : Int) * W j) * W k := by ac_rfl
      have hb : W j * W k * ((r k : Int) * (r k : Int)) =
          W j * ((r k : Int) * (r k : Int) * W k) := by ac_rfl
      have hc : W j * W k * (2 * ((r j : Int) * (r k : Int))) =
          2 * (((r j : Int) * W j) * ((r k : Int) * W k)) := by ac_rfl
      rw [ha, hb, hc]
    have hsum_eq : sumList L (fun j => sumList L (fun k =>
        W j * W k * ((r j : Int) - (r k : Int)) * ((r j : Int) - (r k : Int)))) =
        sumList L (fun j => sumList L (fun k =>
          ((r j : Int) * (r j : Int) * W j) * W k + W j * ((r k : Int) * (r k : Int) * W k) -
            2 * (((r j : Int) * W j) * ((r k : Int) * W k)))) :=
      sumList_congr (fun j _ => sumList_congr (fun k _ => hterm j k))
    rw [hsum_eq]
    have hsplit : sumList L (fun j => sumList L (fun k =>
        ((r j : Int) * (r j : Int) * W j) * W k + W j * ((r k : Int) * (r k : Int) * W k) -
          2 * (((r j : Int) * W j) * ((r k : Int) * W k)))) =
        sumList L (fun j => sumList L (fun k => ((r j : Int) * (r j : Int) * W j) * W k)) +
        sumList L (fun j => sumList L (fun k => W j * ((r k : Int) * (r k : Int) * W k))) -
        sumList L (fun j => sumList L (fun k => 2 * (((r j : Int) * W j) * ((r k : Int) * W k)))) := by
      have h1 : ∀ j, sumList L (fun k =>
          ((r j : Int) * (r j : Int) * W j) * W k + W j * ((r k : Int) * (r k : Int) * W k) -
            2 * (((r j : Int) * W j) * ((r k : Int) * W k))) =
          (sumList L (fun k => ((r j : Int) * (r j : Int) * W j) * W k) +
            sumList L (fun k => W j * ((r k : Int) * (r k : Int) * W k))) -
          sumList L (fun k => 2 * (((r j : Int) * W j) * ((r k : Int) * W k))) := by
        intro j
        rw [sumList_sub, sumList_add]
      rw [sumList_congr (fun j _ => h1 j), sumList_sub, sumList_add]
    rw [hsplit]
    have hA : sumList L (fun j => sumList L (fun k => ((r j : Int) * (r j : Int) * W j) * W k)) =
        Q * S := by
      have h1 := sumList_congr (l := L) (fun j _ =>
        (sumList_mul_left L ((r j : Int) * (r j : Int) * W j) W).symm)
      rw [h1, ← sumList_mul_right L (fun j => (r j : Int) * (r j : Int) * W j) (sumList L W)]
      rfl
    have hB : sumList L (fun j => sumList L (fun k => W j * ((r k : Int) * (r k : Int) * W k))) =
        S * Q := by
      have h1 := sumList_congr (l := L) (fun j _ =>
        (sumList_mul_left L (W j) (fun k => (r k : Int) * (r k : Int) * W k)).symm)
      rw [h1, ← sumList_mul_right L W (sumList L (fun k => (r k : Int) * (r k : Int) * W k))]
      rfl
    have hC : sumList L (fun j => sumList L (fun k => 2 * (((r j : Int) * W j) * ((r k : Int) * W k)))) =
        2 * (M * M) := by
      have h1 := sumList_congr (l := L) (fun j _ =>
        (sumList_mul_left L 2 (fun k => ((r j : Int) * W j) * ((r k : Int) * W k))).symm)
      rw [h1, ← sumList_mul_left L 2]
      congr 1
      have h2 := sumList_congr (l := L) (fun j _ =>
        (sumList_mul_left L ((r j : Int) * W j) (fun k => (r k : Int) * W k)).symm)
      rw [h2, ← sumList_mul_right L (fun j => (r j : Int) * W j) (sumList L (fun k => (r k : Int) * W k))]
      rfl
    rw [hA, hB, hC, Int.mul_comm S Q]
    omega
  have hterm_nonneg : ∀ j k : Fin N,
      0 ≤ W j * W k * ((r j : Int) - (r k : Int)) * ((r j : Int) - (r k : Int)) := by
    intro j k
    rw [Int.mul_assoc (W j * W k)]
    have hsq : 0 ≤ ((r j : Int) - (r k : Int)) * ((r j : Int) - (r k : Int)) := by
      by_cases h : 0 ≤ (r j : Int) - (r k : Int)
      · exact Int.mul_nonneg h h
      · have hle : (r j : Int) - (r k : Int) ≤ 0 := by omega
        exact Int.mul_nonneg_of_nonpos_of_nonpos hle hle
    exact Int.mul_nonneg
      (Int.mul_nonneg (wTerm_nonneg r a R p q hp hq j) (wTerm_nonneg r a R p q hp hq k)) hsq
  have h2nonneg : 0 ≤ 2 * (Q * S - M * M) := by
    rw [hlagrange]
    exact sumList_nonneg (fun j _ => sumList_nonneg (fun k _ => hterm_nonneg j k))
  refine ⟨hS_pos, ?_, ?_⟩
  · show M * M ≤ Q * S
    omega
  · constructor
    · intro heq j k hj hk
      have heq' : M * M = Q * S := heq
      have h0 : sumList L (fun j' => sumList L (fun k' =>
          W j' * W k' * ((r j' : Int) - (r k' : Int)) * ((r j' : Int) - (r k' : Int)))) = 0 := by
        rw [← hlagrange, heq']
        omega
      have houter := (sumList_eq_zero_iff (fun j' _ =>
        sumList_nonneg (fun k' _ => hterm_nonneg j' k'))).mp h0 j (List.mem_finRange j)
      have hinner := (sumList_eq_zero_iff (fun k' _ =>
        hterm_nonneg j k')).mp houter k (List.mem_finRange k)
      have hWpos : 0 < W j * W k :=
        Int.mul_pos (wTerm_pos r a R p q hp hq hj) (wTerm_pos r a R p q hp hq hk)
      rw [Int.mul_assoc (W j * W k)] at hinner
      have hsq0 : ((r j : Int) - (r k : Int)) * ((r j : Int) - (r k : Int)) = 0 := by
        rcases Int.mul_eq_zero.mp hinner with hW0 | hsq0
        · omega
        · exact hsq0
      rcases Int.mul_eq_zero.mp hsq0 with hd0 | hd0 <;> omega
    · intro hsame
      have h0 : sumList L (fun j => sumList L (fun k =>
          W j * W k * ((r j : Int) - (r k : Int)) * ((r j : Int) - (r k : Int)))) = 0 := by
        refine (sumList_eq_zero_iff (fun j _ =>
          sumList_nonneg (fun k _ => hterm_nonneg j k))).mpr (fun j _ => ?_)
        refine (sumList_eq_zero_iff (fun k _ => hterm_nonneg j k)).mpr (fun k _ => ?_)
        by_cases hj : 0 < a j
        · by_cases hk : 0 < a k
          · rw [hsame j k hj hk, Int.sub_self, Int.mul_zero]
          · have hak : a k = 0 := by omega
            have hWk : W k = 0 := by simp [W, wTerm, hak]
            rw [hWk, Int.mul_zero, Int.zero_mul, Int.zero_mul]
        · have haj : a j = 0 := by omega
          have hWj : W j = 0 := by simp [W, wTerm, haj]
          rw [hWj, Int.zero_mul, Int.zero_mul, Int.zero_mul]
      rw [← hlagrange] at h0
      show M * M = Q * S
      omega

private theorem pow_cross_le {p₁ q₁ p₂ q₂ R rj rk : Nat}
    (hp₁ : 0 < p₁) (hq₁ : 0 < q₁) (hp₂ : 0 < p₂) (hq₂ : 0 < q₂)
    (hcross : p₁ * q₂ ≤ p₂ * q₁) (hrkj : rk ≤ rj) (hrjR : rj ≤ R) :
    ((p₂ : Int) ^ (2 * rk) * (q₂ : Int) ^ (2 * (R - rk))) *
      ((p₁ : Int) ^ (2 * rj) * (q₁ : Int) ^ (2 * (R - rj))) ≤
    ((p₂ : Int) ^ (2 * rj) * (q₂ : Int) ^ (2 * (R - rj))) *
      ((p₁ : Int) ^ (2 * rk) * (q₁ : Int) ^ (2 * (R - rk))) := by
  let d : Nat := rj - rk
  have hrj : 2 * rj = 2 * rk + 2 * d := by omega
  have hrkR : 2 * (R - rk) = 2 * (R - rj) + 2 * d := by omega
  rw [hrj, hrkR, Int.pow_add, Int.pow_add, Int.pow_add, Int.pow_add]
  let C : Int := ((p₂ : Int) ^ (2 * rk) * (q₂ : Int) ^ (2 * (R - rj))) *
      ((p₁ : Int) ^ (2 * rk) * (q₁ : Int) ^ (2 * (R - rj)))
  have hC : 0 ≤ C := by
    have h1 := Int.le_of_lt (int_pow_pos (by omega : (0 : Int) < (p₂ : Int)) (2 * rk))
    have h2 := Int.le_of_lt (int_pow_pos (by omega : (0 : Int) < (q₂ : Int)) (2 * (R - rj)))
    have h3 := Int.le_of_lt (int_pow_pos (by omega : (0 : Int) < (p₁ : Int)) (2 * rk))
    have h4 := Int.le_of_lt (int_pow_pos (by omega : (0 : Int) < (q₁ : Int)) (2 * (R - rj)))
    exact Int.mul_nonneg (Int.mul_nonneg h1 h2) (Int.mul_nonneg h3 h4)
  have hL : ((p₂ : Int) ^ (2 * rk) * ((q₂ : Int) ^ (2 * (R - rj)) * (q₂ : Int) ^ (2 * d))) *
      (((p₁ : Int) ^ (2 * rk) * (p₁ : Int) ^ (2 * d)) * (q₁ : Int) ^ (2 * (R - rj))) =
      C * ((p₁ : Int) * (q₂ : Int)) ^ (2 * d) := by
    rw [Int.mul_pow]
    change ((p₂ : Int) ^ (2 * rk) * ((q₂ : Int) ^ (2 * (R - rj)) * (q₂ : Int) ^ (2 * d))) *
      (((p₁ : Int) ^ (2 * rk) * (p₁ : Int) ^ (2 * d)) * (q₁ : Int) ^ (2 * (R - rj))) =
      (((p₂ : Int) ^ (2 * rk) * (q₂ : Int) ^ (2 * (R - rj))) *
        ((p₁ : Int) ^ (2 * rk) * (q₁ : Int) ^ (2 * (R - rj)))) *
      ((p₁ : Int) ^ (2 * d) * (q₂ : Int) ^ (2 * d))
    ac_rfl
  have hR : (((p₂ : Int) ^ (2 * rk) * (p₂ : Int) ^ (2 * d)) * (q₂ : Int) ^ (2 * (R - rj))) *
      ((p₁ : Int) ^ (2 * rk) * ((q₁ : Int) ^ (2 * (R - rj)) * (q₁ : Int) ^ (2 * d))) =
      C * ((p₂ : Int) * (q₁ : Int)) ^ (2 * d) := by
    rw [Int.mul_pow]
    change (((p₂ : Int) ^ (2 * rk) * (p₂ : Int) ^ (2 * d)) * (q₂ : Int) ^ (2 * (R - rj))) *
      ((p₁ : Int) ^ (2 * rk) * ((q₁ : Int) ^ (2 * (R - rj)) * (q₁ : Int) ^ (2 * d))) =
      (((p₂ : Int) ^ (2 * rk) * (q₂ : Int) ^ (2 * (R - rj))) *
        ((p₁ : Int) ^ (2 * rk) * (q₁ : Int) ^ (2 * (R - rj)))) *
      ((p₂ : Int) ^ (2 * d) * (q₁ : Int) ^ (2 * d))
    ac_rfl
  rw [hL, hR]
  have hbase : (p₁ : Int) * (q₂ : Int) ≤ (p₂ : Int) * (q₁ : Int) := by
    simpa only [Int.natCast_mul] using Int.ofNat_le.mpr hcross
  have hnonneg : 0 ≤ (p₁ : Int) * (q₂ : Int) :=
    Int.mul_nonneg (Int.natCast_nonneg p₁) (Int.natCast_nonneg q₂)
  exact Int.mul_le_mul_of_nonneg_left (int_pow_le_pow hnonneg hbase (2 * d)) hC

private theorem kn_mono {N R : Nat} (r a : Fin N → Nat) (hR : ∀ j, r j ≤ R)
    (p₁ q₁ p₂ q₂ : Nat) (hp₁ : 0 < p₁) (hq₁ : 0 < q₁) (hp₂ : 0 < p₂) (hq₂ : 0 < q₂)
    (hcross : p₁ * q₂ ≤ p₂ * q₁) :
    knMomentNum N r a R p₁ q₁ * knNormSq N r a R p₂ q₂ ≤
      knMomentNum N r a R p₂ q₂ * knNormSq N r a R p₁ q₁ := by
  let L : List (Fin N) := List.finRange N
  let P₁ : Fin N → Int := fun j => (p₁ : Int) ^ (2 * r j) * (q₁ : Int) ^ (2 * (R - r j))
  let P₂ : Fin N → Int := fun j => (p₂ : Int) ^ (2 * r j) * (q₂ : Int) ^ (2 * (R - r j))
  let M₁ : Int := knMomentNum N r a R p₁ q₁
  let M₂ : Int := knMomentNum N r a R p₂ q₂
  let N₁ : Int := knNormSq N r a R p₁ q₁
  let N₂ : Int := knNormSq N r a R p₂ q₂
  have hw1 : ∀ j, wTerm r a R p₁ q₁ j = (a j : Int) * P₁ j := fun j => by
    unfold wTerm; rw [Int.mul_assoc]
  have hw2 : ∀ j, wTerm r a R p₂ q₂ j = (a j : Int) * P₂ j := fun j => by
    unfold wTerm; rw [Int.mul_assoc]
  have hMN : M₂ * N₁ - M₁ * N₂ =
      sumList L (fun j => sumList L (fun k =>
        (a j : Int) * (a k : Int) * ((r j : Int) - (r k : Int)) * (P₂ j * P₁ k))) := by
    have h1 : M₂ * N₁ = sumList L (fun j => sumList L (fun k =>
        ((r j : Int) * wTerm r a R p₂ q₂ j) * wTerm r a R p₁ q₁ k)) := by
      change sumList L (fun j => (r j : Int) * wTerm r a R p₂ q₂ j) *
          sumList L (wTerm r a R p₁ q₁) = _
      rw [sumList_mul_right]
      exact sumList_congr (fun j _ => sumList_mul_left L _ _)
    have h2 : M₁ * N₂ = sumList L (fun j => sumList L (fun k =>
        wTerm r a R p₂ q₂ j * ((r k : Int) * wTerm r a R p₁ q₁ k))) := by
      rw [Int.mul_comm M₁ N₂]
      change sumList L (wTerm r a R p₂ q₂) *
          sumList L (fun k => (r k : Int) * wTerm r a R p₁ q₁ k) = _
      rw [sumList_mul_right]
      exact sumList_congr (fun j _ => sumList_mul_left L _ _)
    rw [h1, h2, ← sumList_sub]
    refine sumList_congr (fun j _ => ?_)
    rw [← sumList_sub]
    refine sumList_congr (fun k _ => ?_)
    rw [hw2 j, hw1 k, Int.mul_sub ((a j : Int) * (a k : Int)), Int.sub_mul]
    have ha1 : (r j : Int) * ((a j : Int) * P₂ j) * ((a k : Int) * P₁ k) =
        (a j : Int) * (a k : Int) * (r j : Int) * (P₂ j * P₁ k) := by ac_rfl
    have ha2 : (a j : Int) * P₂ j * ((r k : Int) * ((a k : Int) * P₁ k)) =
        (a j : Int) * (a k : Int) * (r k : Int) * (P₂ j * P₁ k) := by ac_rfl
    rw [ha1, ha2]
  have hswap : M₂ * N₁ - M₁ * N₂ =
      sumList L (fun j => sumList L (fun k =>
        (a j : Int) * (a k : Int) * ((r k : Int) - (r j : Int)) * (P₂ k * P₁ j))) := by
    rw [hMN, sumList_comm]
    refine sumList_congr (fun j _ => sumList_congr (fun k _ => ?_))
    rw [Int.mul_comm (a k : Int) (a j : Int)]
  have h2 : 2 * (M₂ * N₁ - M₁ * N₂) =
      sumList L (fun j => sumList L (fun k =>
        (a j : Int) * (a k : Int) * ((r j : Int) - (r k : Int)) * (P₂ j * P₁ k - P₂ k * P₁ j))) := by
    have htwo : 2 * (M₂ * N₁ - M₁ * N₂) = (M₂ * N₁ - M₁ * N₂) + (M₂ * N₁ - M₁ * N₂) := by omega
    rw [htwo]
    conv => lhs; arg 1; rw [hMN]
    conv => lhs; arg 2; rw [hswap]
    rw [← sumList_add]
    refine sumList_congr (fun j _ => ?_)
    rw [← sumList_add]
    refine sumList_congr (fun k _ => ?_)
    have hneg : (r k : Int) - (r j : Int) = -((r j : Int) - (r k : Int)) := by omega
    rw [hneg, Int.mul_neg, Int.neg_mul, ← Int.sub_eq_add_neg, ← Int.mul_sub]
  have h2nonneg : 0 ≤ 2 * (M₂ * N₁ - M₁ * N₂) := by
    rw [h2]
    refine sumList_nonneg (fun j _ => sumList_nonneg (fun k _ => ?_))
    rw [Int.mul_assoc ((a j : Int) * (a k : Int))]
    refine Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg (a j)) (Int.natCast_nonneg (a k))) ?_
    by_cases hkj : r k ≤ r j
    · have h1 : 0 ≤ (r j : Int) - (r k : Int) := by omega
      have h2 : 0 ≤ P₂ j * P₁ k - P₂ k * P₁ j :=
        Int.sub_nonneg.mpr (pow_cross_le hp₁ hq₁ hp₂ hq₂ hcross hkj (hR j))
      exact Int.mul_nonneg h1 h2
    · have hjk : r j ≤ r k := by omega
      have h1 : (r j : Int) - (r k : Int) ≤ 0 := by omega
      have h2 : P₂ j * P₁ k - P₂ k * P₁ j ≤ 0 :=
        (by have hle : P₂ j * P₁ k ≤ P₂ k * P₁ j := pow_cross_le hp₁ hq₁ hp₂ hq₂ hcross hjk (hR k); omega)
      exact Int.mul_nonneg_of_nonpos_of_nonpos h1 h2
  show M₁ * N₂ ≤ M₂ * N₁
  omega

private theorem kn_fixed {N R : Nat} (r a : Fin N → Nat) (r₀ : Nat)
    (hfix : ∀ j, 0 < a j → r j = r₀) (p q : Nat) :
    knMomentNum N r a R p q = (r₀ : Int) * knNormSq N r a R p q ∧
    -knMomentNum N r a R p q = -(r₀ : Int) * knNormSq N r a R p q := by
  have heq : knMomentNum N r a R p q = (r₀ : Int) * knNormSq N r a R p q := by
    change sumList (List.finRange N) (fun j => (r j : Int) * wTerm r a R p q j) =
      (r₀ : Int) * sumList (List.finRange N) (wTerm r a R p q)
    rw [sumList_mul_left]
    refine sumList_congr (fun j _ => ?_)
    by_cases hj : 0 < a j
    · rw [hfix j hj]
    · have haj : a j = 0 := by omega
      simp [wTerm, haj]
  refine ⟨heq, ?_⟩
  rw [heq, Int.neg_mul]

private theorem kn_limit {N R : Nat} (r a : Fin N → Nat) (hR : ∀ j, r j ≤ R)
    (rMin : Nat) (hmin : ∀ j, 0 < a j → rMin ≤ r j) (hex : ∃ j, 0 < a j ∧ r j = rMin) :
    (∀ p q : Nat, 0 < p → 0 < q →
      (rMin : Int) * knNormSq N r a R p q ≤ knMomentNum N r a R p q) ∧
    (∀ e₁ e₂ : Nat, 0 < e₁ → 0 < e₂ →
      ∃ D : Nat, 0 < D ∧
        ∀ p q : Nat, 0 < p → 0 < q → p * D < q →
          (e₂ : Int) * (knMomentNum N r a R p q - (rMin : Int) * knNormSq N r a R p q) <
            (e₁ : Int) * knNormSq N r a R p q) := by
  let L : List (Fin N) := List.finRange N
  constructor
  · intro p q hp hq
    change (rMin : Int) * sumList L (wTerm r a R p q) ≤
      sumList L (fun j => (r j : Int) * wTerm r a R p q j)
    rw [sumList_mul_left]
    refine sumList_le (fun j _ => ?_)
    by_cases hj : 0 < a j
    · exact Int.mul_le_mul_of_nonneg_right (by have := hmin j hj; omega)
        (wTerm_nonneg r a R p q hp hq j)
    · have haj : a j = 0 := by omega
      simp [wTerm, haj]
  · intro e₁ e₂ he₁ he₂
    rcases hex with ⟨j₀, hj₀, hr₀⟩
    let C : Nat := L.foldl (fun acc j => acc + (r j - rMin) * a j) 0
    have hC_eq : (C : Int) = sumList L (fun j => ((r j - rMin : Nat) : Int) * (a j : Int)) := by
      have hgen : ∀ (l : List (Fin N)) (init : Nat),
          ((l.foldl (fun acc j => acc + (r j - rMin) * a j) init : Nat) : Int) =
            l.foldl (fun acc j => acc + ((r j - rMin : Nat) : Int) * (a j : Int)) (init : Int) := by
        intro l
        induction l with
        | nil => intro init; rfl
        | cons x xs ih =>
          intro init
          simp only [List.foldl_cons]
          rw [ih (init + (r x - rMin) * a x), Int.natCast_add, Int.natCast_mul]
      exact hgen L 0
    let D : Nat := e₂ * C + 1
    refine ⟨D, by omega, fun p q hp hq hpDq => ?_⟩
    have hpq : p < q := by
      have h1 : p * 1 ≤ p * D := Nat.mul_le_mul_left p (by omega : 1 ≤ D)
      omega
    have hp_pos : (0 : Int) < (p : Int) := by omega
    have hq_pos : (0 : Int) < (q : Int) := by omega
    let B : Int := (p : Int) ^ (2 * rMin) * (q : Int) ^ (2 * (R - rMin))
    have hB_pos : 0 < B :=
      Int.mul_pos (int_pow_pos hp_pos _) (int_pow_pos hq_pos _)
    have hdiff_eq : knMomentNum N r a R p q - (rMin : Int) * knNormSq N r a R p q =
        sumList L (fun j => ((r j : Int) - (rMin : Int)) * wTerm r a R p q j) := by
      change sumList L (fun j => (r j : Int) * wTerm r a R p q j) -
        (rMin : Int) * sumList L (wTerm r a R p q) = _
      rw [sumList_mul_left, ← sumList_sub]
      refine sumList_congr (fun j _ => (Int.sub_mul _ _ _).symm)
    have hnum_q : (knMomentNum N r a R p q - (rMin : Int) * knNormSq N r a R p q) * (q : Int) ≤
        (C : Int) * (p : Int) * B := by
      rw [hdiff_eq, sumList_mul_right, hC_eq, sumList_mul_right, sumList_mul_right]
      refine sumList_le (fun j _ => ?_)
      by_cases hj : 0 < a j
      · have hle : rMin ≤ r j := hmin j hj
        by_cases hlt : rMin < r j
        · have hsub_cast : (r j : Int) - (rMin : Int) = ((r j - rMin : Nat) : Int) := by omega
          rw [hsub_cast]
          let d : Nat := r j - rMin
          have hrj : 2 * r j = 2 * rMin + (2 * d - 1) + 1 := by omega
          have hrMinR : 2 * (R - rMin) = 2 * (R - r j) + (2 * d - 1) + 1 := by
            have := hR j; omega
          have hpow_le : ((p : Int) ^ (2 * r j) * (q : Int) ^ (2 * (R - r j))) * (q : Int) ≤
              (p : Int) * B := by
            show ((p : Int) ^ (2 * r j) * (q : Int) ^ (2 * (R - r j))) * (q : Int) ≤
              (p : Int) * ((p : Int) ^ (2 * rMin) * (q : Int) ^ (2 * (R - rMin)))
            rw [hrj, hrMinR, Int.pow_add, Int.pow_add, Int.pow_add, Int.pow_add,
                Int.pow_one, Int.pow_one]
            have hstep : (p : Int) ^ (2 * d - 1) ≤ (q : Int) ^ (2 * d - 1) :=
              int_pow_le_pow (Int.natCast_nonneg p) (by omega) (2 * d - 1)
            have hF : 0 ≤ (p : Int) ^ (2 * rMin) * (q : Int) ^ (2 * (R - r j)) *
                ((p : Int) * (q : Int)) :=
              Int.mul_nonneg
                (Int.mul_nonneg (Int.le_of_lt (int_pow_pos hp_pos _))
                  (Int.le_of_lt (int_pow_pos hq_pos _)))
                (Int.mul_nonneg (Int.natCast_nonneg p) (Int.natCast_nonneg q))
            have hmul := Int.mul_le_mul_of_nonneg_left hstep hF
            have hL' : (p : Int) ^ (2 * rMin) * (q : Int) ^ (2 * (R - r j)) *
                ((p : Int) * (q : Int)) * (p : Int) ^ (2 * d - 1) =
                ((p : Int) ^ (2 * rMin) * (p : Int) ^ (2 * d - 1) * (p : Int) *
                  (q : Int) ^ (2 * (R - r j))) * (q : Int) := by ac_rfl
            have hR' : (p : Int) ^ (2 * rMin) * (q : Int) ^ (2 * (R - r j)) *
                ((p : Int) * (q : Int)) * (q : Int) ^ (2 * d - 1) =
                (p : Int) * ((p : Int) ^ (2 * rMin) *
                  ((q : Int) ^ (2 * (R - r j)) * (q : Int) ^ (2 * d - 1) * (q : Int))) := by ac_rfl
            rw [hL', hR'] at hmul
            exact hmul
          have hcoeff : 0 ≤ ((r j - rMin : Nat) : Int) * (a j : Int) :=
            Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
          have hgoal := Int.mul_le_mul_of_nonneg_left hpow_le hcoeff
          have hL1 : ((r j - rMin : Nat) : Int) * (a j : Int) *
              (((p : Int) ^ (2 * r j) * (q : Int) ^ (2 * (R - r j))) * (q : Int)) =
              ((r j - rMin : Nat) : Int) * wTerm r a R p q j * (q : Int) := by
            unfold wTerm
            ac_rfl
          have hR1 : ((r j - rMin : Nat) : Int) * (a j : Int) * ((p : Int) * B) =
              ((r j - rMin : Nat) : Int) * (a j : Int) * (p : Int) * B := by ac_rfl
          rw [hL1, hR1] at hgoal
          exact hgoal
        · have heq : r j = rMin := by omega
          rw [heq, Nat.sub_self]
          simp
      · have haj : a j = 0 := by omega
        simp [wTerm, haj]
    have he2C : (e₂ : Int) * ((C : Int) * (p : Int)) < (e₁ : Int) * (a j₀ : Int) * (q : Int) := by
      have h1 : e₂ * C * p < q := by
        have hstep : p * (e₂ * C) < p * D := Nat.mul_lt_mul_of_pos_left (by omega : e₂ * C < D) hp
        have hcomm : e₂ * C * p = p * (e₂ * C) := Nat.mul_comm _ _
        omega
      have h2 : 1 ≤ e₁ * a j₀ := Nat.mul_pos he₁ hj₀
      have h3 : q ≤ e₁ * a j₀ * q := by
        have := Nat.mul_le_mul_right q h2
        simpa [Nat.one_mul] using this
      have hnat : e₂ * C * p < e₁ * a j₀ * q := Nat.lt_of_lt_of_le h1 h3
      have hint : ((e₂ * C * p : Nat) : Int) < ((e₁ * a j₀ * q : Nat) : Int) :=
        Int.ofNat_lt.mpr hnat
      simpa only [Int.natCast_mul, Int.mul_assoc] using hint
    have hden_ge : (a j₀ : Int) * B ≤ knNormSq N r a R p q := by
      have hterm : (a j₀ : Int) * B = wTerm r a R p q j₀ := by
        unfold wTerm
        rw [hr₀, Int.mul_assoc]
      rw [hterm]
      exact sumList_single_le (fun j _ => wTerm_nonneg r a R p q hp hq j) (List.mem_finRange j₀)
    have hmul_lt : (e₂ : Int) * (knMomentNum N r a R p q - (rMin : Int) * knNormSq N r a R p q) * (q : Int) <
        (e₁ : Int) * knNormSq N r a R p q * (q : Int) := by
      have hstep1 : (e₂ : Int) * (knMomentNum N r a R p q - (rMin : Int) * knNormSq N r a R p q) * (q : Int) ≤
          (e₂ : Int) * ((C : Int) * (p : Int)) * B := by
        rw [Int.mul_assoc (e₂ : Int), Int.mul_assoc (e₂ : Int) ((C : Int) * (p : Int))]
        exact Int.mul_le_mul_of_nonneg_left hnum_q (Int.natCast_nonneg e₂)
      have hstep2 : (e₂ : Int) * ((C : Int) * (p : Int)) * B <
          (e₁ : Int) * (a j₀ : Int) * (q : Int) * B :=
        Int.mul_lt_mul_of_pos_right he2C hB_pos
      have hstep3 : (e₁ : Int) * (a j₀ : Int) * (q : Int) * B ≤
          (e₁ : Int) * knNormSq N r a R p q * (q : Int) := by
        have hre : (e₁ : Int) * (a j₀ : Int) * (q : Int) * B =
            ((e₁ : Int) * ((a j₀ : Int) * B)) * (q : Int) := by ac_rfl
        rw [hre]
        exact Int.mul_le_mul_of_nonneg_right
          (Int.mul_le_mul_of_nonneg_left hden_ge (Int.natCast_nonneg e₁))
          (Int.natCast_nonneg q)
      exact Int.lt_of_le_of_lt hstep1 (Int.lt_of_lt_of_le hstep2 hstep3)
    exact Int.lt_of_mul_lt_mul_right hmul_lt (Int.natCast_nonneg q)

private theorem factNat_pos : ∀ n : Nat, 0 < factNat n
  | 0 => by decide
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (factNat_pos n)

private theorem futaki_part {M : Type} (n : Nat) (I : (M → Int) → Int) (vol : Int) (S H : M → Int)
    (hadd : ∀ u v : M → Int, I (fun x => u x + v x) = I u + I v)
    (hmul : ∀ c : Int, ∀ u : M → Int, I (fun x => c * u x) = c * I u)
    (hvol : I (fun _ => 1) = vol) :
    0 < factNat n ∧
    I (fun x => vol * S x - I S) = 0 ∧
    (∀ c : Int, futakiNum I vol S (fun x => H x + c) = futakiNum I vol S H) ∧
    (∀ cRe cIm Fval : Int, (factNat n : Int) * Fval = futakiNum I vol S H →
      (futakiNum I vol S (fun _ => cRe), futakiNum I vol S (fun x => H x + cIm)) =
        (0, (factNat n : Int) * Fval)) ∧
    (∀ s₀ : Int, (∀ x, S x = s₀) → futakiNum I vol S H = 0) := by
  have hzero : I (fun _ => 0) = 0 := by
    have h := hmul 0 (fun _ => 0)
    simpa only [Int.zero_mul] using h
  have hsub : ∀ u v : M → Int, I (fun x => u x - v x) = I u - I v := by
    intro u v
    have h1 : (fun x => u x - v x) = (fun x => u x + (-1 : Int) * v x) := by
      funext x
      omega
    rw [h1, hadd, hmul]
    omega
  have hmean : I (fun x => vol * S x - I S) = 0 := by
    have hconst : (fun _ : M => I S) = (fun _ : M => I S * (1 : Int)) := by
      funext _; rw [Int.mul_one]
    rw [hsub, hmul, hconst, hmul, hvol, Int.mul_comm vol (I S), Int.sub_self]
  have hshift : ∀ c : Int, futakiNum I vol S (fun x => H x + c) = futakiNum I vol S H := by
    intro c
    unfold futakiNum
    have hexp : (fun x => (H x + c) * (vol * S x - I S)) =
        (fun x => H x * (vol * S x - I S) + c * (vol * S x - I S)) := by
      funext x
      exact Int.add_mul (H x) c (vol * S x - I S)
    rw [hexp, hadd, hmul, hmean, Int.mul_zero, Int.add_zero]
  refine ⟨factNat_pos n, hmean, hshift, ?_, ?_⟩
  · intro cRe cIm Fval hF
    have hRe : futakiNum I vol S (fun _ => cRe) = 0 := by
      unfold futakiNum
      rw [hmul, hmean, Int.mul_zero]
    rw [hRe, hshift cIm, hF]
  · intro s₀ hS
    unfold futakiNum
    have hIS : I S = s₀ * vol := by
      have hS' : S = fun _ => s₀ * (1 : Int) := by
        funext x; rw [hS x, Int.mul_one]
      rw [hS', hmul, hvol]
    have hfun0 : (fun x => H x * (vol * S x - I S)) = (fun _ => 0) := by
      funext x
      rw [hS x, hIS, Int.mul_comm vol s₀, Int.sub_self, Int.mul_zero]
    rw [hfun0, hzero]

theorem OMA.solution : type_of% @OMA.S_mo_501971.main := by
  refine ⟨?_, ?_⟩
  · intro N R r a hR hpos
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p q hp hq
      exact kn_part1 r a hpos p q hp hq
    · intro p₁ q₁ p₂ q₂ hp₁ hq₁ hp₂ hq₂ hcross
      exact kn_mono r a hR p₁ q₁ p₂ q₂ hp₁ hq₁ hp₂ hq₂ hcross
    · intro r₀ hfix p q _ _
      exact kn_fixed r a r₀ hfix p q
    · intro rMin hmin hex
      exact kn_limit r a hR rMin hmin hex
  · intro M n I vol S H hadd hmul hvol
    exact futaki_part n I vol S H hadd hmul hvol
