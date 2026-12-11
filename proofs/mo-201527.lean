import OMAStatements.S_mo_201527

/- The crux is the following drift inequality. For every n, q : ℕ with
4 ≤ n, q prime, and n² ≤ q, and every v : Fin n → ZMod q, let k count the
indices where v is zero. For each (z, x, y) : Move n and each a, b : ZMod q,
let k' count the zeros after replacing v z by a * v x + b * v y. The
uniform average over these triples and coefficient pairs of
(n+k'-3).choose (k'-1) is at most (n+k-3).choose (k-1) + 1. -/

namespace OMA.Mo201527

open OMA.S_mo_201527 Finset
open scoped BigOperators

private abbrev distinct {α : Type*} (p : α × α × α) : Prop :=
  p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2

private theorem cardDistinct {α : Type*} [DecidableEq α] (Z X : Finset α) :
    ((Z ×ˢ (X ×ˢ X)).filter distinct).card =
      ∑ z ∈ Z, ((X.erase z).card * ((X.erase z).card - 1)) := by
  classical
  have hp (z : α) :
      ((X ×ˢ X).filter (fun p => distinct (z,p))).card =
        (X.erase z).card * ((X.erase z).card - 1) := by
    rw [card_eq_sum_ones, sum_filter, sum_product]
    trans ∑ x ∈ X, if x ∈ X.erase z then ((X.erase z).erase x).card else 0
    · apply sum_congr rfl
      intro x hx
      by_cases he : x = z
      · subst x
        simp [distinct]
      · have hxz : x ∈ X.erase z := mem_erase.mpr ⟨he,hx⟩
        simp only [hxz, if_true]
        have hf : X.filter (fun y => distinct (z,x,y)) = (X.erase z).erase x := by
          ext y
          simp only [mem_filter, mem_erase, distinct]
          grind
        rw [← sum_filter, ← card_eq_sum_ones, hf]
    · rw [← sum_filter]
      have he : X.filter (· ∈ X.erase z) = X.erase z := by
        ext x
        simp only [mem_filter, mem_erase]
        tauto
      rw [he]
      rw [sum_congr rfl (fun x hx => card_erase_of_mem hx)]
      simp
  rw [card_eq_sum_ones, sum_filter, sum_product]
  apply sum_congr rfl
  intro z hz
  rw [← hp, card_eq_sum_ones, sum_filter]

private theorem cardMoves {n : ℕ} (Z X : Finset (Fin n)) :
    (univ.filter (fun p : Move n =>
      p.val.1 ∈ Z ∧ p.val.2.1 ∈ X ∧ p.val.2.2 ∈ X)).card =
      ∑ z ∈ Z, ((X.erase z).card * ((X.erase z).card - 1)) := by
  classical
  rw [← cardDistinct]
  apply card_bij (fun p _ => p.val)
  · intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp
    simp only [mem_filter, mem_product, hp, true_and]
    exact p.property
  · intro p hp q hq he
    exact Subtype.ext he
  · intro p hp
    simp only [mem_filter, mem_product] at hp
    exact ⟨⟨p,hp.2⟩, by simpa using hp.1, rfl⟩

private theorem cardRec {n : ℕ} (Z : Finset (Fin n)) :
    (univ.filter (fun p : Move n => p.val.1 ∈ Z)).card =
      Z.card * (n-1) * (n-2) := by
  classical
  have h := cardMoves Z (univ : Finset (Fin n))
  simp only [mem_univ, and_self, and_true, card_erase_of_mem,
    card_univ, Fintype.card_fin, sum_const, nsmul_eq_mul] at h
  simpa [Nat.mul_assoc, Nat.sub_sub] using h

private theorem cardAll {n : ℕ} :
    Fintype.card (Move n) = n * (n-1) * (n-2) := by
  simpa using cardRec (univ : Finset (Fin n))

private theorem cardBorn {n : ℕ} (S : Finset (Fin n)) :
    (univ.filter (fun p : Move n =>
      p.val.1 ∉ S ∧ p.val.2.1 ∈ S ∧ p.val.2.2 ∈ S)).card =
      (n-S.card) * S.card * (S.card-1) := by
  classical
  have h := cardMoves Sᶜ S
  rw [sum_congr rfl (fun z hz => by rw [erase_eq_of_notMem (mem_compl.mp hz)])] at h
  simpa [Nat.mul_assoc, card_compl] using h

private theorem cardBoth {n : ℕ} (S : Finset (Fin n)) :
    (univ.filter (fun p : Move n =>
      p.val.1 ∈ S ∧ p.val.2.1 ∈ S ∧ p.val.2.2 ∈ S)).card =
      S.card * (S.card-1) * (S.card-2) := by
  classical
  have h := cardMoves S S
  rw [sum_congr rfl (fun z hz => by rw [card_erase_of_mem hz])] at h
  simpa [Nat.mul_assoc, Nat.sub_sub] using h

private def marks {n : ℕ} (S : Finset (Fin n)) (p : Move n) : Finset (Fin n) :=
  if p.val.2.1 ∈ S ∧ p.val.2.2 ∈ S then insert p.val.1 S else S.erase p.val.1

private theorem average_const {n : ℕ} (hn : 2 < n) (a : ℝ) :
    average (fun _ : Move n => a) = a := by
  have h : (Fintype.card (Move n) : ℝ) ≠ 0 := by
    rw [cardAll]
    have hp : n*(n-1)*(n-2) ≠ 0 :=
      Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) (by omega)) (by omega)
    exact_mod_cast hp
  simp [average, h, mul_comm]

private theorem average_add {n : ℕ} (f g : Move n → ℝ) :
    average (fun p => f p + g p) = average f + average g := by
  simp [average, sum_add_distrib, add_div]

private theorem average_mul {n : ℕ} (a : ℝ) (f : Move n → ℝ) :
    average (fun p => a * f p) = a * average f := by
  simp only [average]
  rw [← mul_sum, mul_div_assoc]

private theorem average_mono {n : ℕ} {f g : Move n → ℝ} (h : ∀ p, f p ≤ g p) :
    average f ≤ average g :=
  div_le_div_of_nonneg_right (sum_le_sum fun p _ => h p) (by positivity)

private theorem sum_indicator {α : Type*} [Fintype α] (P : α → Prop)
    [DecidablePred P] (a : ℝ) :
    (∑ p, if P p then a else 0) = ((univ.filter P).card : ℝ) * a := by
  rw [← sum_filter]
  simp

private theorem markMean {n : ℕ} (hn : 2 < n) (S : Finset (Fin n))
    (s : ℝ) (f : ℕ → ℝ) :
    let k := S.card
    let D := (Fintype.card (Move n) : ℝ)
    average (fun p => (1-s)*f (marks S p).card + s*f (insert p.val.1 S).card) =
      f k +
        ((1-s)*((n-k)*k*(k-1) : ℕ) + s*((n-k)*(n-1)*(n-2) : ℕ))/D *
          (f (k+1) - f k) +
        (1-s)*(((k*(n-1)*(n-2) : ℕ) : ℝ) - ((k*(k-1)*(k-2) : ℕ) : ℝ))/D *
          (f (k-1) - f k) := by
  classical
  dsimp
  let k := S.card
  let u := f (k+1) - f k
  let d := f (k-1) - f k
  let B := fun p : Move n => p.val.1 ∉ S ∧ p.val.2.1 ∈ S ∧ p.val.2.2 ∈ S
  let I := fun p : Move n => p.val.1 ∈ S ∧ p.val.2.1 ∈ S ∧ p.val.2.2 ∈ S
  let Z := fun p : Move n => p.val.1 ∈ S
  have hl (p : Move n) :
      (1-s)*f (marks S p).card + s*f (insert p.val.1 S).card =
      f k + ((1-s)*(if B p then u else 0) + s*(if Z p then 0 else u)) +
      (1-s)*((if Z p then d else 0) - (if I p then d else 0)) := by
    by_cases hz : p.val.1 ∈ S <;>
      by_cases hp : p.val.2.1 ∈ S ∧ p.val.2.2 ∈ S
    · simp [marks, hz, hp, B, Z, I, k]
      ring
    · simp [marks, hz, hp, B, Z, I, k, card_erase_of_mem hz, d]
      ring
    · simp [marks, hz, hp, B, Z, I, k, card_insert_of_notMem hz, u]
      ring
    · simp [marks, hz, hp, B, Z, I, k, card_insert_of_notMem hz, u]
      ring
  simp_rw [hl]
  rw [average_add, average_add, average_const hn, average_add]
  simp only [average_mul]
  have hB : (univ.filter B).card = (n-k)*k*(k-1) := cardBorn S
  have hI : (univ.filter I).card = k*(k-1)*(k-2) := cardBoth S
  have hZ : (univ.filter Z).card = k*(n-1)*(n-2) := cardRec S
  have hZ' : (univ.filter (fun p => ¬ Z p)).card = (n-k)*(n-1)*(n-2) := by
    simpa [Z, k, card_compl] using cardRec Sᶜ
  have hnZ (p : Move n) : (if Z p then 0 else u) = (if ¬ Z p then u else 0) := by
    by_cases h : Z p <;> simp [h]
  have havg (P : Move n → Prop) [DecidablePred P] (c : ℝ) :
      average (fun p => if P p then c else 0) =
        (univ.filter P).card * c / (Fintype.card (Move n) : ℝ) := by
    unfold average
    rw [sum_indicator]
  have hsub : average (fun p => (if Z p then d else 0) - (if I p then d else 0)) =
      average (fun p => if Z p then d else 0) - average (fun p => if I p then d else 0) := by
    simp [average, sum_sub_distrib, sub_div]
  simp_rw [hnZ]
  rw [hsub, havg B u, havg (fun p => ¬ Z p) u, havg Z d, havg I d, hB, hI, hZ, hZ']
  dsimp [u, d, k]
  ring

private theorem markRank {n : ℕ} (R : RankState n) (S : Finset (Fin n)) (p : Move n)
    (hR : ∀ A ⊆ S, R A ≤ m) :
    ∀ A ⊆ marks S p, update R p A ≤ m := by
  classical
  intro A hA
  by_cases hxy : p.val.2.1 ∈ S ∧ p.val.2.2 ∈ S
  · simp only [marks, hxy] at hA
    have hs : A.erase p.val.1 ⊆ S := by
      intro x hx
      exact (mem_insert.mp (hA (mem_of_mem_erase hx))).resolve_left (mem_erase.mp hx).1
    unfold update
    dsimp only
    split_ifs with hz
    · apply (min_le_right _ _).trans
      apply hR
      simp [insert_subset_iff, hxy, hs]
    · apply hR
      intro x hx
      exact (mem_insert.mp (hA hx)).resolve_left (fun he => hz (he ▸ hx))
  · simp only [marks, hxy, if_false] at hA
    have hnz : p.val.1 ∉ A := fun h => (notMem_erase _ _) (hA h)
    simpa [update, hnz] using hR A (hA.trans (erase_subset _ _))

private theorem rankCard {n : ℕ} (R : RankState n)
    (hR : ∀ A, R A ≤ A.card) (p : Move n) (A : Finset (Fin n)) :
    update R p A ≤ A.card := by
  classical
  unfold update
  dsimp only
  split_ifs with hz
  · exact (min_le_left _ _).trans (by
      have := hR (A.erase p.val.1)
      rw [card_erase_of_mem hz] at this
      have := card_pos.mpr ⟨_, hz⟩
      omega)
  · exact hR A

private noncomputable def H (n k : ℕ) : ℝ := ((n+k-3).choose (k-1) : ℕ)
private noncomputable def W (n k : ℕ) : ℝ := ((n+k-3).choose (k-2) : ℕ)

private theorem W_succ {n k : ℕ} (hn : 3 ≤ n) (hk : 2 ≤ k) :
    W n (k+1) = W n k + H n k := by
  have h := Nat.choose_succ_succ (n+k-3) (k-2)
  rw [show (n+k-3).succ = n+(k+1)-3 by omega,
    show (k-2).succ = k-1 by omega] at h
  unfold W H
  rw [show k+1-2 = k-1 by omega]
  exact_mod_cast h

private theorem H_succ {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) :
    H n (k+1) = H n k + ((n+k-3).choose k : ℕ) := by
  have h := Nat.choose_succ_succ (n+k-3) (k-1)
  rw [show (n+k-3).succ = n+(k+1)-3 by omega,
    show (k-1).succ = k by omega] at h
  unfold H
  rw [show k+1-1 = k by omega]
  exact_mod_cast h

private theorem choose_diag (a b : ℕ) (hb : b ≤ a) :
    (b+1 : ℝ) * (a+1).choose (b+1) = (a+1 : ℝ) * a.choose b := by
  have h := Nat.choose_mul_succ_eq a (a-b)
  have h₁ := Nat.choose_symm hb
  have h₂ := Nat.choose_symm (by omega : b+1 ≤ a+1)
  rw [show a+1-(b+1) = a-b by omega] at h₂
  rw [h₁, h₂, show a+1-(a-b) = b+1 by omega] at h
  exact_mod_cast (show (b+1)*(a+1).choose (b+1) = (a+1)*a.choose b by
    simpa [Nat.mul_comm] using h.symm)

private theorem H_ratio {n k : ℕ} (hn : 4 ≤ n) (hk : 3 ≤ k) :
    ((k : ℝ)-1)*H n k = ((n : ℝ)+k-3)*H n (k-1) := by
  have h := choose_diag (n+(k-1)-3) (k-2) (by omega)
  unfold H
  rw [show n+(k-1)-3+1 = n+k-3 by omega,
    show k-2+1 = k-1 by omega,
    show k-1-1 = k-2 by omega] at *
  push_cast [Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_sub (by omega : 1 ≤ k),
    Nat.cast_sub (by omega : 3 ≤ n+(k-1))] at h
  linarith

private theorem HW {n k : ℕ} (hn : 4 ≤ n) (hk : 2 ≤ k) :
    ((k : ℝ)-1) * H n k = ((n : ℝ)-1) * W n k := by
  have h := Nat.choose_mul_succ_eq (n+(k-1)-3) (k-2)
  rw [show n+(k-1)-3+1 = n+k-3 by omega,
    show n+k-3-(k-2) = n-1 by omega] at h
  have g := choose_diag (n+(k-1)-3) (k-2) (by omega : k-2 ≤ n+(k-1)-3)
  have h' : (((n+(k-1)-3).choose (k-2) : ℕ) : ℝ) * (n+k-3 : ℕ) =
      W n k * (n-1 : ℕ) := by
    unfold W
    exact_mod_cast h
  rw [show n+(k-1)-3+1 = n+k-3 by omega,
    show k-2+1 = k-1 by omega] at g
  unfold H
  push_cast [Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_sub (by omega : 1 ≤ k),
    Nat.cast_sub (by omega : 1 ≤ n),
    Nat.cast_sub (by omega : 3 ≤ n+(k-1)), Nat.cast_sub (by omega : 3 ≤ n+k)] at g h'
  linarith

private theorem H_mono {n : ℕ} (hn : 4 ≤ n) : Monotone (H n) := by
  apply monotone_nat_of_le_succ
  intro k
  cases k with
  | zero => simp [H]
  | succ k =>
    rw [H_succ (by omega) (by omega : 1 ≤ k+1)]
    exact le_add_of_nonneg_right (by positivity)

private noncomputable def upperCoeff (n l : ℕ) : ℝ :=
  (n : ℝ) * ((l : ℝ)-1) / W n l

private noncomputable def upperPot (n l k : ℕ) : ℝ :=
  upperCoeff n l * (W n n - W n (max l k)) -
    (n : ℝ)*((n : ℝ)-1)/2 * ((n : ℝ) - (max l k : ℕ))

private noncomputable def stepSize (n l k : ℕ) : ℝ :=
  upperCoeff n l * H n k - (n : ℝ)*((n : ℝ)-1)/2

private theorem W_pos {n l : ℕ} (hn : 4 ≤ n) (hl : 2 ≤ l) : 0 < W n l := by
  unfold W
  exact_mod_cast (Nat.choose_pos (by omega : l-2 ≤ n+l-3))

private theorem upperCoeff_nonneg {n l : ℕ} (hl : 2 ≤ l) : 0 ≤ upperCoeff n l := by
  unfold upperCoeff W
  have hl' : (2 : ℝ) ≤ l := by exact_mod_cast hl
  exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)

private theorem step_base {n l : ℕ} (hn : 4 ≤ n) (hl : 2 ≤ l) :
    stepSize n l l = (n : ℝ)*((n : ℝ)-1)/2 := by
  unfold stepSize upperCoeff
  have hp := W_pos hn hl
  have h := HW hn hl
  field_simp
  linarith [congrArg (fun x : ℝ => (n : ℝ)*x) h]

private theorem upper_diff {n l k : ℕ} (hn : 4 ≤ n) (hl : 2 ≤ l) (hk : l ≤ k) :
    upperPot n l k - upperPot n l (k+1) = stepSize n l k := by
  unfold upperPot stepSize
  rw [max_eq_right hk, max_eq_right (by omega : l ≤ k+1), W_succ (by omega) (by omega)]
  push_cast
  ring

private theorem upper_nonneg {n l k : ℕ} (hn : 4 ≤ n) (hl : 2 ≤ l) (hk : l ≤ k)
    (hkn : k ≤ n) : 0 ≤ upperPot n l k := by
  have recAux : ∀ d j, l ≤ j → j+d = n → 0 ≤ upperPot n l j := by
    intro d
    induction d with
    | zero =>
      intro j hj he
      have : j = n := by omega
      subst j
      simp [upperPot, max_eq_right hj]
    | succ d ih =>
      intro j hj he
      have hs := ih (j+1) (by omega) (by omega)
      have hd := upper_diff hn hl hj
      have hb := step_base hn hl
      have hm := mul_le_mul_of_nonneg_left (H_mono hn hj) (upperCoeff_nonneg (n := n) hl)
      unfold stepSize at hd hb
      have hnr : (4:ℝ) ≤ n := by exact_mod_cast hn
      have hpos : (0:ℝ) ≤ (n:ℝ)*((n:ℝ)-1)/2 :=
        div_nonneg (mul_nonneg (by positivity) (by linarith)) (by norm_num)
      linarith only [hs, hd, hb, hm, hpos]
  exact recAux (n-k) k hk (Nat.add_sub_of_le hkn)

private theorem driftUpper {n l : ℕ} (hn : 4 ≤ n) (hl : 2 ≤ l)
    (S : Finset (Fin n)) (hk : l ≤ S.card) (hkn : S.card < n) :
    1 + average (fun p => upperPot n l (marks S p).card) ≤ upperPot n l S.card := by
  have h := markMean (by omega : 2 < n) S 0 (upperPot n l)
  simp only [sub_zero, one_mul, zero_mul, add_zero] at h
  rw [h]
  set k := S.card
  have he := upper_diff hn hl hk
  have hnr : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : (0:ℝ) < (n : ℝ)*((n : ℝ)-1)*((n : ℝ)-2) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
  have hknr : (k : ℝ)+1 ≤ n := by exact_mod_cast (show k+1 ≤ n by omega)
  have hprod : ((n : ℝ)-k)*((k : ℝ)-1) ≥ (n : ℝ)-2 := by
    nlinarith [mul_nonneg (show (0:ℝ) ≤ (n : ℝ)-k-1 by linarith)
      (show (0:ℝ) ≤ (k : ℝ)-2 by linarith)]
  rw [cardAll]
  push_cast [Nat.cast_sub (by omega : k ≤ n), Nat.cast_sub (by omega : 1 ≤ k),
    Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_sub (by omega : 1 ≤ n),
    Nat.cast_sub (by omega : 2 ≤ n)]
  have hu : upperPot n l (k+1) - upperPot n l k = -stepSize n l k := by linarith
  rw [hu]
  have haar : (n : ℝ)*((n : ℝ)-1)*((n : ℝ)-2) ≤
      ((n : ℝ)-k)*k*((k : ℝ)-1)*(stepSize n l k) -
      ((k : ℝ)*((n : ℝ)-1)*((n : ℝ)-2)-(k : ℝ)*((k : ℝ)-1)*((k : ℝ)-2))*
        (upperPot n l (k-1) - upperPot n l k) := by
    rcases eq_or_lt_of_le hk with hkl | hlt
    · have heq : upperPot n l (k-1) = upperPot n l k := by
        rw [← hkl]
        unfold upperPot
        rw [max_eq_left (by omega : l-1 ≤ l), max_self]
      have hbase : stepSize n l k = (n:ℝ)*((n:ℝ)-1)/2 := by
        rw [← hkl, step_base hn hl]
      rw [heq, sub_self, mul_zero, sub_zero, hbase]
      have hm : ((n : ℝ)-k)*((k : ℝ)-1)*(k : ℝ) ≥ 2*((n : ℝ)-2) := by
        have h₁ := mul_le_mul_of_nonneg_right hprod (show (0:ℝ) ≤ k by positivity)
        have h₂ := mul_le_mul_of_nonneg_left hkr (show (0:ℝ) ≤ (n : ℝ)-2 by linarith)
        nlinarith only [h₁,h₂]
      have hpos : (0:ℝ) ≤ (n:ℝ)*((n:ℝ)-1)/2 :=
        div_nonneg (mul_nonneg (by positivity) (by linarith)) (by norm_num)
      nlinarith only [mul_le_mul_of_nonneg_right hm hpos]
    · have hd := upper_diff (n := n) (l := l) (k := k-1) hn hl (by omega)
      rw [show k-1+1 = k by omega] at hd
      rw [hd]
      have hr := congrArg (fun x : ℝ => upperCoeff n l * x)
        (H_ratio hn (show 3 ≤ k by omega))
      have heq :
          ((n : ℝ)-k)*k*((k : ℝ)-1)*(stepSize n l k) -
          ((k : ℝ)*((n : ℝ)-1)*((n : ℝ)-2)-(k : ℝ)*((k : ℝ)-1)*((k : ℝ)-2))*
            stepSize n l (k-1) =
          ((n : ℝ)*((n : ℝ)-1)*((n : ℝ)-2)) * ((k : ℝ)*((n : ℝ)-k)/2) := by
        unfold stepSize
        linear_combination ((n : ℝ)-k)*k*hr
      rw [heq]
      have hmul : (1 : ℝ) ≤ (k : ℝ)*((n : ℝ)-k)/2 := by
        nlinarith [mul_nonneg (show (0:ℝ) ≤ (k : ℝ)-2 by linarith)
          (show (0:ℝ) ≤ (n : ℝ)-k-1 by linarith)]
      simpa using mul_le_mul_of_nonneg_left hmul hc.le
  have hfinal := div_le_div_of_nonneg_right haar hc.le
  rw [div_self hc.ne'] at hfinal
  simp only [div_eq_mul_inv] at hfinal ⊢
  linarith only [hfinal]

/- Track a set all of whose subsets have rank at most m - 1. If an update
leaves fewer than m - 1 marks, the cardinality bound lets us restart with
any set of size m - 1. The upper potential is constant below that size. -/
private theorem cappedUpper {m n : ℕ} (hm : 2 < m) (hmn : m < n) :
    ∀ t (R : RankState n) (S : Finset (Fin n)), m-1 ≤ S.card →
      (∀ A, R A ≤ A.card) → (∀ A ⊆ S, R A ≤ m-1) →
      cappedMean m t R ≤ upperPot n (m-1) S.card := by
  intro t
  induction t with
  | zero =>
    intro R S hS hR hRank
    exact upper_nonneg (by omega) (by omega) hS (by simpa using card_le_univ S)
  | succ t ih =>
    intro R S hS hR hRank
    have hSn : S.card ≤ n := by simpa using card_le_univ S
    by_cases hhalt : R univ < m
    · simpa [cappedMean, hhalt] using upper_nonneg (by omega : 4 ≤ n)
        (by omega : 2 ≤ m-1) hS hSn
    · have hlt : S.card < n := by
        by_contra! he
        have hEq : S = univ := eq_univ_of_card S (by simpa using le_antisymm hSn he)
        have := hRank univ (by simp [hEq])
        omega
      simp only [cappedMean, hhalt, if_false]
      refine (add_le_add_right (average_mono ?_) 1).trans
        (driftUpper (by omega) (by omega) S hS hlt)
      intro p
      by_cases hlarge : m-1 ≤ (marks S p).card
      · exact ih _ _ hlarge (rankCard R hR p) (markRank R S p hRank)
      · obtain ⟨S', hS's, hS'⟩ := exists_subset_card_eq
          (show m-1 ≤ (univ : Finset (Fin n)).card by simp; omega)
        have hr := ih (update R p) S' (by omega) (rankCard R hR p)
          (fun A hA => (rankCard R hR p A).trans ((card_le_card hA).trans_eq hS'))
        simpa only [upperPot, hS', max_self, max_eq_left (by omega : (marks S p).card ≤ m-1)] using hr

private theorem uniformUpper {m n : ℕ} (hm : 2 < m) (hmn : m < n) (t : ℕ) :
    cappedMean m t (uniform m n) ≤ upperEstimate m n := by
  obtain ⟨S, hSsub, hS⟩ := exists_subset_card_eq
    (show m-1 ≤ (univ : Finset (Fin n)).card by simp; omega)
  have h := cappedUpper hm hmn t (uniform m n) S (by omega)
    (fun A => min_le_right _ _)
    (fun A hA => (min_le_right _ _).trans ((card_le_card hA).trans_eq hS))
  apply h.trans
  rw [hS]
  rw [upperPot, max_self]
  have hw : 0 ≤ W n (m-1) := (W_pos (by omega) (by omega)).le
  have hnr : (4:ℝ) ≤ n := by exact_mod_cast (show 4 ≤ n by omega)
  have hmn' : ((m-1:ℕ):ℝ) ≤ n := by exact_mod_cast (show m-1 ≤ n by omega)
  have hp : 0 ≤ (n : ℝ)*((n : ℝ)-1)/2*((n : ℝ)-((m-1:ℕ):ℝ)) :=
    mul_nonneg (div_nonneg (mul_nonneg (by positivity) (by linarith)) (by norm_num))
      (sub_nonneg.mpr hmn')
  apply (sub_le_self _ hp).trans
  have hcoef := upperCoeff_nonneg (n := n) (l := m-1) (by omega)
  have hmul := mul_le_mul_of_nonneg_left (sub_le_self (W n n) hw) hcoef
  have hmul' : upperCoeff n (m-1) * W n n = upperEstimate m n := by
    unfold upperCoeff upperEstimate W
    rw [show n+n-3=2*n-3 by omega,
      show n+(m-1)-3=n+m-4 by omega, show m-1-2=m-3 by omega]
    push_cast [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_sub (by omega : 2 ≤ m)]
    ring
  exact hmul.trans_eq hmul'

private theorem driftBinomial {n q : ℕ} (hn : 4 ≤ n) (hq : n^2 ≤ q)
    (S : Finset (Fin n)) :
    average (fun p => (1-(q:ℝ)⁻¹)*H n (marks S p).card +
      (q:ℝ)⁻¹*H n (insert p.val.1 S).card) ≤ H n S.card + 1 := by
  rw [markMean (by omega : 2 < n), cardAll]
  set k := S.card
  have hkn : k ≤ n := by simpa [k] using card_le_univ S
  have hnr : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hqr : (n : ℝ)^2 ≤ q := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < q := by nlinarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (0 : ℝ) < (n : ℝ)-1 := by linarith
  have hn2 : (0 : ℝ) < (n : ℝ)-2 := by linarith
  have hD := mul_pos (mul_pos hn0 hn1) hn2
  have hk01 : H n 0 = H n 1 := by simp [H]
  rcases (show k = 0 ∨ k = 1 ∨ 2 ≤ k by omega) with h | h | hk
  · rw [h]
    simp [hk01]
  · rw [h]
    have hh : H n 2 - H n 1 = ((n : ℝ)-2) := by
      change H n (1+1) - H n 1 = _
      rw [H_succ (by omega) (by omega : 1 ≤ 1)]
      simp [Nat.cast_sub (by omega : 2 ≤ n), show n+1-3 = n-2 by omega]
    simp only [Nat.reduceAdd, Nat.reduceSub, mul_zero, Nat.cast_zero, sub_zero,
      add_zero, zero_add, one_mul, hh, hk01, sub_self]
    push_cast [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n)]
    have hhq : ((n : ℝ)-1)*((n : ℝ)-2) ≤ (n : ℝ)*q := by
      have h₁ : ((n : ℝ)-1)*((n : ℝ)-2) ≤ (n : ℝ)^2 := by nlinarith
      have h₂ := mul_nonneg hn1.le hqpos.le
      nlinarith only [h₁, h₂, hqr]
    have he : (q:ℝ)⁻¹ * (((n:ℝ)-1)*((n:ℝ)-1)*((n:ℝ)-2)) /
        ((n:ℝ)*((n:ℝ)-1)*((n:ℝ)-2)) * ((n:ℝ)-2) =
        ((n:ℝ)-1)*((n:ℝ)-2)/((n:ℝ)*q) := by
      field_simp [hn0.ne', hn1.ne', hn2.ne', hqpos.ne']
    rw [he]
    have hle : ((n:ℝ)-1)*((n:ℝ)-2)/((n:ℝ)*q) ≤ 1 :=
      (div_le_iff₀ (mul_pos hn0 hqpos)).2 (by simpa using hhq)
    linarith only [hle]
  · let U : ℝ := ((n+k-3).choose k : ℕ)
    let V : ℝ := ((n+k-4).choose (k-1) : ℕ)
    have hU : H n (k+1)-H n k = U := by
      rw [H_succ (by omega) (by omega : 1 ≤ k)]
      dsimp [U]
      ring
    have hV : H n (k-1)-H n k = -V := by
      have he := H_succ (n := n) (k := k-1) (by omega) (by omega)
      rw [show k-1+1=k by omega, show n+(k-1)-3=n+k-4 by omega] at he
      dsimp [V]
      linarith
    have hrat : (k : ℝ)*U = ((n : ℝ)+k-3)*V := by
      have he := choose_diag (n+k-4) (k-1) (by omega)
      rw [show n+k-4+1=n+k-3 by omega, show k-1+1=k by omega] at he
      have hks : ((k-1:ℕ):ℝ)+1 = k := by
        rw [Nat.cast_sub (by omega : 1 ≤ k)]
        ring
      have hnks : ((n+k-4:ℕ):ℝ)+1 = (n:ℝ)+k-3 := by
        push_cast [Nat.cast_sub (by omega : 4 ≤ n+k)]
        ring
      rw [hks, hnks] at he
      exact he
    have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hnrk : (k : ℝ) ≤ n := by exact_mod_cast hkn
    have hU0 : 0 ≤ U := by dsimp [U]; positivity
    have hcoef : ((n : ℝ)-1)*((n : ℝ)-2) ≤ ((q : ℝ)-1)*k := by
      have h₁ : ((n : ℝ)-1)*((n : ℝ)-2) ≤ (n : ℝ)^2-1 := by nlinarith
      have h₂ := mul_nonneg (show (0 : ℝ) ≤ (q : ℝ)-1 by nlinarith)
        (show (0 : ℝ) ≤ (k : ℝ)-1 by linarith)
      nlinarith
    have hcoef' : (1-(q:ℝ)⁻¹)*(k : ℝ)*((k : ℝ)-1) +
          (q:ℝ)⁻¹*((n : ℝ)-1)*((n : ℝ)-2) ≤
        (1-(q:ℝ)⁻¹)*(k : ℝ)*k := by
      field_simp
      nlinarith only [hcoef]
    have hu := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcoef' (show 0 ≤ (n : ℝ)-k by linarith)) hU0
    have heq :
        ((n : ℝ)-k)*((1-(q:ℝ)⁻¹)*(k : ℝ)*k)*U =
        (1-(q:ℝ)⁻¹)*((k : ℝ)*((n : ℝ)-1)*((n : ℝ)-2) -
          (k : ℝ)*((k : ℝ)-1)*((k : ℝ)-2))*V := by
      linear_combination ((n : ℝ)-k)*(1-(q:ℝ)⁻¹)*(k : ℝ)*hrat
    rw [heq] at hu
    have hdiv := div_le_div_of_nonneg_right hu hD.le
    rw [hU, hV]
    push_cast [Nat.cast_sub (by omega : k ≤ n), Nat.cast_sub (by omega : 1 ≤ n),
      Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub hk]
    simp only [div_eq_mul_inv] at *
    nlinarith only [hdiv]

private noncomputable def mean {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ a, f a) / (Fintype.card α : ℝ)

private theorem mean_const {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) :
    mean (fun _ : α => c) = c := by
  have hp : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [mean, hp, mul_comm]

private theorem mean_add {α : Type*} [Fintype α] (f g : α → ℝ) :
    mean (fun a => f a + g a) = mean f + mean g := by
  simp [mean, sum_add_distrib, add_div]

private theorem mean_mul {α : Type*} [Fintype α] (c : ℝ) (f : α → ℝ) :
    mean (fun a => c*f a) = c * mean f := by
  simp only [mean]
  rw [← mul_sum, mul_div_assoc]

private theorem mean_mono {α : Type*} [Fintype α] {f g : α → ℝ} (h : ∀ a, f a ≤ g a) :
    mean f ≤ mean g :=
  div_le_div_of_nonneg_right (sum_le_sum fun a _ => h a) (by positivity)

private theorem mean_sum {α ι : Type*} [Fintype α] (s : Finset ι) (f : ι → α → ℝ) :
    mean (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, mean (f i) := by
  unfold mean
  rw [sum_comm, sum_div]

section Field

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

private theorem coeff_zero_count (x y : K) (hxy : x ≠ 0 ∨ y ≠ 0) :
    (univ.filter (fun a : K × K => a.1*x+a.2*y=0)).card = Fintype.card K := by
  classical
  rcases hxy with hx | hy
  · symm
    change (univ : Finset K).card = _
    apply card_bij (fun b _ => (-b*y/x,b))
    · intro b hb
      simp only [mem_filter, mem_univ, true_and]
      field_simp
      ring
    · intro b hb b' hb' he
      exact congrArg Prod.snd he
    · rintro ⟨a,b⟩ hab
      simp only [mem_filter, mem_univ, true_and] at hab
      refine ⟨b, mem_univ _, Prod.ext ?_ rfl⟩
      exact (div_eq_iff hx).2 (by linear_combination -hab)
  · symm
    change (univ : Finset K).card = _
    apply card_bij (fun a _ => (a,-a*x/y))
    · intro a ha
      simp only [mem_filter, mem_univ, true_and]
      field_simp
      ring
    · intro a ha a' ha' he
      exact congrArg Prod.fst he
    · rintro ⟨a,b⟩ hab
      simp only [mem_filter, mem_univ, true_and] at hab
      refine ⟨a, mem_univ _, Prod.ext rfl ?_⟩
      exact (div_eq_iff hy).2 (by linear_combination -hab)

private theorem coeffMean (x y : K) (v w : ℝ) :
    mean (fun a : K × K => if a.1*x+a.2*y=0 then w else v) =
      if x=0 ∧ y=0 then w else
        (1-(Fintype.card K : ℝ)⁻¹)*v + (Fintype.card K : ℝ)⁻¹*w := by
  classical
  split_ifs with h
  · simp [h.1, h.2, mean_const]
  · have heq (a : K × K) : (if a.1*x+a.2*y=0 then w else v) =
        v+(if a.1*x+a.2*y=0 then w-v else 0) := by
      split <;> ring
    simp_rw [heq, mean_add, mean_const]
    unfold mean
    rw [sum_indicator, coeff_zero_count x y (by tauto), Fintype.card_prod, Nat.cast_mul]
    have hp : (Fintype.card K : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp
    ring

private def affineUpdate {n : ℕ} {E : Type*} [AddCommGroup E] [Module K E]
    (v : Fin n → E) (p : Move n) (a : K × K) : Fin n → E :=
  Function.update v p.val.1 (a.1 • v p.val.2.1 + a.2 • v p.val.2.2)

private def zeroMarks {n : ℕ} (v : Fin n → K) : Finset (Fin n) :=
  univ.filter (fun i => v i = 0)

omit [Fintype K] in
private theorem zeroMarks_update {n : ℕ} (v : Fin n → K) (p : Move n) (a : K × K) :
    zeroMarks (affineUpdate v p a) =
      if a.1*v p.val.2.1+a.2*v p.val.2.2 = 0 then insert p.val.1 (zeroMarks v)
      else (zeroMarks v).erase p.val.1 := by
  classical
  ext i
  simp only [zeroMarks, mem_filter, mem_univ, true_and]
  by_cases hi : i = p.val.1
  · subst i
    simp only [affineUpdate, Function.update_self, smul_eq_mul]
    split_ifs with h
    · simp [h]
    · simp [h]
  · simp only [affineUpdate, Function.update_of_ne hi]
    split_ifs <;> simp [hi]

private theorem scalarDrift {n : ℕ} (hn : 4 ≤ n) (hq : n^2 ≤ Fintype.card K)
    (v : Fin n → K) :
    average (fun p => mean (fun a : K × K => H n (zeroMarks (affineUpdate v p a)).card))
      ≤ H n (zeroMarks v).card + 1 := by
  classical
  have hp (p : Move n) :
      mean (fun a : K × K => H n (zeroMarks (affineUpdate v p a)).card) =
        (1-(Fintype.card K : ℝ)⁻¹)*H n (marks (zeroMarks v) p).card +
          (Fintype.card K : ℝ)⁻¹*H n (insert p.val.1 (zeroMarks v)).card := by
    simp_rw [zeroMarks_update]
    have he (a : K × K) : H n
        (if a.1*v p.val.2.1+a.2*v p.val.2.2 = 0 then insert p.val.1 (zeroMarks v)
        else (zeroMarks v).erase p.val.1).card =
      if a.1*v p.val.2.1+a.2*v p.val.2.2 = 0 then H n (insert p.val.1 (zeroMarks v)).card
        else H n ((zeroMarks v).erase p.val.1).card := by
      split <;> rfl
    simp_rw [he, coeffMean]
    by_cases hh : v p.val.2.1 = 0 ∧ v p.val.2.2 = 0
    · simp only [hh, if_true, marks, zeroMarks, mem_filter, mem_univ, true_and]
      ring
    · simp [marks, zeroMarks, hh]
  simp_rw [hp]
  exact driftBinomial hn hq (zeroMarks v)

end Field

section VectorField

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

private def vectorSpan {m n : ℕ} (v : Fin n → Fin m → K) (A : Finset (Fin n)) :
    Submodule K (Fin m → K) :=
  Submodule.span K (v '' (A : Set (Fin n)))

private def compatible {m n : ℕ} (R : RankState n) (v : Fin n → Fin m → K) : Prop :=
  ∀ A, Module.finrank K (vectorSpan v A) ≤ R A

omit [Fintype K] [DecidableEq K] in
private theorem vector_mem_span {m n : ℕ} (v : Fin n → Fin m → K)
    {A : Finset (Fin n)} {i : Fin n} (hi : i ∈ A) : v i ∈ vectorSpan v A :=
  Submodule.subset_span ⟨i, hi, rfl⟩

omit [Fintype K] in
private theorem compatible_uniform {m n : ℕ} (v : Fin n → Fin m → K) :
    compatible (uniform m n) v := by
  classical
  intro A
  apply le_min
  · have h := Submodule.finrank_mono
      (show vectorSpan v A ≤ (⊤ : Submodule K (Fin m → K)) from le_top)
    simpa [Module.finrank_pi] using h
  · have he : ((A.image v : Finset (Fin m → K)) : Set (Fin m → K)) =
        v '' (A : Set (Fin n)) := coe_image
    unfold vectorSpan
    rw [← he]
    exact (finrank_span_finset_le_card (R := K) (A.image v)).trans card_image_le

/- The modeled rank dominates the span rank on every subset for every
choice of the two coefficients. -/
private theorem compatible_update {m n : ℕ} {R : RankState n} {v : Fin n → Fin m → K}
    (h : compatible R v) (p : Move n) (a : K × K) :
    compatible (update R p) (affineUpdate v p a) := by
  classical
  intro A
  let z := p.val.1
  let x := p.val.2.1
  let y := p.val.2.2
  let w := affineUpdate v p a
  let B := A.erase z
  have ha (i : Fin n) (hi : i ≠ z) : w i = v i := Function.update_of_ne hi ..
  have hz : w z = a.1 • v x + a.2 • v y := by simp [w, z, x, y, affineUpdate]
  have he : update R p A = if z ∈ A then min (R B+1) (R (insert x (insert y B))) else R A := rfl
  rw [he]
  change Module.finrank K (vectorSpan w A) ≤ _
  by_cases hza : z ∈ A
  · rw [if_pos hza]
    apply le_min
    · have hs : vectorSpan w A ≤ vectorSpan v B ⊔ K ∙ w z := by
        apply Submodule.span_le.mpr
        rintro u ⟨i,hi,rfl⟩
        by_cases hiz : i=z
        · subst i
          have he : K ∙ w z ≤ vectorSpan v B ⊔ K ∙ w z := le_sup_right
          exact he (Submodule.subset_span (Set.mem_singleton _))
        · rw [ha i hiz]
          have he : vectorSpan v B ≤ vectorSpan v B ⊔ K ∙ w z := le_sup_left
          exact he (vector_mem_span v (mem_erase.mpr ⟨hiz,hi⟩))
      apply (Submodule.finrank_mono hs).trans
      by_cases hmem : w z ∈ vectorSpan v B
      · rw [sup_eq_left.mpr (Submodule.span_le.mpr (by simpa using hmem))]
        exact (h B).trans (Nat.le_succ _)
      · rw [Submodule.finrank_sup_span_singleton hmem]
        exact Nat.add_le_add_right (h B) 1
    · refine (Submodule.finrank_mono ?_).trans (h (insert x (insert y B)))
      apply Submodule.span_le.mpr
      rintro u ⟨i,hi,rfl⟩
      by_cases hiz : i=z
      · subst i
        rw [hz]
        apply Submodule.add_mem
        · exact Submodule.smul_mem _ _ (vector_mem_span v (mem_insert_self _ _))
        · exact Submodule.smul_mem _ _ (vector_mem_span v (mem_insert_of_mem (mem_insert_self _ _)))
      · rw [ha i hiz]
        exact vector_mem_span v (mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hiz,hi⟩)))
  · rw [if_neg hza]
    refine (Submodule.finrank_mono ?_).trans (h A)
    apply Submodule.span_le.mpr
    rintro u ⟨i,hi,rfl⟩
    rw [ha i (fun hh => hza (hh ▸ hi))]
    exact vector_mem_span v hi

private def evaluate {m : ℕ} (c v : Fin m → K) : K := ∑ i, c i * v i

omit [Fintype K] [DecidableEq K] in
private theorem functional_coords {m : ℕ} (f : (Fin m → K) →ₗ[K] K) :
    ∃ c : Fin m → K, ∀ v, f v = evaluate c v := by
  let b := Pi.basisFun K (Fin m)
  refine ⟨fun i => f (b i), fun v => ?_⟩
  have h := congrArg f (b.sum_repr v)
  rw [map_sum] at h
  simpa [b, evaluate, map_smul, smul_eq_mul, mul_comm] using h.symm

omit [Fintype K] [DecidableEq K] in
private theorem evaluate_update {m n : ℕ} (c : Fin m → K) (v : Fin n → Fin m → K)
    (p : Move n) (a : K × K) :
    (fun i => evaluate c (affineUpdate v p a i)) =
      affineUpdate (fun i => evaluate c (v i)) p a := by
  funext i
  by_cases hi : i = p.val.1
  · subst i
    simp only [affineUpdate, Function.update_self, evaluate, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    ring
  · simp [affineUpdate, Function.update_of_ne hi]

/- Sum the zero-count potential over nonzero linear functionals. At a
rank drop, one of the functionals vanishes on all n vectors. -/
private noncomputable def fieldPot {m n : ℕ} (v : Fin n → Fin m → K) : ℝ := by
  classical
  exact ∑ c ∈ (univ : Finset (Fin m → K)).erase 0, H n (zeroMarks (fun i => evaluate c (v i))).card

private theorem fieldPot_nonneg {m n : ℕ} (v : Fin n → Fin m → K) : 0 ≤ fieldPot v := by
  classical
  unfold fieldPot H
  positivity

private theorem fieldPot_stop {m n : ℕ} {R : RankState n} {v : Fin n → Fin m → K}
    (hv : compatible R v) (hstop : R univ < m) :
    H n n ≤ fieldPot v := by
  classical
  let V := vectorSpan v univ
  have hlt : V < ⊤ := by
    apply lt_of_le_of_ne le_top
    intro he
    have h := hv univ
    change Module.finrank K V ≤ R univ at h
    rw [he] at h
    have h' : m ≤ R univ := by simpa [Module.finrank_pi] using h
    omega
  obtain ⟨f, hf, hker⟩ := Submodule.exists_le_ker_of_lt_top V hlt
  obtain ⟨c, hc⟩ := functional_coords f
  have hc0 : c ≠ 0 := by
    intro he
    apply hf
    ext w
    simp [hc, he, evaluate]
  have hm : zeroMarks (fun i => evaluate c (v i)) = univ := by
    ext i
    have hi := LinearMap.mem_ker.mp (hker (vector_mem_span v (A := univ) (mem_univ i)))
    simp [zeroMarks, ← hc, hi]
  unfold fieldPot
  have h := single_le_sum (f := fun c : Fin m → K => H n (zeroMarks (fun i => evaluate c (v i))).card)
    (fun j _ => by unfold H; positivity) (show c ∈ univ.erase 0 by simp [hc0])
  simpa [hm] using h

private theorem fieldPot_drift {m n : ℕ} (hn : 4 ≤ n) (hq : n^2 ≤ Fintype.card K)
    (v : Fin n → Fin m → K) :
    average (fun p => mean (fun a : K × K => fieldPot (affineUpdate v p a))) ≤
      fieldPot v + (Fintype.card K : ℝ)^m := by
  classical
  let T : Finset (Fin m → K) := univ.erase 0
  let f (c : Fin m → K) (p : Move n) (a : K × K) :=
    H n (zeroMarks (affineUpdate (fun i => evaluate c (v i)) p a)).card
  have hf (p : Move n) (a : K × K) :
      fieldPot (affineUpdate v p a) = ∑ c ∈ T, f c p a := by
    unfold fieldPot f
    simp_rw [evaluate_update]
    apply sum_congr
    · ext c
      simp [T]
    · intro c hc
      rfl
  simp_rw [hf, mean_sum]
  change mean (fun p => ∑ c ∈ T, mean (f c p)) ≤ _
  rw [mean_sum]
  have hd (c : Fin m → K) :
      mean (fun p => mean (f c p)) ≤ H n (zeroMarks (fun i => evaluate c (v i))).card+1 :=
    scalarDrift hn hq _
  refine (sum_le_sum (fun c _ => hd c)).trans ?_
  rw [sum_add_distrib]
  apply add_le_add_right
  calc
    (∑ _c ∈ T, (1:ℝ)) = (T.card : ℝ) := by simp
    _ ≤ (Fintype.card (Fin m → K) : ℝ) := by exact_mod_cast card_le_univ T
    _ = (Fintype.card K : ℝ)^m := by simp

private def initial {m n q : ℕ} (i : Fin n) (j : Fin m) : ZMod q :=
  (i.val : ZMod q)^j.val

/- On the Vandermonde vectors, a nonzero functional evaluates a nonzero
polynomial of degree at most m - 1 at n distinct field elements. -/
private theorem initial_marks {m n q : ℕ} [Fact q.Prime] (hm : 0 < m) (hnq : n ≤ q)
    (c : Fin m → ZMod q) (hc : c ≠ 0) :
    (zeroMarks (fun i => evaluate c (initial (n := n) i))).card ≤ m-1 := by
  classical
  let P : Polynomial (ZMod q) := ∑ j : Fin m, Polynomial.monomial j.val (c j)
  have hcoeff (j : Fin m) : P.coeff j.val = c j := by
    unfold P
    rw [Polynomial.finsetSum_coeff, sum_eq_single j]
    · simp
    · intro i _ hi
      rw [Polynomial.coeff_monomial]
      exact if_neg (fun he => hi (Fin.ext he))
    · simp
  have hP : P ≠ 0 := by
    intro h
    apply hc
    funext j
    simpa [h] using (hcoeff j).symm
  have hDeg : P.natDegree ≤ m-1 := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j hj
    exact (Polynomial.natDegree_monomial_le (c j)).trans (by have := j.isLt; omega)
  let g (i : Fin n) : ZMod q := i.val
  have hg : Function.Injective g := by
    intro i j h
    apply Fin.ext
    have hi : i.val < q := i.isLt.trans_le hnq
    have hj : j.val < q := j.isLt.trans_le hnq
    simpa [g, ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] using congrArg (fun a : ZMod q => a.val) h
  refine (card_le_card_of_injOn (t := P.roots.toFinset) g ?_ hg.injOn).trans
    ((Multiset.toFinset_card_le P.roots).trans ((Polynomial.card_roots' P).trans hDeg))
  intro i hi
  change i ∈ zeroMarks (fun i => evaluate c (initial i)) at hi
  have he : evaluate c (initial i) = 0 := by simpa [zeroMarks] using hi
  change g i ∈ P.roots.toFinset
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hP]
  change P.eval (g i) = 0
  unfold P
  rw [Polynomial.eval_finsetSum]
  simpa [Polynomial.eval_monomial, evaluate, initial, g, mul_comm] using he

private theorem fieldPot_initial {m n q : ℕ} [Fact q.Prime] (hm : 0 < m) (hn : 4 ≤ n)
    (hnq : n ≤ q) :
    fieldPot (initial (m := m) (n := n) (q := q)) ≤ (q : ℝ)^m * H n (m-1) := by
  classical
  unfold fieldPot
  calc
    _ ≤ ∑ _c ∈ (univ : Finset (Fin m → ZMod q)).erase 0, H n (m-1) := by
      apply sum_le_sum
      intro c hc
      exact H_mono hn (initial_marks hm hnq c (by simpa using hc))
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      have h := card_le_univ ((univ : Finset (Fin m → ZMod q)).erase 0)
      have h' : (((univ : Finset (Fin m → ZMod q)).erase 0).card : ℝ) ≤ (q : ℝ)^m := by
        exact_mod_cast (show _ ≤ q^m by simpa [Fintype.card_fun, ZMod.card] using h)
      exact mul_le_mul_of_nonneg_right h' (by unfold H; positivity)

end VectorField

private noncomputable def gap {n : ℕ} (m t : ℕ) (R : RankState n) : ℝ :=
  cappedMean m (t+1) R - cappedMean m t R

private theorem capped_stop {m n : ℕ} {R : RankState n} (h : R univ < m) (t : ℕ) :
    cappedMean m t R = 0 := by
  cases t <;> simp [cappedMean, h]

private theorem gap_succ {m n t : ℕ} {R : RankState n} (h : ¬ R univ < m) :
    gap m (t+1) R = average (fun p => gap m t (update R p)) := by
  simp only [gap, cappedMean, h, if_false]
  simp [average, sum_sub_distrib, sub_div]

/- The gap of successive capped means obeys the same averaging recurrence
until stopping. Induction charges at most one drift increment per step. -/
private theorem potentialGap {K : Type*} [Field K] [Fintype K] [DecidableEq K] {m n : ℕ}
    (hn : 4 ≤ n) (hq : n^2 ≤ Fintype.card K) :
    ∀ t (R : RankState n) (v : Fin n → Fin m → K), compatible R v →
      H n n ≤ fieldPot v + (Fintype.card K : ℝ)^m * cappedMean m t R +
        H n n * gap m t R := by
  let C : ℝ := (Fintype.card K : ℝ)^m
  intro t
  induction t with
  | zero =>
    intro R v hv
    by_cases hs : R univ < m
    · simpa [gap, cappedMean, hs] using fieldPot_stop hv hs
    · simp only [gap, cappedMean, hs, if_false, mul_zero, add_zero, sub_zero]
      rw [average_const (by omega) 0, add_zero, mul_one]
      exact le_add_of_nonneg_left (fieldPot_nonneg v)
  | succ t ih =>
    intro R v hv
    by_cases hs : R univ < m
    · simpa [gap, capped_stop hs] using fieldPot_stop hv hs
    · have haux (p : Move n) :
          H n n ≤ mean (fun a : K × K => fieldPot (affineUpdate v p a) +
            C * cappedMean m t (update R p) + H n n * gap m t (update R p)) := by
        calc
          H n n = mean (fun _ : K × K => H n n) := (mean_const _).symm
          _ ≤ _ := mean_mono (fun a => ih _ _ (compatible_update hv p a))
      have havg : H n n ≤ average (fun p => mean (fun a : K × K =>
          fieldPot (affineUpdate v p a) + C * cappedMean m t (update R p) +
            H n n * gap m t (update R p))) := by
        calc
          H n n = average (fun _ : Move n => H n n) := (average_const (by omega) _).symm
          _ ≤ _ := average_mono haux
      simp_rw [mean_add, mean_const] at havg
      rw [average_add, average_add, average_mul, average_mul] at havg
      have hd := fieldPot_drift hn hq v
      change _ ≤ fieldPot v + C at hd
      rw [gap_succ hs]
      simp only [cappedMean, hs, if_false]
      change H n n ≤ fieldPot v + C * (1 + average (fun p =>
          cappedMean m t (update R p))) + H n n * average (fun p => gap m t (update R p))
      linarith only [havg, hd]

private theorem bound_from_gaps (f : ℕ → ℝ) (P C A μ : ℝ) (hP : 0 < P) (hC : 0 ≤ C)
    (hzero : f 0 = 0) (hbound : ∀ t, f t ≤ μ)
    (hgap : ∀ t, P ≤ A+C*f t+P*(f (t+1)-f t)) : P ≤ A+C*μ := by
  by_contra! h
  let delta := (P-(A+C*μ))/P
  have hd : 0 < delta := div_pos (sub_pos.mpr h) hP
  have hstep t : delta ≤ f (t+1)-f t := by
    apply (div_le_iff₀ hP).mpr
    linarith only [hgap t, mul_le_mul_of_nonneg_left (hbound t) hC]
  have ht (t : ℕ) : (t:ℝ)*delta ≤ f t := by
    induction t with
    | zero => simp [hzero]
    | succ t ih =>
      push_cast
      linarith only [ih, hstep t]
  obtain ⟨t, hgt⟩ := exists_nat_gt (μ/delta)
  have := (div_lt_iff₀ hd).mp hgt
  linarith only [this, ht t, hbound t]

private theorem H_pos {n k : ℕ} (hn : 4 ≤ n) : 0 < H n k := by
  unfold H
  exact_mod_cast (Nat.choose_pos (by omega : k-1 ≤ n+k-3))

private theorem H_ge_one {n k : ℕ} (hn : 4 ≤ n) : 1 ≤ H n k := by
  unfold H
  have h := Nat.succ_le_of_lt (Nat.choose_pos (by omega : k-1 ≤ n+k-3))
  exact_mod_cast h

private theorem chooseBound {m n : ℕ} (hm : 2 < m) (hmn : m < n) :
    H n (m-1) ≤ (2*(n:ℝ))^(m-2) := by
  unfold H
  have h := Nat.choose_le_pow (n+(m-1)-3) (m-1-1)
  have h' : ((n+(m-1)-3).choose (m-1-1) : ℝ) ≤ ((n+(m-1)-3 : ℕ) : ℝ)^(m-1-1) := by
    exact_mod_cast h
  refine h'.trans ?_
  rw [show m-1-1 = m-2 by omega]
  apply pow_le_pow_left₀ (by positivity)
  exact_mod_cast (show n+(m-1)-3 ≤ 2*n by omega)

private theorem chooseMain {n : ℕ} (hn : 4 ≤ n) :
    ((2*n-4).choose (n-2) : ℝ) ≤ H n n := by
  have h := H_succ (n := n) (k := n-1) (by omega) (by omega)
  rw [show n-1+1 = n by omega] at h
  rw [h]
  have he : H n (n-1) = ((2*n-4).choose (n-2) : ℝ) := by
    unfold H
    rw [show n+(n-1)-3=2*n-4 by omega, show n-1-1=n-2 by omega]
  rw [← he]
  exact le_add_of_nonneg_right (by positivity)

private theorem scaleBound {m n q : ℕ} (hm : 3 ≤ m) (hn : 4 ≤ n) (hq : q ≤ 2*n^2) :
    (q:ℝ)^m * (2*(n:ℝ))^(m-2) ≤
      (2*(n:ℝ)^4)^(m-1) * (2*(n:ℝ))^(m-3) := by
  have hnr : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hqr : (q:ℝ) ≤ 2*(n:ℝ)^2 := by exact_mod_cast hq
  have hqp : (0:ℝ) ≤ q := by positivity
  have hn1 : (1:ℝ) ≤ (n:ℝ)^2 := by nlinarith
  have hn2 : (n:ℝ)^2 ≤ (n:ℝ)^4 := by
    nlinarith only [mul_le_mul_of_nonneg_left hn1 (sq_nonneg (n:ℝ))]
  have hqr' : (q:ℝ) ≤ 2*(n:ℝ)^4 := by linarith
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : m = 2
    · subst m
      norm_num
      have hpow := pow_le_pow_left₀ hqp hqr 3
      have hx := mul_le_mul_of_nonneg_right hpow (show 0 ≤ 2*(n:ℝ) by positivity)
      have hy := mul_le_mul_of_nonneg_right hnr (show 0 ≤ (n:ℝ)^7 by positivity)
      nlinarith only [hx, hy]
    · have hm' : 3 ≤ m := by omega
      have hi := ih hm'
      rw [show m+1-2 = (m-2)+1 by omega, show m+1-1 = (m-1)+1 by omega,
        show m+1-3 = (m-3)+1 by omega]
      simp only [pow_succ]
      calc
        _ = ((q:ℝ)^m*(2*(n:ℝ))^(m-2))*((q:ℝ)*(2*(n:ℝ))) := by ring
        _ ≤ ((2*(n:ℝ)^4)^(m-1)*(2*(n:ℝ))^(m-3)) *
              ((2*(n:ℝ)^4)*(2*(n:ℝ))) :=
          mul_le_mul hi (mul_le_mul_of_nonneg_right hqr' (by positivity))
            (by positivity) (by positivity)
        _ = _ := by ring

private theorem uniformLower {m n : ℕ} (hm : 2 < m) (hmn : m < n)
    {μ : ℝ} (hbound : ∀ t, cappedMean m t (uniform m n) ≤ μ) :
    lowerEstimate m n ≤ μ := by
  have hmn' : m ≤ n := hmn.le
  have hmμ : 1 ≤ μ := by
    have hu := hbound 1
    simpa [cappedMean, uniform, min_eq_left hmn', average_const (by omega : 2 < n) 0] using hu
  by_cases hsmall : lowerEstimate m n ≤ 1
  · exact hsmall.trans hmμ
  have hn : 4 ≤ n := by omega
  obtain ⟨q, hqp, hq, hq'⟩ := Nat.bertrand (n^2) (by positivity)
  letI : Fact q.Prime := ⟨hqp⟩
  have hnq : n ≤ q := (show n ≤ n^2 by
    simpa [pow_two] using Nat.mul_le_mul_left n (show 1 ≤ n by omega)).trans hq.le
  have hqpos : (0:ℝ) < q := by exact_mod_cast hqp.pos
  let V : Fin n → Fin m → ZMod q := initial
  let C : ℝ := (q:ℝ)^m
  let A : ℝ := ((2*n-4).choose (n-2) : ℕ)
  let B : ℝ := (2*(n:ℝ)^4)^(m-1)*(2*(n:ℝ))^(m-3)
  have hP : 0 < H n n := H_pos hn
  have hC : 0 < C := pow_pos hqpos _
  have hB : 0 < B := by unfold B; positivity
  have hg t : H n n ≤ fieldPot V + C*cappedMean m t (uniform m n) +
      H n n*gap m t (uniform m n) := by
    have hh := potentialGap (K := ZMod q) hn (by simpa [ZMod.card] using hq.le) t _
      V (compatible_uniform V)
    simpa [ZMod.card, C] using hh
  have hlim := bound_from_gaps (fun t => cappedMean m t (uniform m n)) (H n n)
    C (fieldPot V) μ hP hC.le rfl hbound hg
  have hi : fieldPot V ≤ C * H n (m-1) := fieldPot_initial (by omega) hn hnq
  have hs : C * H n (m-1) ≤ B := by
    exact (mul_le_mul_of_nonneg_left (chooseBound hm hmn) hC.le).trans
      (scaleBound (by omega) hn hq')
  have hCB : C ≤ B :=
    (by simpa using mul_le_mul_of_nonneg_left (H_ge_one (k := m-1) hn) hC.le :
      C ≤ C * H n (m-1)).trans hs
  have hE : lowerEstimate m n = A/(32*B) := by unfold lowerEstimate A B; ring
  have hlarge : 32*B < A := by
    rw [hE] at hsmall
    simpa only [one_mul] using
      (lt_div_iff₀ (by positivity : 0 < 32*B)).mp (lt_of_not_ge hsmall)
  have hAb : A ≤ H n n := chooseMain hn
  have hprod : B * lowerEstimate m n = A/32 := by
    rw [hE]
    field_simp
  apply le_of_not_gt
  intro hlt
  have hstrict := mul_lt_mul_of_pos_left hlt hC
  have hprod' := mul_le_mul_of_nonneg_right hCB
    (show 0 ≤ lowerEstimate m n by linarith [lt_of_not_ge hsmall])
  linarith only [hstrict, hprod', hprod, hlarge, hAb, hlim, hi, hs, hB]

end OMA.Mo201527

open OMA.S_mo_201527 OMA.Mo201527

theorem OMA.solution : type_of% @OMA.S_mo_201527.main := by
  intro m n hm hmn
  let S := Set.range (fun t => cappedMean m t (uniform m n))
  have hne : S.Nonempty := ⟨cappedMean m 0 (uniform m n), ⟨0, rfl⟩⟩
  have hu : upperEstimate m n ∈ upperBounds S := by
    rintro _ ⟨t, rfl⟩
    exact uniformUpper hm hmn t
  have hb : BddAbove S := ⟨upperEstimate m n, hu⟩
  have hL := isLUB_csSup hne hb
  exact ⟨sSup S, hL, uniformLower hm hmn (fun t => hL.1 ⟨t,rfl⟩), hL.2 hu⟩

