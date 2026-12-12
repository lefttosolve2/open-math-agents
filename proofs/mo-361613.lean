import OMAStatements.S_mo_361613
import Mathlib

/-!
# Bandwidth of an arbitrary finite subgraph of the square grid

Conjectured in Jordi Petit, Layout Problems (2001), Ch. 4, p. 121.
Asked by Mingda Qiao at https://mathoverflow.net/questions/361613.
The argument gives a stronger layout property. We shear each row by an
integer f(y), changing by at most one from row to row. Each column after
the shear has O(√n) vertices, so sorting by column proves the claim.

Start with L a power of 256 just above √n. At round j let d = 2^j and
W = L/d^8. Given a density bound on every interval of W columns, we
obtain one on intervals of r = W/256 columns. The new shift has uniform
marginals in [0,W), realized by folded walks between random cyclic labels.
It can change only across row boundaries assigned to this round.

Blocks of 4dW rows have separate random labels within each parity class.
Translating a pair of endpoint labels gives a fourth moment bound. To
control every window at once, test windows of a slightly larger size.
A bad r-window forces many bad enlarged windows. Their total fourth
moment is too small for this to happen in every labeling.

All averages are finite. No a priori bound on the shape or diameter of
the vertex set is required. The order of growth is the goal here.
-/

noncomputable section
namespace GridBW
open Finset

def avg {Ω : Type} [Fintype Ω] (f : Ω → ℝ) : ℝ := (∑ ω, f ω) / (Fintype.card Ω : ℝ)

def stepY (d : ℕ) (y : ℤ) : ℤ := (y + d) / (2 * (d : ℤ))
def rowBlock (W d : ℕ) (y : ℤ) : ℤ := stepY d y / (2 * (W : ℤ))

def hit (r : ℕ) (t x : ℤ) : ℝ := if t ≤ x ∧ x < t + (r : ℤ) then 1 else 0

def count (V : Finset (ℤ × ℤ)) (f : ℤ → ℤ) (r : ℕ) (t : ℤ) : ℝ :=
  ∑ p ∈ V, hit r t (p.1 + f p.2)

def Density (V : Finset (ℤ × ℤ)) (f : ℤ → ℤ) (r : ℕ) (C : ℝ) : Prop :=
  ∀ t : ℤ, count V f r t ≤ C * r

def A : ℝ := 8192

def rate (L d : ℕ) : ℝ := A * (2 - 1 / (d : ℝ)) * L

def Improves : Prop :=
  ∀ (V : Finset (ℤ × ℤ)) (f : ℤ → ℤ) (L d r : ℕ),
    0 < d → 0 < r → L = 256 * r * d ^ 8 → V.card ≤ L ^ 2 →
    Density V f (256 * r) (rate L d) →
    ∃ g : ℤ → ℤ, (∀ y : ℤ, |g (y + 1) - g y| ≤ stepY d (y + 1) - stepY d y) ∧
      Density V (fun y => f y + g y) r (rate L (2 * d))

end GridBW
end

noncomputable section
namespace GridBW
open Finset

namespace Mom

private lemma quadratic_bound {x μ B : ℝ} (hx : 0 ≤ x) (hxB : x ≤ B) :
    (x - μ)^2 ≤ (B - 2 * μ) * (x - μ) + B * μ := by
  nlinarith only [mul_le_mul_of_nonneg_left hxB hx, sq_nonneg μ]

private lemma fourth_bound {x μ B : ℝ} (z : ℝ)
    (hx : 0 ≤ x) (hxB : x ≤ B) (hμ : 0 ≤ μ) (hμB : μ ≤ B) :
    (z + (x - μ))^4 ≤ z^4 + (8 * z^2 + 3 * B^2) * B * μ +
      (4 * z^3 + (8 * z^2 + 3 * B^2) * (B - 2 * μ)) * (x - μ) := by
  have h₁ : (x - μ)^2 ≤ B^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ B - (x - μ) by linarith)
      (show 0 ≤ B + (x - μ) by linarith)]
  have h₂ := mul_le_mul_of_nonneg_left (quadratic_bound (μ := μ) hx hxB)
    (show 0 ≤ 8 * z^2 + 3 * B^2 by positivity)
  have h₃ := mul_le_mul_of_nonneg_left h₁ (sq_nonneg (x - μ))
  have h₄ := sq_nonneg (z * (x - μ) - (x - μ)^2)
  linarith only [h₂, h₃, h₄]

private lemma sum_affine {Ω : Type*} [Fintype Ω] {M : ℕ} (hM : 0 < M)
    (τ : Fin M → Equiv.Perm Ω) (f g r t : Ω → ℝ) (μ : ℝ)
    (hmean : ∀ ω, ∑ k, f (τ k ω) = (M : ℝ) * μ)
    (hbound : ∀ ω k, g (τ k ω) ≤ r ω + t ω * (f (τ k ω) - μ)) :
    ∑ ω, g ω ≤ ∑ ω, r ω := by
  have step (ω : Ω) : ∑ k, g (τ k ω) ≤ (M : ℝ) * r ω := by
    refine (Finset.sum_le_sum (s := Finset.univ) (fun k _ => hbound ω k)).trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hmean]
    simp
  have h := Finset.sum_le_sum (s := Finset.univ) (fun ω _ => step ω)
  rw [Finset.sum_comm, ← Finset.mul_sum] at h
  simp only [Equiv.sum_comp, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h
  exact (mul_le_mul_iff_right₀ (show 0 < (M : ℝ) by exact_mod_cast hM)).mp h

private lemma peel_moments {Ω : Type*} [Fintype Ω] [Nonempty Ω] {M : ℕ}
    (hM : 0 < M) (τ : Fin M → Equiv.Perm Ω) (f z : Ω → ℝ) (μ B : ℝ)
    (hf : ∀ ω, 0 ≤ f ω ∧ f ω ≤ B) (hμ : 0 ≤ μ)
    (hmean : ∀ ω, ∑ k, f (τ k ω) = (M : ℝ) * μ)
    (hfix : ∀ ω k, z (τ k ω) = z ω) :
    (∑ ω, (z ω + (f ω - μ))^2) ≤ ∑ ω, (z ω^2 + B * μ) ∧
    (∑ ω, (z ω + (f ω - μ))^4) ≤ ∑ ω, (z ω^4 + (8 * z ω^2 + 3 * B^2) * B * μ) := by
  obtain ⟨ω₀⟩ := ‹Nonempty Ω›
  have hμB : μ ≤ B := by
    apply (mul_le_mul_iff_right₀ (show 0 < (M : ℝ) by exact_mod_cast hM)).mp
    rw [← hmean ω₀]
    simpa using Finset.sum_le_sum (s := Finset.univ)
      (fun k _ => (hf (τ k ω₀)).2)
  constructor
  · refine sum_affine hM τ f (fun ω => (z ω + (f ω - μ))^2)
      (fun ω => z ω^2 + B * μ) (fun ω => 2 * z ω + (B - 2 * μ)) μ hmean ?_
    intro ω k
    rw [hfix]
    linear_combination quadratic_bound (μ := μ) (hf (τ k ω)).1 (hf (τ k ω)).2
  · refine sum_affine hM τ f (fun ω => (z ω + (f ω - μ))^4)
      (fun ω => z ω^4 + (8 * z ω^2 + 3 * B^2) * B * μ)
      (fun ω => 4 * z ω^3 + (8 * z ω^2 + 3 * B^2) * (B - 2 * μ)) μ hmean ?_
    intro ω k
    rw [hfix]
    exact fourth_bound (z ω) (hf (τ k ω)).1 (hf (τ k ω)).2 hμ hμB

private lemma extend_fourth {W C B D μ Q R : ℝ} (hB : 0 ≤ B) (hμ : 0 ≤ μ)
    (hC : 0 ≤ C) (hBD : B ≤ D) (hW : W ≤ D)
    (hQ : Q ≤ C * (B * W)) (hR : R ≤ C * (100 * B^2 * D * W)) :
    R + (8 * Q + C * (3 * B^2)) * B * μ ≤ C * (100 * B^2 * D * (μ + W)) := by
  have hQD : Q ≤ C * (B * D) :=
    hQ.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW hB) hC)
  have h₂ : C * (3 * B^2) ≤ C * (3 * B * D) := by
    apply mul_le_mul_of_nonneg_left _ hC
    nlinarith only [mul_le_mul_of_nonneg_left hBD hB]
  have h₃ : 8 * Q + C * (3 * B^2) ≤ C * (100 * B * D) := by
    have hD := hB.trans hBD
    linarith only [hQD, h₂, show 0 ≤ C * B * D by positivity]
  rw [mul_add (100 * B^2 * D), mul_add C, add_comm (C * (100 * B^2 * D * μ))]
  apply add_le_add hR
  convert mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₃ hB) hμ using 1
  ring

end Mom

/-- Fourth-moment bound by successively averaging the coordinate permutations. -/
theorem moment4 {Ω : Type} [Fintype Ω] [Nonempty Ω] {M : ℕ} (hM : 0 < M)
    (s : Finset ℤ) (X : ℤ → Ω → ℝ) (μ : ℤ → ℝ) (B D : ℝ)
    (hB : 0 ≤ B) (hBD : B ≤ D) (hμ : ∀ i ∈ s, 0 ≤ μ i)
    (hsum : ∑ i ∈ s, μ i ≤ D)
    (hX : ∀ i ∈ s, ∀ ω, 0 ≤ X i ω ∧ X i ω ≤ B)
    (τ : ℤ → Fin M → Equiv.Perm Ω)
    (hfix : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ k ω, X j (τ i k ω) = X j ω)
    (hmean : ∀ i ∈ s, ∀ ω, avg (fun k => X i (τ i k ω)) = μ i) :
    avg (fun ω => (∑ i ∈ s, (X i ω - μ i)) ^ 4) ≤
      100 * B ^ 2 * D * ∑ i ∈ s, μ i := by

  let C := (Fintype.card Ω : ℝ)
  have hC : 0 < C := by
    exact Nat.cast_pos.mpr Fintype.card_pos
  have key (t : Finset ℤ) (ht : t ⊆ s) :
      (∑ ω, (∑ j ∈ t, (X j ω - μ j))^2) ≤ C * (B * ∑ j ∈ t, μ j) ∧
      (∑ ω, (∑ j ∈ t, (X j ω - μ j))^4) ≤ C * (100 * B^2 * D * ∑ j ∈ t, μ j) := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      have his : i ∈ s := ht (mem_insert_self i t)
      have hts : t ⊆ s := (Finset.subset_insert i t).trans ht
      obtain ⟨hq, hr⟩ := ih hts
      let z (ω : Ω) := ∑ j ∈ t, (X j ω - μ j)
      have hmax : ∑ j ∈ t, μ j ≤ D :=
        (Finset.sum_le_sum_of_subset_of_nonneg hts (fun j hj _ => hμ j hj)).trans hsum
      have hfix' (ω : Ω) (k : Fin M) : z (τ i k ω) = z ω := by
        apply Finset.sum_congr rfl
        intro j hj
        have hij : i ≠ j := by rintro rfl; exact hi hj
        rw [hfix i his j (hts hj) hij]
      have hmean' (ω : Ω) : ∑ k, X i (τ i k ω) = (M : ℝ) * μ i := by
        have h := hmean i his ω
        rw [avg, Fintype.card_fin, div_eq_iff (by positivity), mul_comm] at h
        exact h
      obtain ⟨h₂,h₄⟩ := Mom.peel_moments hM (τ i) (X i) z (μ i) B
        (hX i his) (hμ i his) hmean' hfix'
      have hz (ω : Ω) :
          ∑ j ∈ insert i t, (X j ω - μ j) = z ω + (X i ω - μ i) := by
        rw [Finset.sum_insert hi, add_comm]
      simp only [hz, Finset.sum_insert hi]
      constructor
      · refine h₂.trans ?_
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        change (∑ ω, z ω^2) + C * (B * μ i) ≤ C * (B * (μ i + ∑ j ∈ t, μ j))
        rw [mul_add B, mul_add C, add_comm (C * (B * μ i))]
        exact add_le_add_left hq _
      · refine h₄.trans ?_
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
          Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
        exact Mom.extend_fourth hB (hμ i his) hC.le hBD hmax hq hr
  rw [avg, div_le_iff₀ hC, mul_comm]
  exact (key s (Finset.Subset.refl s)).2

end GridBW
end

noncomputable section
namespace GridBW
open Finset

namespace Ramp

/-- Walk forwards on the cycle, stopping at the target. -/
def walk {n : ℕ} (a b : Fin n) (t : ℕ) : Fin n :=
  a + ⟨min t (b - a).val, (min_le_right _ _).trans_lt (b - a).isLt⟩

/-- Fold the cycle into two oppositely oriented copies of the same interval. -/
def tent {n : ℕ} (a : Fin n) : ℤ :=
  min (a.val : ℤ) ((n : ℤ) - 1 - a.val)

lemma walk_start {n : ℕ} (a b : Fin n) : walk a b 0 = a := by
  let : NeZero n := ⟨by have := a.isLt; omega⟩
  unfold walk
  conv_rhs => rw [← add_zero a]
  congr 1

lemma walk_end {n : ℕ} (a b : Fin n) : walk a b n = b := by
  let : NeZero n := ⟨by have := a.isLt; omega⟩
  have he : walk a b n = a + (b - a) := by
    unfold walk
    congr 1
    exact Fin.ext (min_eq_right (b - a).isLt.le)
  rw [he, add_comm, sub_add_cancel]

lemma walk_shift {n : ℕ} (a b k : Fin n) (t : ℕ) :
    walk (a + k) (b + k) t = walk a b t + k := by
  let : NeZero n := ⟨by have := a.isLt; omega⟩
  unfold walk
  rw [add_right_comm]
  congr 1
  apply Fin.ext
  simp only [add_sub_add_right_eq_sub]

lemma tent_step {n : ℕ} (a : Fin n) (hn : 1 < n) :
    |tent (a + ⟨1,hn⟩) - tent a| ≤ 1 := by
  rw [abs_le]
  unfold tent
  rw [Fin.val_add]
  by_cases h : a.val + 1 < n
  · rw [Nat.mod_eq_of_lt h]
    omega
  · have he : a.val + 1 = n := by omega
    simp only [he, Nat.mod_self]
    omega

lemma walk_step {n : ℕ} (hn : 1 < n) (a b : Fin n) (t : ℕ) :
    |tent (walk a b (t+1)) - tent (walk a b t)| ≤ 1 := by
  by_cases h : t < (b - a).val
  · have he : walk a b (t+1) = walk a b t + (⟨1,hn⟩ : Fin n) := by
      unfold walk
      rw [add_assoc]
      congr 1
      rw [Fin.ext_iff, Fin.val_add]
      change min (t+1) (b-a).val = (min t (b-a).val + 1) % n
      rw [min_eq_left h, min_eq_left h.le, Nat.mod_eq_of_lt (lt_of_le_of_lt h (b-a).isLt)]
    rw [he]
    exact tent_step _ hn
  · have he : walk a b (t+1) = walk a b t := by
      unfold walk
      congr 1
      apply Fin.ext
      exact (min_eq_right (by omega : (b-a).val ≤ t+1)).trans (min_eq_right (by omega)).symm
    rw [he,sub_self,abs_zero]
    decide

lemma tent_range {W : ℕ} (a : Fin (2*W)) : 0 ≤ tent a ∧ tent a < (W : ℤ) := by
  unfold tent
  omega

lemma tent_avg (W : ℕ) (hW : 0 < W) (F : ℤ → ℝ) :
    avg (fun k : Fin (2 * W) => F (tent k)) = avg (fun j : Fin W => F (j.val : ℤ)) := by
  rw [two_mul]
  have first (i : Fin W) : tent (Fin.castAdd W i) = i.val := by
    unfold tent
    rw [Fin.val_castAdd]
    omega
  have second (i : Fin W) : tent (Fin.natAdd W i) = (Fin.revPerm i).val := by
    unfold tent
    rw [Fin.val_natAdd, Fin.revPerm_apply, Fin.val_rev]
    omega
  unfold avg
  rw [Fin.sum_univ_add]
  simp only [first, second, Fintype.card_fin, Nat.cast_add]
  rw [Equiv.sum_comp Fin.revPerm (fun i : Fin W => F (i.val : ℤ))]
  have hp : 0 < (W : ℝ) := by exact_mod_cast hW
  field_simp

def level {n : ℕ} (v : ℤ → Fin n) (z : ℤ) : ℤ :=
  tent (walk (v (z / n)) (v (z / n + 1)) (z % (n:ℤ)).toNat)

lemma level_form {n : ℕ} (v : ℤ → Fin n) {r q z : ℤ}
    (h0 : 0 ≤ r) (hl : r < (n : ℤ)) (hz : z = r + q*n) :
    level v z = tent (walk (v q) (v (q+1)) r.toNat) := by
  unfold level
  rw [hz, Int.add_mul_ediv_right _ _ (by omega), Int.ediv_eq_zero_of_lt h0 hl, zero_add,
    Int.add_mul_emod_self_right, Int.emod_eq_of_lt h0 hl]

lemma level_step {n : ℕ} (hn : 1 < n) (v : ℤ → Fin n) (z : ℤ) :
    |level v (z+1) - level v z| ≤ 1 := by
  let r := z % (n:ℤ)
  let q := z / (n:ℤ)
  have h0 : 0 ≤ r := Int.emod_nonneg z (by omega)
  have hl : r < (n : ℤ) := Int.emod_lt_of_pos z (by omega)
  have hz : z = r + q * (n : ℤ) := by
    dsimp [r, q]
    rw [mul_comm (z / _)]
    exact (Int.emod_add_mul_ediv _ _).symm
  rw [level_form v h0 hl hz]
  by_cases h : r + 1 < (n : ℤ)
  · have hz' : z + 1 = (r + 1) + q * (n : ℤ) := by omega
    rw [level_form v (by omega) h hz', show (r + 1).toNat = r.toNat + 1 by omega]
    exact walk_step hn _ _ _
  · have hz' : z + 1 = 0 + (q + 1) * (n : ℤ) := by
      rw [add_mul, one_mul]
      omega
    rw [level_form v (le_refl 0) (by omega) hz', Int.toNat_zero, walk_start]
    have hw := walk_step hn (v q) (v (q+1)) r.toNat
    rw [show r.toNat + 1 = n by omega, walk_end] at hw
    exact hw

lemma level_stepY {n d : ℕ} (hn : 1 < n) (hd : 0 < d) (v : ℤ → Fin n) (y : ℤ) :
    |level v (stepY d (y+1)) - level v (stepY d y)| ≤ stepY d (y+1) - stepY d y := by
  have hp : 0 < 2 * (d : ℤ) := by omega
  have hl : stepY d y ≤ stepY d (y+1) := Int.ediv_le_ediv hp (by omega)
  have hu := Int.ediv_le_ediv hp
    (show y + 1 + d ≤ y + d + 1 * (2 * (d : ℤ)) by omega)
  rw [Int.add_mul_ediv_right _ _ hp.ne'] at hu
  change stepY d (y+1) ≤ stepY d y + 1 at hu
  rcases (show stepY d (y+1) = stepY d y ∨ stepY d (y+1) = stepY d y + 1 by omega) with he|he
  · rw [he, sub_self, abs_zero, sub_self]
  · rw [he, add_sub_cancel_left]
    exact level_step hn v _

lemma level_row {W d : ℕ} (v : ℤ → Fin (2 * W)) (y : ℤ) :
    level v (stepY d y) =
      tent (walk (v (rowBlock W d y)) (v (rowBlock W d y + 1))
        (stepY d y % (2 * (W : ℤ))).toNat) := by
  unfold level rowBlock
  rw [Nat.cast_mul, Nat.cast_ofNat]

/-- Endpoint labels are random on a finite set of sites, and zero elsewhere. -/
def label {n : ℕ} [NeZero n] (I : Finset ℤ) (ω : I → Fin n) (i : ℤ) : Fin n :=
  if h : i ∈ I then ω ⟨i,h⟩ else 0

/-- Rotate both ends of a block simultaneously. -/
def bump {n : ℕ} [NeZero n] (I : Finset ℤ) (i : ℤ) (k : Fin n) :
    Equiv.Perm (I → Fin n) :=
  Equiv.addRight (fun j : I => if j.val = i ∨ j.val = i + 1 then k else 0)

lemma label_bump {n : ℕ} [NeZero n] (I : Finset ℤ) (i j : ℤ) (hj : j ∈ I)
    (k : Fin n) (ω : I → Fin n) :
    label I (bump I i k ω) j = label I ω j + (if j = i ∨ j = i + 1 then k else 0) := by
  rw [label, label, dif_pos hj, dif_pos hj]
  rfl

lemma level_fixed {W d : ℕ} [NeZero (2 * W)] (I : Finset ℤ) (i j y : ℤ)
    (hp : i % 2 = j % 2) (hne : i ≠ j) (hy : rowBlock W d y = j)
    (hj : j ∈ I) (hjs : j + 1 ∈ I) (k : Fin (2 * W)) (ω : I → Fin (2 * W)) :
    level (label I (bump I i k ω)) (stepY d y) = level (label I ω) (stepY d y) := by
  rw [level_row, level_row, hy, label_bump I i j hj, label_bump I i (j+1) hjs,
    if_neg (show ¬ (j = i ∨ j = i + 1) by omega),
    if_neg (show ¬ (j + 1 = i ∨ j + 1 = i + 1) by omega), add_zero, add_zero]

lemma level_avg {W d : ℕ} [NeZero (2 * W)] (hW : 0 < W)
    (I : Finset ℤ) (y : ℤ) (hj : rowBlock W d y ∈ I) (hjs : rowBlock W d y + 1 ∈ I)
    (ω : I → Fin (2 * W)) (F : ℤ → ℝ) :
    avg (fun k => F (level (label I (bump I (rowBlock W d y) k ω)) (stepY d y))) =
      avg (fun j : Fin W => F (j.val : ℤ)) := by
  rw [← tent_avg W hW F]
  let a := walk (label I ω (rowBlock W d y)) (label I ω (rowBlock W d y + 1))
    (stepY d y % (2 * (W : ℤ))).toNat
  have he (k : Fin (2 * W)) :
      level (label I (bump I (rowBlock W d y) k ω)) (stepY d y) = tent (a + k) := by
    rw [level_row, label_bump I _ _ hj, label_bump I _ _ hjs, if_pos (Or.inl rfl),
      if_pos (Or.inr rfl), walk_shift]
  simp only [he, avg]
  exact congrArg (· / _) (Equiv.sum_comp (Equiv.addLeft a) (fun j => F (tent j)))

end Ramp

open Ramp in
theorem interpolate (Y : Finset ℤ) (W d : ℕ) (hW : 0 < W) (hd : 0 < d) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω)
      (g : Ω → ℤ → ℤ) (τ : ℤ → Fin (2 * W) → Equiv.Perm Ω),
      (∀ ω y, |g ω (y + 1) - g ω y| ≤ stepY d (y + 1) - stepY d y) ∧
      (∀ ω y, 0 ≤ g ω y ∧ g ω y < (W : ℤ)) ∧
      (∀ i j : ℤ, i % 2 = j % 2 → i ≠ j → ∀ y ∈ Y, rowBlock W d y = j →
        ∀ k ω, g (τ i k ω) y = g ω y) ∧
      (∀ y ∈ Y, ∀ ω, ∀ F : ℤ → ℝ,
        avg (fun k => F (g (τ (rowBlock W d y) k ω) y)) =
          avg (fun j : Fin W => F (j.val : ℤ))) := by
  let : NeZero (2 * W) := ⟨by omega⟩
  let I := Y.image (rowBlock W d) ∪ Y.image (fun y => rowBlock W d y + 1)
  have mem (y : ℤ) (hy : y ∈ Y) : rowBlock W d y ∈ I ∧ rowBlock W d y + 1 ∈ I :=
    ⟨mem_union_left _ (mem_image_of_mem _ hy), mem_union_right _ (mem_image_of_mem _ hy)⟩
  refine ⟨(I → Fin (2 * W)), inferInstance, inferInstance,
    fun ω y => level (label I ω) (stepY d y), bump I, ?_, ?_, ?_, ?_⟩
  · intro ω y
    exact level_stepY (by omega) hd _ _
  · intro ω y
    exact tent_range _
  · intro i j hp hne y hy hb k ω
    have hm := mem y hy
    rw [hb] at hm
    exact level_fixed I i j y hp hne hb hm.1 hm.2 k ω
  · intro y hy ω F
    exact level_avg hW I y (mem y hy).1 (mem y hy).2 ω F

end GridBW
end

namespace GridBW
open Finset

namespace Sel

/-- Every shifted window covers the original interval. -/
private lemma count_widen (V : Finset (ℤ × ℤ)) (f : ℤ → ℤ) (r a : ℕ)
    (t u : ℤ) (hu : u ∈ Icc (t - a) t) :
    count V f r t ≤ count V f (r + a) u := by
  obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hu
  apply Finset.sum_le_sum
  intro p _
  unfold hit
  split <;> split <;> norm_num
  omega

end Sel

/-- A bad width-r window forces a + 1 large errors among the wider windows.
Only finitely many starts are needed, even though the grid is unbounded. -/
theorem select {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (V : Finset (ℤ × ℤ)) (F : Ω → ℤ → ℤ) (r a : ℕ)
    (μ : ℤ → ℝ) (C' E η : ℝ)
    (hE : 0 ≤ E) (hη : 0 < η)
    (hgap : ∀ t, μ t + η ≤ C' * r)
    (hmass : ∀ T : Finset ℤ, ∑ t ∈ T, μ t ≤ (V.card : ℝ) * ↑(r + a))
    (hfourth : ∀ t, avg (fun ω => (count V (F ω) (r+a) t - μ t)^4) ≤ E * μ t)
    (he : E * ((V.card : ℝ) * ↑(r + a)) < (a + 1 : ℝ) * η^4) :
    ∃ ω, Density V (F ω) r C' := by
  classical
  by_contra hnone
  unfold Density at hnone
  push Not at hnone
  choose t ht using hnone
  let I (ω : Ω) := Icc (t ω - a) (t ω)
  let T := Finset.univ.biUnion I
  let err (ω : Ω) (u : ℤ) := (count V (F ω) (r+a) u - μ u)^4
  have lower (ω : Ω) : (a + 1 : ℝ) * η^4 ≤ ∑ u ∈ T, err ω u := by
    have hcard : (I ω).card = a + 1 := by
      rw [show I ω = Icc (t ω - a) (t ω) by rfl, Int.card_Icc]
      omega
    have hsub : I ω ⊆ T :=
      fun _ hu => Finset.mem_biUnion.mpr ⟨ω, Finset.mem_univ ω, hu⟩
    calc
      _ = ∑ _u ∈ I ω, η^4 := by simp [hcard]
      _ ≤ ∑ u ∈ I ω, err ω u := by
        refine Finset.sum_le_sum (fun u hu => ?_)
        apply pow_le_pow_left₀ hη.le
        have hcount := Sel.count_widen V (F ω) r a (t ω) u hu
        linarith only [hcount, hgap u, ht ω]
      _ ≤ ∑ u ∈ T, err ω u :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by unfold err; positivity)
  have hC : 0 < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine he.not_ge ?_
  calc
    _ ≤ avg (fun ω => ∑ u ∈ T, err ω u) := by
      rw [avg, le_div_iff₀ hC, mul_comm]
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun ω _ => lower ω)
    _ = ∑ u ∈ T, avg (fun ω => err ω u) := by
      simp only [avg]
      rw [Finset.sum_comm, Finset.sum_div]
    _ ≤ ∑ u ∈ T, E * μ u := Finset.sum_le_sum (fun u _ => hfourth u)
    _ ≤ E * ((V.card : ℝ) * ↑(r + a)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hmass T) hE

end GridBW

namespace GridBW
namespace Num

private lemma budget (r d L : ℝ) (hr : 0 < r) (hd : 1 ≤ d) (hL : L = 256 * r * d^8) :
    800 * (2048 * d * r^2)^2 * (4 * A * L * r) * (L^2 * (2 * r)) <
      r / (16 * d) * (A * L * r / (4 * d))^4 := by
  have hd0 : 0 < d := by linarith
  subst L
  unfold A
  field_simp
  ring_nf
  linarith

private lemma gap (r d L a : ℝ) (hd : 0 < d) (hL : 0 < L)
    (ha : 0 ≤ a) (hb : a * (16 * d) ≤ r) :
    A * (2 - 1 / d) * L * (r + a) + A * L * r / (4 * d) ≤
      A * (2 - 1 / (2 * d)) * L * r := by
  unfold A
  field_simp
  nlinarith only [ha, hb, mul_nonneg ha hd.le]

end Num

/-- Choose the width increment and error allowance while keeping the total
fourth-moment bound below the threshold in the selection lemma. -/
theorem numerics (N L d r : ℕ) (hd : 0 < d) (hr : 0 < r)
    (hl : L = 256 * r * d ^ 8) (hn : N ≤ L ^ 2) :
    ∃ (a : ℕ) (B D η : ℝ),
      0 ≤ B ∧ B ≤ D ∧ 0 < η ∧
      4 * (d : ℝ) * ↑(256 * r : ℕ) * ↑(r + a) ≤ B ∧
      rate L d * ↑(r + a) ≤ D ∧
      rate L d * ↑(r + a) + η ≤ rate L (2*d) * r ∧
      800 * B ^ 2 * D * ((N : ℝ) * ↑(r + a)) < (a + 1 : ℝ) * η^4 := by
  let a := r / (16 * d)
  have hA : 0 < A := by norm_num [A]
  have hd1 : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast hd
  have hr0 : 0 < (r : ℝ) := by exact_mod_cast hr
  have hL : (L : ℝ) = 256 * r * (d : ℝ)^8 := by exact_mod_cast hl
  have hL0 : 0 < (L : ℝ) := by rw [hL]; positivity
  have hN : (N : ℝ) ≤ (L : ℝ)^2 := by exact_mod_cast hn
  have hlen : ((r + a : ℕ) : ℝ) ≤ 2 * r := by
    have : a ≤ r := Nat.div_le_self ..
    exact_mod_cast (show r + a ≤ 2 * r by omega)
  have hfloor : (a : ℝ) * (16 * d) ≤ r := by
    exact_mod_cast Nat.div_mul_le_self r (16 * d)
  have hceil : (r : ℝ) / (16 * d) ≤ a + 1 := by
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact_mod_cast (Nat.lt_mul_div_succ r (by positivity : 0 < 16 * d)).le
  refine ⟨a, 2048 * d * (r : ℝ)^2, 4 * A * L * r, A * L * r / (4 * d),
    by positivity, ?_, by positivity, ?_, ?_, ?_, ?_⟩
  · rw [hL]
    unfold A
    field_simp
    linarith only [one_le_pow₀ hd1 (n := 7)]
  · calc
      _ ≤ 4 * (d : ℝ) * ↑(256 * r : ℕ) * (2 * r) := by gcongr
      _ = _ := by push_cast; ring
  · calc
      _ ≤ 2 * A * L * ((r + a : ℕ) : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [mul_comm 2 A]
        exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hA.le
      _ ≤ 2 * A * L * (2 * r) := by gcongr
      _ = _ := by ring
  · unfold rate
    push_cast
    exact Num.gap r d L a hd0 hL0 (by positivity) hfloor
  · calc
      _ ≤ 800 * (2048 * d * (r : ℝ)^2)^2 * (4 * A * L * r) *
          ((L : ℝ)^2 * (2 * r)) := by gcongr
      _ < _ := (Num.budget r d L hr0 hd1 hL).trans_le
        (mul_le_mul_of_nonneg_right hceil (by positivity))

end GridBW

noncomputable section
namespace GridBW.Core
open Finset

private lemma avg_sum {ι Ω : Type} [Fintype Ω] (s : Finset ι) (f : Ω → ι → ℝ) :
    avg (fun ω => ∑ i ∈ s, f ω i) = ∑ i ∈ s, avg (fun ω => f ω i) := by
  unfold avg
  rw [sum_comm, sum_div]

private lemma hit_nonneg (r : ℕ) (t x : ℤ) : 0 ≤ hit r t x := by
  unfold hit
  split <;> norm_num

private lemma count_nonneg (V : Finset (ℤ × ℤ)) (f : ℤ → ℤ) (r : ℕ) (t : ℤ) :
    0 ≤ count V f r t :=
  sum_nonneg fun _ _ => hit_nonneg ..

private lemma hit_card {ι : Type} (s : Finset ι) (f : ι → ℤ) (r : ℕ) (z : ℤ) :
    (∑ i ∈ s, hit r z (f i)) = ((s.filter (fun i => z ≤ f i ∧ f i < z + (r:ℤ))).card : ℝ) := by
  simp only [hit, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma mass_count (V : Finset (ℤ × ℤ)) (f : ℤ → ℤ) (r : ℕ) (T : Finset ℤ) :
    ∑ t ∈ T, count V f r t ≤ (V.card : ℝ) * r := by
  unfold count
  rw [sum_comm]
  have hh (x : ℤ) : ∑ t ∈ T, hit r t x ≤ (r : ℝ) := by
    have sub : (T.filter (fun t => t ≤ x ∧ x < t + (r : ℤ))) ⊆ Ico (x+1-r) (x+1) := by
      intro t ht
      simp only [mem_filter, mem_Ico] at *
      omega
    have h := card_le_card sub
    rw [Int.card_Ico, show x+1-(x+1-(r:ℤ)) = r by ring, Int.toNat_natCast] at h
    simp only [hit, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast h
  calc
    _ ≤ ∑ _p ∈ V, (r : ℝ) := sum_le_sum fun p _ => hh (p.1 + f p.2)
    _ = _ := by simp

def mean (V : Finset (ℤ × ℤ)) (f : ℤ → ℤ) (W s : ℕ) (t : ℤ) : ℝ :=
  avg (fun j : Fin W => count V (fun y => f y + (j.val : ℤ)) s t)

private lemma mean_nn (V : Finset (ℤ × ℤ)) (f : ℤ → ℤ) (W s : ℕ) (t : ℤ) :
    0 ≤ mean V f W s t :=
  div_nonneg (sum_nonneg fun _ _ => count_nonneg ..) (by positivity)

private lemma mean_mass (V : Finset (ℤ × ℤ)) (f : ℤ → ℤ) (W s : ℕ) (hw : 0 < W)
    (T : Finset ℤ) : ∑ t ∈ T, mean V f W s t ≤ (V.card : ℝ) * s := by
  unfold mean avg
  rw [← sum_div, sum_comm, Fintype.card_fin, div_le_iff₀ (by positivity)]
  calc
    _ ≤ ∑ _j : Fin W, (V.card : ℝ) * s :=
      sum_le_sum fun j _ => mass_count V (fun y => f y + (j.val : ℤ)) s T
    _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma move_interval (x t : ℤ) (W s : ℕ) :
    (∑ j : Fin W, hit s t (x + (j.val : ℤ))) ≤
      ∑ z ∈ Ico t (t + s), hit W (z+1-W) x := by
  rw [hit_card univ (fun j : Fin W => x + (j.val : ℤ))]
  simp only [hit, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun j : Fin W => x + (j.val : ℤ))
  · intro j h
    simp only [mem_coe, mem_filter, mem_Ico] at *
    omega
  · intro i _ j _ hij
    apply Fin.ext
    dsimp at hij
    omega

private lemma bound_mean (V : Finset (ℤ × ℤ)) (f : ℤ → ℤ) (W s : ℕ)
    (hw : 0 < W) (C : ℝ) (h : Density V f W C) (t : ℤ) :
    mean V f W s t ≤ C * s := by
  unfold mean avg count
  rw [Fintype.card_fin, div_le_iff₀ (by positivity), sum_comm]
  simp only [← add_assoc]
  calc
    _ ≤ ∑ p ∈ V, ∑ z ∈ Ico t (t + s), hit W (z+1-W) (p.1 + f p.2) :=
      sum_le_sum fun p _ => move_interval (p.1 + f p.2) t W s
    _ = ∑ z ∈ Ico t (t + s), count V f W (z+1-W) := by unfold count; rw [sum_comm]
    _ ≤ ∑ _z ∈ Ico t (t + s), C * W := sum_le_sum fun _ _ => h _
    _ = _ := by
      rw [sum_const, Int.card_Ico, add_sub_cancel_left, Int.toNat_natCast, nsmul_eq_mul]
      ring

end GridBW.Core
end

noncomputable section
namespace GridBW.Core
open Finset

private lemma row_bounds (W d : ℕ) (hw : 0 < W) (hd : 0 < d) (i y : ℤ)
    (hi : rowBlock W d y = i) :
    let a := i * (2 * (W:ℤ)) * (2 * (d:ℤ)) - d
    a ≤ y ∧ y < a + 4 * d * W := by
  have hp : 0 < 2*(W:ℤ) := by positivity
  have hq : 0 < 2*(d:ℤ) := by positivity
  unfold rowBlock stepY at hi
  have h1 := (Int.le_ediv_iff_mul_le hp).mp hi.ge
  have h2 := (Int.ediv_lt_iff_lt_mul hp).mp (show (y + d) / (2 * (d:ℤ)) / (2 * (W:ℤ)) < i+1 by omega)
  have h3 := (Int.le_ediv_iff_mul_le hq).mp h1
  have h4 := (Int.ediv_lt_iff_lt_mul hq).mp h2
  dsimp
  constructor
  · exact sub_le_iff_le_add.mpr h3
  · linarith only [h4]

private lemma count_block (W d s : ℕ) (hw : 0 < W) (hd : 0 < d)
    (V : Finset (ℤ × ℤ)) (u : ℤ → ℤ) (i t : ℤ)
    (hi : ∀ p ∈ V, rowBlock W d p.2 = i) :
    count V u s t ≤ 4 * (d:ℝ) * W * s := by
  let a := i * (2 * (W:ℤ)) * (2 * (d:ℤ)) - d
  let U := V.filter fun p => t ≤ p.1 + u p.2 ∧ p.1 + u p.2 < t + (s:ℤ)
  let b := (4 * d * W : ℕ)
  have hcard : U.card ≤ ((Ico a (a + (b:ℤ))) ×ˢ (Ico t (t + (s:ℤ)))).card := by
    apply card_le_card_of_injOn (fun p : ℤ × ℤ => (p.2, p.1 + u p.2))
    · intro p h
      obtain ⟨hp,hx⟩ := mem_filter.mp h
      have hrow := row_bounds W d hw hd i p.2 (hi p hp)
      change a ≤ p.2 ∧ p.2 < a + 4 * d * W at hrow
      apply mem_product.mpr
      exact ⟨mem_Ico.mpr (by simpa only [b, Nat.cast_mul, Nat.cast_ofNat] using hrow), mem_Ico.mpr hx⟩
    · rintro ⟨p,y⟩ _ ⟨q,z⟩ _ eq
      change (y, p + u y) = (z, q + u z) at eq
      obtain ⟨rfl,h⟩ := Prod.mk.inj eq
      exact Prod.ext (add_right_cancel h) rfl
  rw [card_product, Int.card_Ico, Int.card_Ico, add_sub_cancel_left, add_sub_cancel_left,
      Int.toNat_natCast, Int.toNat_natCast] at hcard
  unfold count
  rw [hit_card V (fun p => p.1 + u p.2)]
  exact_mod_cast hcard

def group (V : Finset (ℤ × ℤ)) (W d : ℕ) (i : ℤ) :=
  V.filter fun p => rowBlock W d p.2 = i

def idx (V : Finset (ℤ × ℤ)) (W d : ℕ) : Finset ℤ :=
  V.image fun p => rowBlock W d p.2

private lemma count_group (V : Finset (ℤ × ℤ)) (W d s : ℕ) (f : ℤ → ℤ) (t : ℤ) :
    (∑ i ∈ idx V W d, count (group V W d i) f s t) = count V f s t := by
  apply sum_fiberwise_of_maps_to (g := fun p : ℤ × ℤ => rowBlock W d p.2)
  intro p hp
  exact mem_image_of_mem _ hp

private lemma mean_group (V : Finset (ℤ × ℤ)) (W d s : ℕ) (f : ℤ → ℤ) (t : ℤ) :
    (∑ i ∈ idx V W d, mean (group V W d i) f W s t) = mean V f W s t := by
  unfold mean
  rw [← avg_sum (idx V W d) (fun j : Fin W => fun i =>
    count (group V W d i) (fun y => f y + (j.val : ℤ)) s t)]
  simp_rw [count_group]

end GridBW.Core
end

noncomputable section
namespace GridBW.Core
open Finset

/-- Split the block indices into two parities. Translating a block's endpoints
acts on no other block of its own parity. -/
private lemma two_colors {Ω : Type} [Fintype Ω] [Nonempty Ω]
    {M : ℕ} (hM : 0 < M) (I : Finset ℤ) (X : ℤ → Ω → ℝ)
    (μ : ℤ → ℝ) (B D : ℝ) (hB : 0 ≤ B) (hBD : B ≤ D)
    (hnn : ∀ i, 0 ≤ μ i) (hD : ∑ i ∈ I, μ i ≤ D)
    (hbnd : ∀ i ω, 0 ≤ X i ω ∧ X i ω ≤ B)
    (τ : ℤ → Fin M → Equiv.Perm Ω)
    (hfix : ∀ i j : ℤ, i % 2 = j % 2 → i ≠ j → ∀ k ω, X j (τ i k ω) = X j ω)
    (hmean : ∀ i ω, avg (fun k => X i (τ i k ω)) = μ i) :
    avg (fun ω => ((∑ i ∈ I, X i ω) - ∑ i ∈ I, μ i)^4) ≤
      800 * B^2 * D * ∑ i ∈ I, μ i := by
  let P := fun i : ℤ => i % 2 = 0
  let S := I.filter P
  let T := I.filter fun i => ¬ P i
  let Y := fun (s : Finset ℤ) (ω : Ω) => ∑ i ∈ s, (X i ω - μ i)
  have side (s : Finset ℤ) (hs : s ⊆ I) (hc : ∀ i ∈ s, ∀ j ∈ s, i % 2 = j % 2) :
      avg (fun ω => Y s ω ^ 4) ≤ 100 * B^2 * D * ∑ i ∈ s, μ i := by
    apply moment4 hM s X μ B D hB hBD (fun i _ => hnn i) _ (fun i _ => hbnd i) τ
      (fun i hi j hj => hfix i j (hc i hi j hj)) (fun i _ => hmean i)
    exact (sum_le_sum_of_subset_of_nonneg hs fun i _ _ => hnn i).trans hD
  have hS := side S (filter_subset _ _) (fun i hi j hj =>
    (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  have hT := side T (filter_subset _ _) (by
    intro i hi j hj
    have a : i % 2 ≠ 0 := (mem_filter.mp hi).2
    have b : j % 2 ≠ 0 := (mem_filter.mp hj).2
    omega)
  have aux (x y : ℝ) : (x+y)^4 ≤ 8*(x^4+y^4) := by
    nlinarith only [sq_nonneg ((x-y)*(x+y)), sq_nonneg ((x-y)^2)]
  have split (ω : Ω) :
      (∑ i ∈ I, X i ω) - ∑ i ∈ I, μ i = Y S ω + Y T ω := by
    unfold Y S T
    rw [sum_filter_add_sum_filter_not, sum_sub_distrib]
  have hm : (∑ i ∈ I, μ i) = (∑ i ∈ S, μ i) + ∑ i ∈ T, μ i :=
    (sum_filter_add_sum_filter_not I P μ).symm
  calc
    _ ≤ avg (fun ω => 8 * (Y S ω ^ 4 + Y T ω ^ 4)) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact sum_le_sum fun ω _ => by rw [split]; exact aux _ _
    _ = 8 * (avg (fun ω => Y S ω ^ 4) + avg (fun ω => Y T ω ^ 4)) := by
      unfold avg
      rw [← mul_sum, sum_add_distrib, mul_div_assoc, add_div]
    _ ≤ 8 * ((100 * B^2 * D * ∑ i ∈ S, μ i) + (100 * B^2 * D * ∑ i ∈ T, μ i)) :=
      mul_le_mul_of_nonneg_left (add_le_add hS hT) (by norm_num)
    _ = _ := by rw [hm]; ring

end GridBW.Core
end

noncomputable section
namespace GridBW
namespace Core
open Finset

private lemma variation {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (V : Finset (ℤ × ℤ)) (f : ℤ → ℤ) (W d s : ℕ) (hw : 0 < W) (hd : 0 < d)
    (B D : ℝ) (hb : 0 ≤ B) (hbd : B ≤ D)
    (hsize : 4 * (d : ℝ) * W * s ≤ B)
    (g : Ω → ℤ → ℤ) (τ : ℤ → Fin (2 * W) → Equiv.Perm Ω)
    (fix : ∀ i j : ℤ, i % 2 = j % 2 → i ≠ j → ∀ y ∈ V.image Prod.snd, rowBlock W d y = j →
      ∀ k ω, g (τ i k ω) y = g ω y)
    (rot : ∀ y ∈ V.image Prod.snd, ∀ ω, ∀ F : ℤ → ℝ,
      avg (fun k => F (g (τ (rowBlock W d y) k ω) y)) =
        avg (fun j : Fin W => F (j.val : ℤ)))
    (t : ℤ) (hμ : mean V f W s t ≤ D) :
    avg (fun ω => (count V (fun y => f y + g ω y) s t - mean V f W s t)^4) ≤
      800 * B ^ 2 * D * mean V f W s t := by
  let X := fun (i : ℤ) (ω : Ω) => count (group V W d i) (fun y => f y + g ω y) s t
  let μ := fun (i : ℤ) => mean (group V W d i) f W s t
  have hfix : ∀ i j : ℤ, i % 2 = j % 2 → i ≠ j → ∀ k ω, X j (τ i k ω) = X j ω := by
    intro i j h ij k ω
    apply sum_congr rfl
    intro p hp
    obtain ⟨hpv,hp'⟩ := mem_filter.mp hp
    have hy : p.2 ∈ V.image Prod.snd := mem_image_of_mem _ hpv
    have eq := fix i j h ij p.2 hy hp' k ω
    simp only [eq]
  have hmean : ∀ i ω, avg (fun k => X i (τ i k ω)) = μ i := by
    intro i ω
    unfold X μ mean count
    rw [avg_sum, avg_sum]
    apply sum_congr rfl
    intro p hp
    obtain ⟨hpv,hp'⟩ := mem_filter.mp hp
    have hy : p.2 ∈ V.image Prod.snd := mem_image_of_mem _ hpv
    have e := rot p.2 hy ω (fun x => hit s t (p.1 + (f p.2 + x)))
    rw [show rowBlock W d p.2 = i from hp'] at e
    exact e
  have hbnd (i : ℤ) (ω : Ω) : 0 ≤ X i ω ∧ X i ω ≤ B := by
    refine ⟨count_nonneg .., ?_⟩
    exact (count_block W d s hw hd (group V W d i) (fun y => f y + g ω y) i t
      (fun p hp => (mem_filter.mp hp).2)).trans hsize
  have it := two_colors (M := 2 * W) (by omega) (idx V W d) X μ B D hb hbd
    (fun _ => mean_nn ..) ((mean_group V W d s f t).le.trans hμ) hbnd τ hfix hmean
  unfold X μ at it
  simp_rw [count_group, mean_group] at it
  exact it

end Core

open GridBW.Core in
theorem improve : Improves := by
  intro V f L d r hd hr hL hn hprev
  obtain ⟨a,B,D,η,hb,hbd,hη,hsize,hD,hgap,he⟩ := numerics V.card L d r hd hr hL hn
  have hw : 0 < 256 * r := by omega
  obtain ⟨Ω,fin,ne,g,τ,hlip,_,hfix,hrot⟩ := interpolate (V.image Prod.snd) (256*r) d hw hd
  have hup := bound_mean V f (256*r) (r+a) hw _ hprev
  have hc := select V (fun ω y => f y + g ω y) r a (mean V f (256*r) (r+a))
      (rate L (2*d)) (800 * B^2 * D) η
      (by have := hb.trans hbd; positivity) hη
      (fun t => (add_le_add_left (hup t) η).trans hgap)
      (mean_mass V f (256*r) (r+a) hw)
      (fun t => variation V f (256*r) d (r+a) hw hd B D hb hbd hsize g τ hfix hrot t
        ((hup t).trans hD)) he
  obtain ⟨ω,hw'⟩ := hc
  exact ⟨g ω,hlip ω,hw'⟩

end GridBW
end

noncomputable section
namespace GridBW.Finishing
open Finset OMA.S_mo_361613

/-- A scale at which all the vertices fit under the initial density bound. -/
lemma choose_scale (n : ℕ) (hn : 0 < n) :
    ∃ k : ℕ, n ≤ (256 ^ k) ^ 2 ∧ ((256 ^ k : ℕ) : ℝ) ≤ 256 * Real.sqrt n := by
  let j := Nat.log 256 n.sqrt
  refine ⟨j + 1, ?_, ?_⟩
  · have h : n.sqrt < 256 ^ (j + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 256) _
    simpa only [pow_two] using (Nat.sqrt_lt.mp h).le
  · have h : 256 ^ j ≤ n.sqrt := Nat.pow_log_le_self _ (Nat.sqrt_pos.mpr hn).ne'
    have h' : (n.sqrt : ℝ) ≤ Real.sqrt n := by
      apply (Real.le_sqrt (by positivity) (by positivity)).mpr
      rw [pow_two]
      exact_mod_cast Nat.sqrt_le n
    rw [pow_succ', Nat.cast_mul]
    norm_num only [Nat.cast_ofNat]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact (Nat.cast_le.mpr h).trans h'

/-- The unused vertical increments after the first scales are those of ⌊y/d⌋. -/
def Slopes (d : ℕ) (f : ℤ → ℤ) : Prop :=
  ∀ y : ℤ, |f (y + 1) - f y| + ((y + 1) / (d : ℤ) - y / (d : ℤ)) ≤ 1

lemma step_split (d : ℕ) (hd : 0 < d) (y : ℤ) :
    stepY d y = y / (d : ℤ) - y / ((↑(2 * d) : ℤ)) := by
  unfold stepY
  push_cast
  rw [mul_comm (2 : ℤ), ← Int.ediv_ediv_of_nonneg (by positivity),
    ← Int.ediv_ediv_of_nonneg (by positivity)]
  rw [Int.add_ediv_of_dvd_right (dvd_refl (d : ℤ)), Int.ediv_self (by positivity : (d : ℤ) ≠ 0)]
  omega

lemma slopes_add {d : ℕ} {f g : ℤ → ℤ} (hd : 0 < d) (hf : Slopes d f)
    (hg : ∀ y : ℤ, |g (y + 1) - g y| ≤ stepY d (y + 1) - stepY d y) :
    Slopes (2 * d) (fun y => f y + g y) := by
  intro y
  specialize hf y
  specialize hg y
  rw [step_split d hd, step_split d hd] at hg
  rw [show f (y + 1) + g (y + 1) - (f y + g y) =
    (f (y + 1) - f y) + (g (y + 1) - g y) by ring]
  have ht := abs_add_le (f (y + 1) - f y) (g (y + 1) - g y)
  omega

lemma slopes_bound {e : ℕ} {f : ℤ → ℤ} (he : 0 < e) (hf : Slopes e f) (y : ℤ) :
    |f (y + 1) - f y| ≤ 1 := by
  have ht := Int.ediv_le_ediv (by positivity : (0 : ℤ) < e) (show y ≤ y + 1 by omega)
  specialize hf y
  omega

lemma initial (V : Finset (ℤ × ℤ)) (L : ℕ) (hsize : V.card ≤ L ^ 2) :
    Density V (fun _ => 0) L (rate L 1) := by
  intro t
  calc
    _ ≤ ∑ _p ∈ V, (1 : ℝ) := by
      unfold count
      refine sum_le_sum fun p _ => ?_
      unfold hit
      split <;> norm_num
    _ = (V.card : ℝ) := by simp
    _ ≤ (L : ℝ) ^ 2 := by exact_mod_cast hsize
    _ ≤ _ := by norm_num [rate, A]; nlinarith [sq_nonneg (L : ℝ)]

lemma descend (h : Improves) (V : Finset (ℤ × ℤ)) (L k : ℕ) (hsize : V.card ≤ L ^ 2) :
    ∀ (d : ℕ) (f : ℤ → ℤ), 0 < d → L = 256 ^ k * d ^ 8 → Slopes d f →
      Density V f (256 ^ k) (rate L d) →
      ∃ (e : ℕ) (g : ℤ → ℤ), 0 < e ∧ Slopes e g ∧ Density V g 1 (rate L e) := by
  induction k with
  | zero =>
    intro d f hd _ hf hden
    exact ⟨d, f, hd, hf, by simpa using hden⟩
  | succ k ih =>
    intro d f hd he hf hden
    rw [pow_succ'] at he hden
    obtain ⟨g, hg, hden'⟩ := h V f L d (256 ^ k) hd (by positivity) he hsize hden
    exact ih (2 * d) _ (by positivity) (by rw [he]; ring) (slopes_add hd hf hg) hden'

def col (f : ℤ → ℤ) (p : ℤ × ℤ) : ℤ := p.1 + f p.2

/-- Sort by shifted column, breaking ties by row. -/
def earlier (f : ℤ → ℤ) (p q : ℤ × ℤ) : Prop :=
  col f p < col f q ∨ (col f p = col f q ∧ p.2 < q.2)

def predecessors (V : Finset (ℤ × ℤ)) (f : ℤ → ℤ) (p : ℤ × ℤ) : Finset (ℤ × ℤ) := by
  classical
  exact V.filter (fun q => earlier f q p)

lemma mem_predecessors {V : Finset (ℤ × ℤ)} {f : ℤ → ℤ} {p q : ℤ × ℤ} :
    p ∈ predecessors V f q ↔ p ∈ V ∧ earlier f p q := by
  classical
  exact mem_filter

lemma rank_lt {V : Finset (ℤ × ℤ)} {f : ℤ → ℤ} {p q : ℤ × ℤ} (hp : p ∈ V)
    (hpq : earlier f p q) :
    (predecessors V f p).card < (predecessors V f q).card := by
  apply card_lt_card
  constructor
  · intro z hz
    simp only [mem_predecessors, earlier] at hz ⊢
    unfold earlier at hpq
    exact ⟨hz.1, by omega⟩
  · intro h
    have hm : p ∈ predecessors V f q := by simp [mem_predecessors, hp, hpq]
    have hn := h hm
    simp [mem_predecessors, earlier] at hn

def label (V : Finset (ℤ × ℤ)) (f : ℤ → ℤ) (p : V) : Fin V.card :=
  ⟨(predecessors V f p).card, by
    classical
    apply card_lt_card
    constructor
    · exact filter_subset _ _
    · intro h
      have hm := h p.property
      simp [mem_predecessors, earlier] at hm⟩

lemma label_injective (V : Finset (ℤ × ℤ)) (f : ℤ → ℤ) :
    Function.Injective (label V f) := by
  intro p q he
  have hev : (predecessors V f p).card = (predecessors V f q).card := congrArg Fin.val he
  have hp : ¬earlier f p q := fun h => (rank_lt p.property h).ne hev
  have hq : ¬earlier f q p := fun h => (rank_lt q.property h).ne hev.symm
  unfold earlier at hp hq
  have hy : p.val.2 = q.val.2 := by omega
  unfold col at hp hq
  rw [hy] at hp hq
  exact Subtype.ext (Prod.ext (by omega) hy)

def layout (V : Finset (ℤ × ℤ)) (f : ℤ → ℤ) : V ≃ Fin V.card :=
  Equiv.ofBijective (label V f)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨label_injective V f, by simp⟩)

lemma adj_columns {e : ℕ} {f : ℤ → ℤ} (he : 0 < e) (hf : Slopes e f)
    {p q : ℤ × ℤ} (hpq : GridAdj p q) : |col f p - col f q| ≤ 1 := by
  unfold GridAdj at hpq
  unfold col
  simp only [abs_eq_max_neg] at hpq ⊢
  rcases show p.2 = q.2 ∨ p.2 = q.2 + 1 ∨ q.2 = p.2 + 1 by omega with h | h | h
  · rw [h]
    omega
  · have hs := slopes_bound he hf q.2
    rw [h]
    rw [abs_eq_max_neg] at hs
    omega
  · have hs := slopes_bound he hf p.2
    rw [h]
    rw [abs_eq_max_neg] at hs
    omega

def column (V : Finset (ℤ × ℤ)) (f : ℤ → ℤ) (t : ℤ) : Finset (ℤ × ℤ) :=
  V.filter fun p => col f p = t

lemma column_size {V : Finset (ℤ × ℤ)} {f : ℤ → ℤ} {L d : ℕ}
    (hdens : Density V f 1 (rate L d)) (t : ℤ) :
    ((column V f t).card : ℝ) ≤ 2 * A * L := by
  have hit_eq (x : ℤ) : hit 1 t x = if x = t then (1 : ℝ) else 0 := by
    unfold hit
    simp only [Nat.cast_one]
    split_ifs <;> first | rfl | omega
  calc
    _ = ∑ _ ∈ column V f t, (1 : ℝ) := by simp
    _ = count V f 1 t := by
      unfold count column
      rw [sum_filter]
      exact sum_congr rfl fun p _ => (hit_eq _).symm
    _ ≤ rate L d := by simpa using hdens t
    _ ≤ _ := by
      unfold rate
      have hn : 0 ≤ A * (1 / (d : ℝ)) * (L : ℝ) := by unfold A; positivity
      linarith

/-- Every rank between two neighboring columns is paid for by one of those columns. -/
lemma rank_le (V : Finset (ℤ × ℤ)) (f : ℤ → ℤ) (p q : ℤ × ℤ)
    (hpq : |col f p - col f q| ≤ 1) :
    (predecessors V f p).card ≤ (predecessors V f q).card +
      ((column V f (col f p)).card + (column V f (col f q)).card) := by
  have hsub : predecessors V f p ⊆ predecessors V f q ∪
      (column V f (col f p) ∪ column V f (col f q)) := by
    intro z hz
    simp only [mem_predecessors, earlier, mem_union, column, mem_filter] at hz ⊢
    have hc := abs_le.mp hpq
    rcases show (col f z < col f q) ∨ col f z = col f p ∨ col f z = col f q by omega
        with h | h | h
    · exact Or.inl ⟨hz.1, Or.inl h⟩
    · exact Or.inr (Or.inl ⟨hz.1, h⟩)
    · exact Or.inr (Or.inr ⟨hz.1, h⟩)
  exact (card_le_card hsub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))

lemma layout_le {V : Finset (ℤ × ℤ)} {f : ℤ → ℤ} {L d : ℕ}
    (hdens : Density V f 1 (rate L d)) (u v : V)
    (huv : |col f u - col f v| ≤ 1) :
    ((layout V f u).val : ℝ) - ((layout V f v).val : ℝ) ≤ 4 * A * L := by
  change ((predecessors V f u).card : ℝ) - ((predecessors V f v).card : ℝ) ≤ _
  have h := Nat.cast_le (α := ℝ) |>.mpr (rank_le V f u v huv)
  push_cast at h
  linarith only [h, column_size hdens (col f u), column_size hdens (col f v)]

end GridBW.Finishing
end

open GridBW GridBW.Finishing in
theorem GridBW.finish (h : GridBW.Improves) : type_of% @OMA.S_mo_361613.main := by
  refine ⟨1024 * A, ?_⟩
  intro V
  by_cases hv : V.card = 0
  · refine ⟨layout V (fun _ => 0), ?_⟩
    intro u
    exact ((Finset.card_pos.mpr ⟨u.val, u.property⟩).ne' hv).elim
  obtain ⟨k, hsize, hupper⟩ := choose_scale V.card (Nat.pos_of_ne_zero hv)
  have h₀ : Slopes 1 (fun _ => 0) := by
    intro y
    simp
  obtain ⟨d, f, hd, hf, hdens⟩ :=
    descend h V (256 ^ k) k hsize 1 (fun _ => 0) (by decide) (by simp) h₀ (initial V _ hsize)
  refine ⟨layout V f, ?_⟩
  intro u v huv
  have hcol := adj_columns hd hf huv
  have hu := layout_le hdens u v hcol
  have hw := layout_le hdens v u (by rwa [abs_sub_comm])
  have hfinal : 4 * A * ((256 ^ k : ℕ) : ℝ) ≤ 1024 * A * Real.sqrt V.card := by
    have hmul := mul_le_mul_of_nonneg_left hupper (show 0 ≤ 4 * A by unfold A; norm_num)
    linarith only [hmul]
  push_cast
  exact (abs_le.mpr ⟨by linarith only [hw], hu⟩).trans hfinal

theorem OMA.solution : type_of% @OMA.S_mo_361613.main := GridBW.finish GridBW.improve
