import OMAStatements.S_oeis_a354408
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.CastCard
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Logic.Equiv.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Polynomial.Coeff

/-!
GCD ordering for the generalized ménage triangle OEIS A354408.
Sources: https://oeis.org/A354408 and https://math.stackexchange.com/q/4458625.
The question is due to Peter Kagey and the strict gcd-order conjecture to
Pontus von Brömssen. Related lower bounds and extremal cases were studied by
J. R. Henderson (1975), and B. D. McKay and I. M. Wanless (1998).

We adapt the Ryser inclusion-exclusion and cycle transfer matrix from our
A354152 formalization (lefttosolve2/open-math-agents, PR 47211), extending the
two-cycle argument to an arbitrary number of cycles. The diagonal sum of the
trace expansion expresses the count in ordinary ménage numbers. A permutation
insertion and a termwise comparison then give the order and its exception.
-/

namespace OMA.Rook
open Finset

/-- Number of permutations supported on a Boolean board. -/
def q52 (n : ℕ) (r : Fin n → Fin n → Bool) : ℕ :=
  ((univ : Finset (Equiv.Perm (Fin n))).filter fun p => ∀ i, r i (p i) = true).card

open Polynomial

/-- The board obtained by forbidding the diagonal and the cells `(i,d i)`. -/
def q44 {n : ℕ} (d : Fin n → Fin n) : ℕ :=
  ((univ : Finset (Equiv.Perm (Fin n))).filter fun p => ∀ i, p i ≠ i ∧ p i ≠ d i).card

noncomputable def q53 {n : ℕ} (q : ℤ) (d : Fin n → Fin n) (b : Fin n → Fin 2)
    (i : Fin n) : Polynomial ℤ :=
  C (q - ((b i).val : ℤ) - ((b (d i)).val : ℤ)) * X ^ (b i).val

noncomputable def q85 {n : ℕ} (q : ℤ) (d : Fin n → Fin n) : Polynomial ℤ :=
  ∑ b : Fin n → Fin 2, ∏ i, q53 q d b i

private def bit {n : ℕ} (S : Finset (Fin n)) (i : Fin n) : Fin 2 :=
  if i ∈ S then 0 else 1

private def q78 (n : ℕ) : Finset (Fin n) ≃ (Fin n → Fin 2) where
  toFun := bit
  invFun b := univ.filter fun i => b i = 0
  left_inv S := by ext i; by_cases h : i ∈ S <;> simp [bit, h]
  right_inv b := by
    funext i
    by_cases h : b i = 0
    · simp [bit, h]
    · have h1 : b i = 1 := by omega
      simp [bit, h1]

private theorem q45 {n : ℕ} (S : Finset (Fin n)) :
    ∑ i, (bit S i).val = Sᶜ.card := by
  calc
    _ = ∑ i : Fin n, if i ∈ Sᶜ then 1 else 0 := by
      apply sum_congr rfl; intro i _; by_cases h : i ∈ S <;> simp [bit, h]
    _ = _ := by
      rw [← Finset.card_filter]
      congr 1
      ext i
      simp

private def q67 {n : ℕ} (q : ℤ) (d : Fin n → Fin n) (S : Finset (Fin n)) :=
  ∏ i, (q - ((bit S i).val : ℤ) - ((bit S (d i)).val : ℤ))

private theorem q19 {n : ℕ} (q : ℤ) (t : ℕ) (d : Fin n → Fin n) :
    (q85 q d).coeff t =
      ∑ S : Finset (Fin n), if t = Sᶜ.card then q67 q d S else 0 := by
  classical
  unfold q85
  rw [← (q78 n).sum_comp (fun b => ∏ i, q53 (q : ℤ) d b i)]
  rw [finsetSum_coeff]
  apply sum_congr rfl
  intro S _
  change (∏ i, q53 (q : ℤ) d (bit S) i).coeff t = _
  simp only [q53, prod_mul_distrib, ← map_prod, prod_pow_eq_pow_sum, q45,
    coeff_C_mul_X_pow, q67]

private theorem q46 {n : ℕ} (S : Finset (Fin n)) (i j : Fin n) (hij : j ≠ i) :
    ((univ.filter fun x : Fin n => x ∉ S ∧ (x ≠ i ∧ x ≠ j)).card : ℤ) =
      (Sᶜ.card : ℤ) - (bit S i).val - (bit S j).val := by
  classical
  have heq : (univ.filter fun x : Fin n => x ∉ S ∧ (x ≠ i ∧ x ≠ j)) =
      (Sᶜ.erase i).erase j := by ext x; simp [and_comm, and_left_comm, and_assoc]
  have erase (T : Finset (Fin n)) (x : Fin n) :
      ((T.erase x).card : ℤ) = (T.card : ℤ) - (if x ∈ T then 1 else 0) := by
    by_cases hx : x ∈ T
    · rw [if_pos hx, cast_card_erase_of_mem hx]
    · rw [if_neg hx, erase_eq_of_notMem hx, sub_zero]
  rw [heq, erase, erase]
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi,hj,hij,bit]

theorem q0 {m : ℕ} (q : ℤ) (d : Fin m → Fin m) {t : ℕ} (ht : m < t) :
    (q85 q d).coeff t = 0 := by
  rw [q19]
  apply Finset.sum_eq_zero
  intro S _
  have hc : Sᶜ.card ≤ m := by simpa using card_le_univ Sᶜ
  rw [if_neg (by omega)]

theorem q14 {n : ℕ} (d : Fin n → Fin n) (hd : ∀ i, d i ≠ i) (a : ℕ) :
    (∑ S : Finset (Fin n), (-1 : ℤ)^S.card *
      ∏ i, (((univ.filter fun x : Fin n => x ∉ S ∧ (x ≠ i ∧ x ≠ d i)).card : ℤ) + a)) =
    ∑ q ∈ range (n+1), (-1 : ℤ)^(n-q) * (q85 ((q:ℤ)+a) d).coeff q := by
  classical
  simp_rw [q19, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  have hc : Sᶜ.card ≤ n := by simpa using card_le_univ Sᶜ
  have hcard := card_add_card_compl S
  simp only [Fintype.card_fin] at hcard
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', mem_range, Nat.lt_succ_iff, if_pos hc,
    show n-Sᶜ.card = S.card by omega]
  congr 1
  unfold q67
  apply prod_congr rfl
  intro i _
  rw [q46 S i (d i) (hd i)]
  ring

end OMA.Rook

namespace OMA.Menage

open Finset Equiv

/-- Sum of edge weights over all colorings of a finite functional graph. -/
noncomputable def q68 {V B R : Type*} [Fintype V] [Fintype B] [CommSemiring R]
    (W : B → B → R) (d : V → V) : R := by
  classical
  exact ∑ c : V → B, ∏ i : V, W (c i) (c (d i))

end OMA.Menage

namespace OMA.Menage

open Polynomial

section Walks

variable {α R : Type*} [Fintype α] [DecidableEq α] [CommSemiring R]

omit [DecidableEq α] in
private theorem q24 {n : ℕ} (f : (Fin (n+1) → α) → R) :
    (∑ v, f v) = ∑ a : α, ∑ v : Fin n → α, f (Fin.cons a v) := by
  calc
    (∑ v, f v) = ∑ p : α × (Fin n → α), f (Fin.cons p.1 p.2) :=
      ((Fin.consEquiv (fun _ : Fin (n+1) => α)).sum_comp f).symm
    _ = _ := Fintype.sum_prod_type _

/-- The weight of a walk from a to b through its ordered interior vertices. -/
private def q54 (M : Matrix α α R) {n : ℕ} (a b : α) (v : Fin n → α) : R :=
  ∏ i : Fin (n+1), M (@Fin.cons n (fun _ => α) a v i) (@Fin.snoc n (fun _ => α) v b i)

omit [Fintype α] [DecidableEq α] in
private theorem q20 (M : Matrix α α R) {n : ℕ} (a b c : α) (v : Fin n → α) :
    q54 M a b (Fin.cons c v) = M a c * q54 M c b v := by
  unfold q54
  rw [← Fin.cons_snoc_eq_snoc_cons, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

private theorem q15 (M : Matrix α α R) (n : ℕ) (a b : α) :
    (M^(n+1)) a b = ∑ v : Fin n → α, q54 M a b v := by
  induction n generalizing a b with
  | zero =>
    simp [q54]
    rw [show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply, q24]
    apply Finset.sum_congr rfl
    intro c _
    rw [ih, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => (q20 M a b c v).symm

/-- Taking the trace identifies the endpoints and sums over all cyclic words. -/
theorem q21 {n : ℕ} (hn : 0 < n) (M : Matrix α α R) :
    (M^n).trace = ∑ v : Fin n → α, ∏ i, M (v i) (v (finRotate n i)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [q24]
  unfold Matrix.trace
  apply Finset.sum_congr rfl
  intro a _
  change (M^(n+1)) a a = _
  rw [q15]
  apply Finset.sum_congr rfl
  intro v _
  unfold q54
  rw [Fin.snoc_eq_cons_rotate]

end Walks

/-- Mark a selected vertex by X and weight an edge by q minus its endpoint bits. -/
noncomputable def q25 (q : ℤ) : Matrix (Fin 2) (Fin 2) (Polynomial ℤ) :=
  fun a b => C (q - (a.val : ℤ) - (b.val : ℤ)) * X ^ a.val

theorem q7 (q : ℤ) : (q25 q).det = -X := by
  simp [Matrix.det_fin_two, q25, map_sub]
  ring

end OMA.Menage

namespace OMA.Menage

open Finset

/-- The cyclic translation of a q71 by `k` places. -/
def q55 (n k : ℕ) (i : Fin n) : Fin n :=
  ⟨(i.val + k) % n, Nat.mod_lt _ i.pos⟩

private theorem q8 {V U B R : Type*}
    [Fintype V] [Fintype U] [Fintype B] [CommSemiring R]
    (W : B → B → R) (e : V ≃ U) (f : V → V) (g : U → U)
    (h : ∀ i, g (e i) = e (f i)) : q68 W g = q68 W f := by
  classical
  let q78 : (V → B) ≃ (U → B) := e.arrowCongr (Equiv.refl B)
  unfold q68
  rw [← q78.sum_comp]
  apply Finset.sum_congr rfl
  intro c _
  rw [← e.prod_comp]
  apply Finset.prod_congr rfl
  intro i _
  rw [h]
  simp [q78, Equiv.arrowCongr]

private theorem q22 {V B R : Type*} [Fintype V] [Fintype B] [CommSemiring R]
    (W : B → B → R) (d : ℕ) (f : V → V) :
    q68 W (fun p : Fin d × V => (p.1, f p.2)) = (q68 W f)^d := by
  classical
  let _ : DecidableEq (Fin d × V) := Classical.decEq _
  let q78 := (Equiv.curry (Fin d) V B).symm
  unfold q68
  rw [← q78.sum_comp]
  simp only [Fintype.prod_prod_type]
  change (∑ c : Fin d → V → B, ∏ r : Fin d, ∏ v : V, W (c r v) (c r (f v))) = _
  rw [← Fintype.prod_sum (fun (_ : Fin d) (g : V → B) => ∏ i : V, W (g i) (g (f i)))]
  simp

private def q33 (d l a : ℕ) (hd : 0 < d) (hl : 0 < l)
    (p : Fin d × Fin l) : Fin (d*l) :=
  ⟨(p.1.val + d*(a*p.2.val)) % (d*l), Nat.mod_lt _ (Nat.mul_pos hd hl)⟩

private theorem q47 (d l a : ℕ) (hd : 0 < d) (hl : 0 < l) (ha : l.Coprime a) :
    Function.Injective (q33 d l a hd hl) := by
  rintro ⟨r,t⟩ ⟨r',u⟩ e
  have h : r.val + d*(a*t.val) ≡ r'.val + d*(a*u.val) [MOD d*l] := congrArg Fin.val e
  have hres := h.of_dvd (dvd_mul_right d l)
  have hr : r = r' := by
    apply Fin.ext
    simpa only [Nat.ModEq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt,
      Nat.mod_eq_of_lt r'.isLt] using hres
  subst r'
  have hsmall := Nat.ModEq.mul_left_cancel' hd.ne' (Nat.ModEq.add_left_cancel' r.val h)
  have ht := Nat.ModEq.cancel_left_of_coprime ha hsmall
  congr 1
  apply Fin.ext
  simpa only [Nat.ModEq, Nat.mod_eq_of_lt t.isLt, Nat.mod_eq_of_lt u.isLt] using ht

private noncomputable def q34 (d l a : ℕ) (hd : 0 < d) (hl : 0 < l)
    (ha : l.Coprime a) : Fin d × Fin l ≃ Fin (d*l) :=
  Equiv.ofBijective (q33 d l a hd hl)
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨q47 d l a hd hl ha, by simp⟩)

private theorem q35 {n : ℕ} (i : Fin n) :
    (finRotate n i).val ≡ i.val+1 [MOD n] := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    rw [coe_finRotate]
    split
    · rename_i h
      subst i
      simp [Nat.ModEq]
    · exact Nat.ModEq.rfl

private theorem q36 (d l a : ℕ) (hd : 0 < d) (hl : 0 < l) (ha : l.Coprime a)
    (p : Fin d × Fin l) :
    q55 (d*l) (d*a) (q34 d l a hd hl ha p) =
      q34 d l a hd hl ha (p.1, finRotate l p.2) := by
  rcases p with ⟨r,t⟩
  apply Fin.ext
  change ((r.val + d*(a*t.val)) % (d*l) + d*a) % (d*l) =
    (r.val + d*(a*(finRotate l t).val)) % (d*l)
  rw [Nat.mod_add_mod]
  have h := ((((q35 t).mul_left a).mul_left' d).add_left r.val).symm
  simpa only [Nat.ModEq, Nat.mul_add, Nat.mul_one, Nat.add_assoc] using h

/-- A cyclic shift has one independent spin cycle for each residue modulo the gcd. -/
theorem q9 {B R : Type*} [Fintype B] [CommSemiring R]
    (W : B → B → R) (n k : ℕ) (hn : 0 < n) :
    q68 W (q55 n k) =
      (q68 W (finRotate (n / n.gcd k)))^(n.gcd k) := by
  let d := n.gcd k
  let l := n/d
  let a := k/d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left k hn
  have hdl : d*l = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n k)
  have hda : d*a = k := Nat.mul_div_cancel' (Nat.gcd_dvd_right n k)
  have hl : 0 < l := by
    by_contra! h
    have hz : l = 0 := Nat.eq_zero_of_le_zero h
    rw [hz, Nat.mul_zero] at hdl
    omega
  have ha : l.Coprime a := Nat.coprime_div_gcd_div_gcd hd
  change q68 W (q55 n k) = (q68 W (finRotate l))^d
  calc
    _ = q68 W (q55 (d*l) (d*a)) := by rw [hdl, hda]
    _ = q68 W (fun p : Fin d × Fin l => (p.1, finRotate l p.2)) :=
      q8 W (q34 d l a hd hl ha) _ _ (q36 d l a hd hl ha)
    _ = _ := q22 W d (finRotate l)

end OMA.Menage

namespace OMA.Menage

theorem q26 {n : ℕ} (q : ℤ) (d : Fin n → Fin n) :
    OMA.Rook.q85 q d = q68 (fun a b => q25 q a b) d := by
  unfold OMA.Rook.q85 q68
  apply Finset.sum_congr
  · ext; simp
  · intro b _; rfl

theorem q56 {n : ℕ} (hn : 0 < n) (q : ℤ) :
    OMA.Rook.q85 q (finRotate n) = ((q25 q)^n).trace := by
  rw [q26, q21 hn]
  unfold q68
  apply Finset.sum_congr
  · ext; simp
  · intro b _; rfl

theorem q70 {n : ℕ} (hn : 0 < n) (k : ℕ) (q : ℤ) :
    OMA.Rook.q85 q (q55 n k) = (((q25 q)^(n/n.gcd k)).trace)^(n.gcd k) := by
  have hL : 0 < n/n.gcd k := Nat.div_pos (Nat.gcd_le_left k hn) (Nat.gcd_pos_of_pos_left k hn)
  rw [q26, q9 (fun a b => q25 q a b) n k hn,
      ← q26 q (finRotate (n/n.gcd k)), q56 hL]

theorem q3 {n k : ℕ} (hk : 0 < k) (hkn : k < n) (i : Fin n) :
    q55 n k i ≠ i := by
  intro h
  have eq : i.val + k ≡ i.val + 0 [MOD n] := by
    simpa only [q55, Nat.ModEq, Nat.add_zero, Nat.mod_eq_of_lt i.isLt] using congrArg Fin.val h
  have zero := Nat.ModEq.add_left_cancel' i.val eq
  have : k = 0 := by simpa [Nat.ModEq, Nat.mod_eq_of_lt hkn] using zero
  omega

private theorem q10 {n : ℕ} (i : Fin n) :
    (finRotate n i).val = if i.val+1 < n then i.val+1 else 0 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    by_cases h : i.val < n
    · obtain ⟨j,hj⟩ := i
      change j < n at h
      rw [finRotate_of_lt h, if_pos (show j+1 < n+1 by omega)]
    · have hi : i = Fin.last n := Fin.ext (by simp; omega)
      subst i
      simp

theorem q27 {n : ℕ} (h : 2 ≤ n) (i : Fin n) : finRotate n i ≠ i := by
  intro he
  have v := congrArg Fin.val he
  rw [q10] at v
  split at v <;> omega

end OMA.Menage

namespace OMA.Rook
open Finset

private abbrev q79 {n : ℕ} (r : Fin n → Fin n → Bool) (a : ℕ) :=
  (i : Fin n) → ({j : Fin n // r i j = true} ⊕ Fin a)

private def q71 {n a : ℕ} {r : Fin n → Fin n → Bool} (f : q79 r a) (i : Fin n) :
    Fin n ⊕ Fin a := (f i).map Subtype.val id

private def q86 {n a : ℕ} (r : Fin n → Fin n → Bool) (j : Fin n) : Finset (q79 r a) :=
  univ.filter fun f => ∀ i, q71 f i ≠ Sum.inl j

private theorem q87 {n a : ℕ} {r : Fin n → Fin n → Bool} (f : q79 r a) :
    f ∈ (univ : Finset (Fin n)).inf (fun j => (q86 r j)ᶜ) ↔
        ∀ j, ∃ i, q71 f i = Sum.inl j := by
  classical
  simp [mem_inf, q86]

private noncomputable def q80 {n a : ℕ} {r : Fin n → Fin n → Bool} (f : q79 r a)
    (h : ∀ j, ∃ i, q71 f i = Sum.inl j) : Equiv.Perm (Fin n) := by
  classical
  let g := fun j => Classical.choose (h j)
  have hg (j) : q71 f (g j) = Sum.inl j := Classical.choose_spec (h j)
  have hi : Function.Injective g := by
    intro x y hxy
    apply Sum.inl.inj
    exact (hg x).symm.trans ((congrArg (q71 f) hxy).trans (hg y))
  exact (Equiv.ofBijective g hi.bijective_of_finite).symm

private theorem q48 {n a : ℕ} {r : Fin n → Fin n → Bool} (f : q79 r a)
    (h : ∀ j, ∃ i, q71 f i = Sum.inl j) (i : Fin n) :
    q71 f i = Sum.inl (q80 f h i) := by
  have h0 := Classical.choose_spec (h (q80 f h i))
  change q71 f ((q80 f h).symm (q80 f h i)) = _ at h0
  simpa only [Equiv.symm_apply_apply] using h0

private noncomputable def q49 {n a : ℕ} (r : Fin n → Fin n → Bool) :
    ↥((univ : Finset (Fin n)).inf fun j => (q86 (a:=a) r j)ᶜ) ≃
    ↥((univ : Finset (Equiv.Perm (Fin n))).filter fun p => ∀ i, r i (p i) = true) where
  toFun f := by
    let h := (q87 f.val).mp f.property
    refine ⟨q80 f.val h, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    intro i
    have hh := q48 f.val h i
    unfold q71 at hh
    cases hfi : f.val i with
    | inl p =>
      rw [hfi] at hh
      exact Sum.inl.inj hh ▸ p.property
    | inr v => simp [hfi] at hh
  invFun p := by
    refine ⟨fun i => Sum.inl ⟨p.val i, (mem_filter.mp p.property).2 i⟩, (q87 _).mpr ?_⟩
    intro j
    exact ⟨p.val.symm j, congrArg Sum.inl (p.val.apply_symm_apply j)⟩
  left_inv f := by
    apply Subtype.ext
    funext i
    let h := (q87 f.val).mp f.property
    have hh := q48 f.val h i
    unfold q71 at hh
    cases hfi : f.val i with
    | inl p =>
      rw [hfi] at hh
      apply congrArg Sum.inl
      exact Subtype.ext (Sum.inl.inj hh).symm
    | inr v => simp [hfi] at hh
  right_inv p := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    let f : q79 r a := fun j => Sum.inl ⟨p.val j, (mem_filter.mp p.property).2 j⟩
    have h (j) : ∃ t, q71 f t = Sum.inl j :=
      ⟨p.val.symm j, congrArg Sum.inl (p.val.apply_symm_apply j)⟩
    exact (Sum.inl.inj (show Sum.inl (p.val i) = Sum.inl (q80 f h i) from q48 f h i)).symm

private theorem q57 {n a : ℕ} {r : Fin n → Fin n → Bool} (S : Finset (Fin n))
    (f : q79 r a) :
    f ∈ S.inf (q86 r) ↔ ∀ i j, j ∈ S → q71 f i ≠ Sum.inl j := by
  classical
  simp only [mem_inf, q86, mem_filter, mem_univ, true_and]
  exact ⟨fun h i j hj => h j hj i, fun h j hj i => h i j hj⟩

private def q58 {n a : ℕ} (r : Fin n → Fin n → Bool) (S : Finset (Fin n)) :
    ↥(S.inf (q86 (a:=a) r)) ≃
      ((i : Fin n) → (↥(univ.filter fun j => j ∉ S ∧ r i j = true) ⊕ Fin a)) where
  toFun f i := match hfi : f.val i with
    | Sum.inr v => Sum.inr v
    | Sum.inl p => Sum.inl ⟨p.val, mem_filter.mpr ⟨mem_univ _, fun hp =>
        (q57 S f.val).mp f.property i p.val hp (by simp [q71, hfi]), p.property⟩⟩
  invFun g := by
    let f : q79 r a := fun i => match g i with
      | Sum.inr v => Sum.inr v
      | Sum.inl p => Sum.inl ⟨p.val, (mem_filter.mp p.property).2.2⟩
    refine ⟨f, (q57 S f).mpr ?_⟩
    intro i j hj eq
    cases hgi : g i with
    | inr v => simp [q71,f,hgi] at eq
    | inl p =>
      have h : p.val = j := by simpa [q71,f,hgi] using eq
      exact (mem_filter.mp p.property).2.1 (h ▸ hj)
  left_inv f := by
    apply Subtype.ext
    funext i
    dsimp only
    split <;> rename_i heq <;> split at heq <;> simp_all
    subst_vars
    rfl
  right_inv g := by
    funext i
    dsimp only
    split <;> rename_i heq
    all_goals
      apply (Subtype.val_injective.sumMap (Function.injective_id (α := Fin a)))
      simp only [Sum.map_inr, Sum.map_inl]
      cases hgi : g i <;> simp_all
    exact (congrArg Subtype.val heq).symm

/-- Inclusion–exclusion with extra available targets. Hitting every original column
uses every row, so none of the extra targets can occur in a surviving assignment. -/
theorem q37 (n a : ℕ) (r : Fin n → Fin n → Bool) :
    (q52 n r : ℤ) = ∑ S : Finset (Fin n), (-1:ℤ)^S.card *
      ∏ i, (((univ.filter fun j => j ∉ S ∧ r i j = true).card : ℤ) + a) := by
  classical
  have h : ((univ : Finset (Fin n)).inf fun j => (q86 (a:=a) r j)ᶜ).card = q52 n r := by
    simpa only [q52,Fintype.card_coe] using Fintype.card_congr (q49 (a:=a) r)
  rw [← h, inclusion_exclusion_card_inf_compl, powerset_univ]
  apply sum_congr rfl
  intro S _
  congr 1
  have h2 := Fintype.card_congr (q58 (a:=a) r S)
  simp only [Fintype.card_coe,Fintype.card_pi,Fintype.card_sum,Fintype.card_fin] at h2
  rw [h2, Nat.cast_prod]
  simp

theorem q1 {n : ℕ} (d : Fin n → Fin n) (hd : ∀ i, d i ≠ i) (a : ℕ) :
    (q44 d : ℤ) = ∑ t ∈ range (n+1), (-1:ℤ)^(n-t) * (q85 ((t:ℤ)+a) d).coeff t := by
  classical
  let r : Fin n → Fin n → Bool := fun i j => decide (j ≠ i ∧ j ≠ d i)
  have h : q44 d = q52 n r := by simp [q44,q52,r]
  rw [h, q37 n a r, ← q14 d hd a]
  simp [r]

end OMA.Rook

namespace OMA.Menage

open Finset

/-- Reduced ménage number, with every row avoiding its own and its next column. -/
def U (n : ℕ) : ℕ := OMA.Rook.q44 (finRotate n)

private def q81 {n : ℕ} (z : Fin n) (p : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n+1)) := Equiv.Perm.decomposeFin.symm ((p z).succ, p)

private theorem q38 {n : ℕ} (i : Fin n) : (finRotate n i).val =
    if i.val + 1 < n then i.val + 1 else 0 := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    rw [coe_finRotate]
    simp only [Fin.ext_iff, Fin.val_last]
    split_ifs <;> omega

private theorem q39 {n : ℕ} (hn : 2 ≤ n) (z : Fin n) (hz : z.val = 0)
    (p : Equiv.Perm (Fin n)) (hp : ∀ i, p i ≠ i ∧ p i ≠ finRotate n i) :
    ∀ j, q81 z p j ≠ j ∧ q81 z p j ≠ finRotate (n+1) j := by
  intro j
  induction j using Fin.cases with
  | zero =>
    rw [q81, Equiv.Perm.decomposeFin_symm_apply_zero]
    have h := (hp z).1
    simp only [ne_eq, Fin.ext_iff] at h ⊢
    have hrot : (finRotate (n+1) 0).val = 1 := by
      rw [q38, if_pos]
      · rfl
      · change 0 + 1 < n + 1
        omega
    rw [hrot, Fin.val_succ, Fin.val_zero]
    constructor <;> omega
  | succ i =>
    rw [q81, Equiv.Perm.decomposeFin_symm_apply_succ]
    by_cases e : i = z
    · subst i
      rw [Equiv.swap_apply_right]
      simp only [ne_eq, Fin.ext_iff, Fin.val_zero, Fin.val_succ, q38]
      rw [if_pos (by omega)]
      constructor <;> omega
    · have hdiff : (p i).succ ≠ (p z).succ := fun h => e (p.injective (Fin.succ_injective _ h))
      rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) hdiff]
      obtain ⟨h1,h2⟩ := hp i
      simp only [ne_eq, Fin.ext_iff, Fin.val_succ, q38] at h1 h2 ⊢
      by_cases h : i.val + 1 < n
      · rw [if_pos h] at h2
        rw [if_pos (by omega)]
        constructor <;> omega
      · rw [if_neg (by omega)]
        constructor <;> omega

/-- Splice a new q71 into the edge leaving the old first vertex. -/
theorem q82 (n : ℕ) (hn : 2 ≤ n) : U n ≤ U (n+1) := by
  let z : Fin n := ⟨0, by omega⟩
  unfold U OMA.Rook.q44
  apply Finset.card_le_card_of_injOn (q81 z)
  · intro p hp
    apply mem_filter.mpr
    exact ⟨mem_univ _, q39 hn z rfl p (mem_filter.mp hp).2⟩
  · intro p _ q _ h
    exact congrArg Prod.snd (Equiv.Perm.decomposeFin.symm.injective h)

theorem U_mono {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) : U m ≤ U n := by
  induction hmn with
  | refl => rfl
  | step h ih => exact ih.trans (q82 _ (hm.trans h))

/-- Permanent expansion along the first row. -/
private def q72 : (n : ℕ) → (Fin n → Fin n → Bool) → ℕ
  | 0, _ => 1
  | n+1, r => ∑ j : Fin (n+1), if r 0 j then
      q72 n (fun x y => r x.succ (Equiv.swap 0 j y.succ)) else 0

private theorem q59 (n : ℕ) (r : Fin n → Fin n → Bool) :
    OMA.Rook.q52 n r = q72 n r := by
  classical
  induction n with
  | zero => simp [OMA.Rook.q52, q72]
  | succ n ih =>
    rw [OMA.Rook.q52, Finset.card_filter, q72]
    let R := fun p : Equiv.Perm (Fin (n+1)) => if ∀ i, r i (p i) = true then (1 : ℕ) else 0
    change (∑ p, R p) = _
    rw [← Equiv.Perm.decomposeFin.symm.sum_comp R, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : r 0 j = true
    · rw [if_pos hj, ← ih, OMA.Rook.q52, Finset.card_filter]
      apply Finset.sum_congr rfl
      intro p _
      simp [R, Fin.forall_fin_succ, Equiv.Perm.decomposeFin_symm_apply_zero,
        Equiv.Perm.decomposeFin_symm_apply_succ, hj]
    · simp [R, Fin.forall_fin_succ, Equiv.Perm.decomposeFin_symm_apply_zero, hj]

private def q69 (n : ℕ) (i j : Fin n) : Bool :=
  decide (j ≠ i ∧ j.val ≠ (i.val+1) % n)

private theorem q60 (n : ℕ) : U n = q72 n (q69 n) := by
  rw [← q59, U, OMA.Rook.q44, OMA.Rook.q52]
  congr 1
  ext p
  simp only [mem_filter, mem_univ, true_and,q69, decide_eq_true_eq]
  apply forall_congr'
  intro i
  simp only [ne_eq, Fin.ext_iff, q38]
  by_cases h : i.val + 1 < n
  · simp [h, Nat.mod_eq_of_lt h]
  · have he : i.val+1 = n := by omega
    simp [he]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
theorem U_six : U 6 = 80 := by rw [q60]; decide +kernel

theorem U_two : U 2 = 0 := by rw [q60]; decide +kernel

theorem q74 : U 3 = 1 := by rw [q60]; decide +kernel

theorem U_pos (n : ℕ) (hn : 3 ≤ n) : 0 < U n := by
  have h := U_mono (m := 3) (by decide) hn
  rwa [q74] at h

end OMA.Menage

namespace OMA.Menage
open Finset

/-- Contribution from the index j in the paired binomial expansion of d equal cycles. -/
def q75 (U : ℕ → ℕ) (d L j : ℕ) : ℕ :=
  if 2*j < d then d.choose j * U ((d-2*j)*L)
  else if 2*j = d then d.choose j else 0

def q40 (U : ℕ → ℕ) (d L : ℕ) : ℕ :=
  ∑ j ∈ range (d+1), q75 U d L j

theorem q16 (U : ℕ → ℕ) (L : ℕ) : q40 U 1 L = U L := by
  simp [q40, q75]

theorem q17 (U : ℕ → ℕ) (L : ℕ) : q40 U 2 L = U (2*L) + 2 := by
  simp [q40, q75, sum_range_succ]

theorem q11 (U : ℕ → ℕ) (L : ℕ) :
    q40 U 3 L = U (3*L) + 3*U L := by
  simp [q40, q75, sum_range_succ]

private theorem q28 {d e L M : ℕ} (hde : d < e) (hM : 2 ≤ M)
    (hsize : d*L = e*M) : M < L := by
  by_contra! h
  have h' := (Nat.mul_le_mul_left d h).trans_lt (Nat.mul_lt_mul_of_pos_right hde (by omega))
  omega

private theorem q50 {d e L M j : ℕ} (hdj : 2*j ≤ d) (hde : d ≤ e)
    (hML : M ≤ L) (hsize : d*L = e*M) : (d-2*j)*L ≤ (e-2*j)*M := by
  have h : (d-2*j)*L + (2*j)*L = (e-2*j)*M + (2*j)*M := by
    rw [← Nat.add_mul, ← Nat.add_mul, Nat.sub_add_cancel hdj, Nat.sub_add_cancel (hdj.trans hde), hsize]
  have := Nat.mul_le_mul_left (2*j) hML
  omega

private theorem q31 {e M : ℕ} (he : 3 ≤ e) (hM : 2 ≤ M)
    (hx : ¬ (e=3 ∧ M=2)) : 3 ≤ (e-2)*M := by
  by_cases h : e = 3
  · subst e
    simpa using (show 3 ≤ M by omega)
  · exact le_trans (by decide : 3 ≤ 2*2) (Nat.mul_le_mul (by omega) hM)

private theorem q76 (U : ℕ → ℕ)
    (mono : ∀ a b, 2 ≤ a → a ≤ b → U a ≤ U b) (positive : ∀ a, 3 ≤ a → 0 < U a)
    {d e L M : ℕ} (hd : 0 < d) (hde : d < e) (hM : 2 ≤ M)
    (hsize : d*L = e*M) (hx : ¬ (e=3 ∧ M=2)) (j : ℕ) :
    q75 U d L j ≤ q75 U e M j := by
  have hML := q28 hde hM hsize
  by_cases h : 2*j < d
  · have hL : 2 ≤ (d-2*j)*L := by
      simpa using (Nat.mul_le_mul (by omega : 1 ≤ d-2*j) (by omega : 2 ≤ L))
    have hr := q50 (le_of_lt h) (le_of_lt hde) (le_of_lt hML) hsize
    simpa only [q75, if_pos h, if_pos (h.trans hde)] using
      Nat.mul_le_mul (Nat.choose_le_choose j (le_of_lt hde)) (mono _ _ hL hr)
  · by_cases mid : 2*j = d
    · have hr : 3 ≤ (e-d)*M := by
        by_cases hd' : 3 ≤ d
        · have hparts : (e-d)*M + d*M = e*M := by rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hde)]
          have hh := Nat.mul_le_mul_left d (show M+1 ≤ L by omega)
          rw [Nat.mul_succ] at hh
          omega
        · have htwo : d = 2 := by omega
          rw [htwo]
          exact q31 (by omega) hM hx
      have hpos := positive _ hr
      have hg := Nat.mul_le_mul (Nat.choose_le_choose j (le_of_lt hde)) (show 1 ≤ U ((e-d)*M) by omega)
      simpa [q75, mid, hde] using hg
    · simp [q75, h, mid]

private theorem q41 (U : ℕ → ℕ)
    (mono : ∀ a b, 2 ≤ a → a ≤ b → U a ≤ U b) (positive : ∀ a, 3 ≤ a → 0 < U a)
    {d e L M : ℕ} (hd : 0 < d) (hde : d < e) (hM : 2 ≤ M)
    (hsize : d*L = e*M) (hx : ¬ (e=3 ∧ M=2)) :
    q75 U d L 1 < q75 U e M 1 := by
  by_cases he : e = 2
  · have h1 : d = 1 := by omega
    subst d; subst e
    simp [q75]
  have he' : 2 < e := by omega
  have hup := positive _ (q31 he' hM hx)
  have hML := q28 hde hM hsize
  simp only [q75, Nat.mul_one, Nat.choose_one_right, if_pos he']
  by_cases h : 2 < d
  · rw [if_pos h]
    have hL : 2 ≤ (d-2)*L := by
      simpa using (Nat.mul_le_mul (by omega : 1 ≤ d-2) (by omega : 2 ≤ L))
    have hr := q50 (j := 1) (by omega : 2*1 ≤ d) (le_of_lt hde) (le_of_lt hML) hsize
    exact lt_of_le_of_lt (Nat.mul_le_mul_left d (mono _ _ hL (by simpa using hr)))
      (Nat.mul_lt_mul_of_pos_right hde hup)
  · rw [if_neg h]
    have heU : e ≤ e*U ((e-2)*M) := by
      simpa using (Nat.mul_le_mul_left e (show 1 ≤ U ((e-2)*M) by omega))
    split_ifs <;> omega

/-- At a fixed board size, increasing the number of cycles increases the count,
except when the larger cycle count and its cycle length are three and two. -/
theorem q4 (U : ℕ → ℕ)
    (mono : ∀ a b, 2 ≤ a → a ≤ b → U a ≤ U b) (positive : ∀ a, 3 ≤ a → 0 < U a)
    {d e L M : ℕ} (hd : 0 < d) (hde : d < e) (hM : 2 ≤ M)
    (hsize : d*L = e*M) (hx : ¬ (e=3 ∧ M=2)) :
    q40 U d L < q40 U e M := by
  calc
    q40 U d L < ∑ j ∈ range (d+1), q75 U e M j := by
      apply sum_lt_sum (fun j _ => q76 U mono positive hd hde hM hsize hx j)
      exact ⟨1, mem_range.mpr (by omega), q41 U mono positive hd hde hM hsize hx⟩
    _ ≤ q40 U e M := by
      unfold q40
      exact sum_le_sum_of_subset (range_mono (by omega))

theorem q18 (U : ℕ → ℕ) (h₂ : U 2 = 0) :
    q40 U 1 6 = U 6 ∧ q40 U 2 3 = U 6 + 2 ∧ q40 U 3 2 = U 6 := by
  simp [q16, q17, q11, h₂]

private theorem q29 {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    0 < n.gcd k ∧ 2 ≤ n/(n.gcd k) ∧ (n.gcd k) * (n/(n.gcd k)) = n := by
  have hd := Nat.gcd_pos_of_pos_right n hk
  have hf := Nat.mul_div_cancel' (Nat.gcd_dvd_left n k)
  have hdk := Nat.le_of_dvd hk (Nat.gcd_dvd_right n k)
  refine ⟨hd, ?_, hf⟩
  by_contra! h
  have hh := Nat.mul_le_mul_left (n.gcd k) (show n/(n.gcd k) ≤ 1 by omega)
  rw [hf, Nat.mul_one] at hh
  omega

private theorem q32 {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (hx : (n,k) ≠ (6,3)) : ¬(n.gcd k = 3 ∧ n/(n.gcd k) = 2) := by
  rintro ⟨hd, hL⟩
  have hs := (q29 hk hkn).2.2
  rw [hL,hd] at hs
  have hdiv := Nat.gcd_dvd_right n k
  rw [hd] at hdiv
  obtain ⟨c,hc⟩ := hdiv
  exact hx (Prod.ext (by omega) (by omega))

/-- The numerical ordering and exceptional value, given the common expansion for all shifts. -/
theorem gcdExpansion_consequences (T : ℕ → ℕ → ℕ) (U : ℕ → ℕ)
    (expand : ∀ n k, 1 ≤ k → k < n → T n k = q40 U (n.gcd k) (n/(n.gcd k)))
    (mono : ∀ a b, 2 ≤ a → a ≤ b → U a ≤ U b) (positive : ∀ a, 3 ≤ a → 0 < U a)
    (h₂ : U 2 = 0) (h₆ : U 6 = 80) :
    (∀ n k : ℕ, 1 < k → k < n → T n 1 ≤ T n k) ∧
    (∀ n k : ℕ, 1 ≤ k → k < n → 1 < Nat.gcd n k →
      (n, k) ≠ (6, 3) → T n 1 < T n k) ∧
    T 6 3 = 80 ∧
    (∀ n j k : ℕ, 1 ≤ j → j < n → 1 ≤ k → k < n →
      Nat.gcd n j < Nat.gcd n k → (n, k) ≠ (6, 3) → T n j < T n k) := by
  have strict (n j k : ℕ) (hj : 1 ≤ j) (hjn : j < n) (hk : 1 ≤ k) (hkn : k < n)
      (hd : n.gcd j < n.gcd k) (hx : (n,k) ≠ (6,3)) : T n j < T n k := by
    rw [expand n j hj hjn, expand n k hk hkn]
    obtain ⟨h₁,_,hp⟩ := q29 hj hjn
    obtain ⟨_,h₂',hq⟩ := q29 hk hkn
    exact q4 U mono positive h₁ hd h₂' (hp.trans hq.symm) (q32 hk hkn hx)
  have unit (n : ℕ) (hn : 1 < n) : T n 1 = U n := by
    simpa [q16] using expand n 1 (by decide) hn
  have six : T 6 3 = U 6 := by
    rw [expand 6 3 (by decide) (by decide), show Nat.gcd 6 3 = 3 by decide]
    exact (q18 U h₂).2.2
  refine ⟨?_,?_,six.trans h₆,strict⟩
  · intro n k hk hkn
    by_cases h : (n,k) = (6,3)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      rw [unit 6 (by decide),six]
    · by_cases hd : n.gcd k = 1
      · rw [unit n (by omega),expand n k (by omega) hkn, hd, Nat.div_one, q16]
      · have hg := (q29 (by omega : 1 ≤ k) hkn).1
        exact (strict n 1 k (by decide) (by omega) (by omega) hkn
          (by simpa only [Nat.gcd_one_right] using (show 1 < n.gcd k by omega)) h).le
  · intro n k hk hkn hd hx
    exact strict n 1 k (by decide) (by omega) hk hkn (by simpa only [Nat.gcd_one_right] using hd) hx

end OMA.Menage

namespace OMA.Menage
open Finset Matrix

private theorem q5 {T : Type*} [AddCommMonoid T] (f : ℕ → T) (d : ℕ) :
    (∑ j ∈ range (d+1), f j) = ∑ j ∈ range (d+1),
      if 2*j < d then f j + f (d-j) else if 2*j = d then f j else 0 := by
  let lo := fun j => if 2*j ≤ d then f j else 0
  let hi := fun j => if d < 2*j then f j else 0
  have h1 : (∑ j ∈ range (d+1), f j) =
      (∑ j ∈ range (d+1), lo j) + ∑ j ∈ range (d+1), hi j := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    by_cases h : 2*j ≤ d <;> simp [lo, hi, Nat.not_lt.mpr, Nat.lt_of_not_ge, *]
  rw [h1, ← sum_range_reflect hi (d+1), ← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  have hjd : j ≤ d := by simpa using hj
  simp only [lo, hi, Nat.add_sub_cancel]
  split_ifs <;> simp_all <;> omega

section Trace

variable {R : Type*} [CommRing R]
private abbrev q83 (R : Type*) := Matrix (Fin 2) (Fin 2) R
private abbrev q84 (r : R) : q83 R := algebraMap R _ r

private theorem q42 (A : q83 R) : A + A.adjugate = q84 A.trace := by
  ext i j
  rw [Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j <;> simp [q84, Algebra.algebraMap_eq_smul_one, Matrix.trace_fin_two]
  ring

private theorem q77 (A : q83 R) : Commute A A.adjugate := by
  change A * A.adjugate = A.adjugate * A
  rw [Matrix.mul_adjugate, Matrix.adjugate_mul]

private theorem q61 (A : q83 R) (j : ℕ) :
    A ^ j * A.adjugate ^ j = q84 (A.det ^ j) := by
  rw [← (q77 A).mul_pow, Matrix.mul_adjugate]
  simp only [q84, map_pow, Algebra.algebraMap_eq_smul_one]

private def q62 (A : q83 R) (d j : ℕ) : q83 R :=
  (A ^ j * A.adjugate ^ (d-j)) * d.choose j

private theorem q63 (A : q83 R) (d j : ℕ) (hj : 2*j ≤ d) :
    q62 A d j + q62 A d (d-j) =
      q84 ((d.choose j : R) * A.det ^ j * (A^(d-2*j)).trace) := by
  have h : j ≤ d := by omega
  have hsplit : d-j = j+(d-2*j) := by omega
  have left : A ^ j * A.adjugate ^ (d-j) = q84 (A.det ^ j) * A.adjugate ^ (d-2*j) := by
    rw [hsplit, pow_add, ← mul_assoc, q61]
  have right : A ^ (d-j) * A.adjugate ^ j = q84 (A.det ^ j) * A ^ (d-2*j) := by
    rw [hsplit, pow_add, mul_assoc, ((q77 A).pow_pow _ _).eq, ← mul_assoc, q61]
  simp only [q62, Nat.choose_symm h, Nat.sub_sub_self h]
  rw [← add_mul, left, right, ← mul_add, ← Matrix.adjugate_pow, add_comm, q42]
  calc
    _ = q84 (A.det^j * (A^(d-2*j)).trace * d.choose j) := by simp [q84]
    _ = _ := by congr 1; ring

private theorem q64 (A : q83 R) (d j : ℕ) (hj : 2*j = d) :
    q62 A d j = q84 ((d.choose j : R) * A.det ^ j) := by
  have h : d-j=j := by omega
  simp only [q62, h, q61, q84, map_mul, map_natCast]
  exact (Nat.cast_commute _ _).eq.symm

/-- Pairing the two symmetric binomial terms gives a trace of a smaller power.
The middle term for an even exponent has just one copy. -/
theorem q30 {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) (d : ℕ) :
    A.trace ^ d = ∑ j ∈ range (d+1),
      if 2*j < d then (d.choose j : R) * A.det ^ j * (A^(d-2*j)).trace
      else if 2*j=d then (d.choose j : R) * A.det ^ j else 0 := by
  have hue := (q77 A).add_pow d
  change (A + A.adjugate)^d = ∑ j ∈ range (d+1), q62 A d j at hue
  rw [q42, ← map_pow, q5] at hue
  have he := congrArg (fun M : q83 R => M 0 0) hue
  simp only [Matrix.sum_apply] at he
  convert he using 1
  · simp [Algebra.algebraMap_eq_smul_one]
  · apply sum_congr rfl
    intro j _
    split_ifs with hl heq
    · rw [q63 A d j hl.le]
      simp [q84, Algebra.algebraMap_eq_smul_one]
    · rw [q64 A d j heq]
      simp [q84, Algebra.algebraMap_eq_smul_one]
    · rfl

end Trace
end OMA.Menage

namespace OMA.Menage
open Polynomial Finset

/-- Alternating diagonal coefficient functional in Ryser's formula. -/
def q51 (n : ℕ) (P : ℕ → Polynomial ℤ) : ℤ :=
  ∑ q ∈ range (n+1), (-1 : ℤ)^(n-q) * (P q).coeff q

theorem q23 (n : ℕ) (s : Finset ℕ) (P : ℕ → ℕ → Polynomial ℤ) :
    q51 n (fun q => ∑ j ∈ s, P j q) = ∑ j ∈ s, q51 n (P j) := by
  unfold q51
  simp_rw [finsetSum_coeff, mul_sum]
  rw [sum_comm]

theorem q6 (n c : ℕ) (P : ℕ → Polynomial ℤ) :
    q51 n (fun q => c * P q) = c * q51 n P := by
  unfold q51
  rw [mul_sum]
  apply sum_congr rfl
  intro q _
  simp only [coeff_natCast_mul]
  ring

private theorem q12 (P : Polynomial ℤ) (a q : ℕ) :
    ((-X)^a * P).coeff q = (-1 : ℤ)^a * (if a ≤ q then P.coeff (q-a) else 0) := by
  have h : (-X : Polynomial ℤ)^a = C ((-1:ℤ)^a) * X^a := by
    rw [map_pow, map_neg, map_one, ← mul_pow]
    simp
  rw [h, mul_assoc, coeff_C_mul, coeff_X_pow_mul']

/-- A factor (-X)^a shortens Ryser's alternating sum by 2a: its coefficient
shift and its sign cancel the translation to the row count m. -/
theorem q13 (m a : ℕ) (P : ℕ → Polynomial ℤ)
    (hs : ∀ q t, m<t → (P q).coeff t=0) :
    q51 (m+2*a) (fun q => (-X)^a * P q) =
      q51 m (fun t => P (t+a)) := by
  let f := fun q => (-1:ℤ)^(m+2*a-q) * (((-X)^a) * P q).coeff q
  change (∑ q ∈ range (m+2*a+1), f q) = _
  have lo : ∑ q ∈ range a, f q = 0 := by
    apply sum_eq_zero
    intro q hq
    have h : q < a := mem_range.mp hq
    simp [f, q12, Nat.not_le_of_lt h]
  have hi : ∑ q ∈ range a, f (a+(m+1+q)) = 0 := by
    apply sum_eq_zero
    intro q _
    have he : a + (m+1+q) - a = m+1+q := by omega
    simp [f, q12, he, hs _ (m+1+q) (by omega)]
  rw [show m+2*a+1 = a + ((m+1)+a) by omega, sum_range_add, lo, zero_add,
    sum_range_add, hi, add_zero]
  apply sum_congr rfl
  intro t ht
  have ht' : t ≤ m := by simpa using ht
  have he : m+2*a-(a+t) = m-t+a := by omega
  dsimp only [f]
  rw [q12, if_pos (by omega), show a+t-a=t by omega, he, pow_add]
  rw [show a+t=t+a by omega]
  have hh : (-1:ℤ)^a * (-1:ℤ)^a = 1 := by rw [← mul_pow]; simp
  calc
    _ = (-1:ℤ)^(m-t) * ((-1:ℤ)^a * (-1:ℤ)^a) * (P (t+a)).coeff t := by ring
    _ = _ := by rw [hh, mul_one]

end OMA.Menage

namespace OMA.Menage
open Polynomial Finset OMA.Rook

private noncomputable def q73 (m q : ℕ) : Polynomial ℤ :=
  ((q25 (q : ℤ))^m).trace

private theorem q65 (m : ℕ) (hm : 0 < m) (q t : ℕ) (ht : m < t) :
    (q73 m q).coeff t = 0 := by
  unfold q73
  rw [← q56 hm]
  exact q0 _ _ ht

private theorem q43 (m a c : ℕ) (hm : 2 ≤ m) :
    q51 (m+2*a) (fun q => (c : Polynomial ℤ) * (-X)^a * q73 m q) =
      ((c * q44 (finRotate m) : ℕ) : ℤ) := by
  have hp : 0 < m := by omega
  have h := q1 (finRotate m) (q27 hm) a
  rw [Nat.cast_mul]
  simp_rw [mul_assoc]
  rw [q6, q13 m a (q73 m) (q65 m hp)]
  congr 1
  unfold q51 q73
  simp only [Nat.cast_add, ← q56 hp]
  exact h.symm

private theorem q66 (a c : ℕ) :
    q51 (2*a) (fun _ => (c : Polynomial ℤ) * (-X)^a) = c := by
  have h := q13 0 a (fun _ => (1 : Polynomial ℤ))
    (by intro q t ht; simp [coeff_one, Nat.ne_of_gt ht])
  simp only [zero_add, mul_one] at h
  rw [q6, h]
  simp [q51]

/-- The alternating diagonal sum for d cycles of length L gives the
gcd-binomial expression in ordinary ménage permutation counts. -/
theorem q2 (d L : ℕ) (hL : 2 ≤ L) :
    q51 (d*L) (fun q => (((q25 (q : ℤ))^L).trace)^d) =
      (q40 (fun m => q44 (finRotate m)) d L : ℤ) := by
  let term := fun j q : ℕ =>
    if 2*j < d then (d.choose j : Polynomial ℤ) * (-X)^(j*L) * q73 ((d-2*j)*L) q
    else if 2*j=d then (d.choose j : Polynomial ℤ) * (-X)^(j*L) else 0
  have expand (q : ℕ) : (((q25 (q : ℤ))^L).trace)^d =
      ∑ j ∈ range (d+1), term j q := by
    rw [q30]
    simp only [term, q73, Matrix.det_pow, q7, ← pow_mul, Nat.mul_comm L]
  rw [show (fun q : ℕ => (((q25 (q : ℤ))^L).trace)^d) =
    (fun q => ∑ j ∈ range (d+1), term j q) from funext expand]
  rw [q23, q40, Nat.cast_sum]
  apply sum_congr rfl
  intro j _
  by_cases h : 2*j < d
  · have hm : 2 ≤ (d-2*j)*L :=
      le_trans hL (Nat.le_mul_of_pos_left L (by omega))
    have he : d*L = (d-2*j)*L + 2*(j*L) := by
      calc d*L = ((d-2*j)+(2*j))*L := by rw [Nat.sub_add_cancel h.le]
           _ = _ := by ring
    simp only [term, q75, if_pos h]
    rw [he]
    exact q43 _ _ _ hm
  · by_cases he : 2*j=d
    · simp only [term, q75, if_neg h, if_pos he]
      rw [show d*L = 2*(j*L) by rw [← he, Nat.mul_assoc]]
      exact q66 _ _
    · simp [term, q75, h, he, q51]

end OMA.Menage

namespace OMA.Menage

/-- The number of allowed permutations depends on the step through its gcd with the board size. -/
theorem shiftedBoardExpansion (n k : ℕ) (hk : 1 ≤ k) (hkn : k < n) :
    OMA.S_oeis_a354408.T n k = q40 U (n.gcd k) (n/(n.gcd k)) := by
  let d := n.gcd k
  let L := n/d
  have hn : 0 < n := by omega
  have hd : 0 < d := Nat.gcd_pos_of_pos_left k hn
  have hsize : d * L = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n k)
  have hdk : d ≤ k := Nat.le_of_dvd hk (Nat.gcd_dvd_right n k)
  have hL : 2 ≤ L := by
    by_contra! h
    have hle := Nat.mul_le_mul_left d (show L ≤ 1 by omega)
    rw [hsize, Nat.mul_one] at hle
    omega
  change OMA.Rook.q44 (q55 n k) = q40 U d L
  have h0 := OMA.Rook.q1 (q55 n k) (q3 hk hkn) 0
  have hr : (OMA.Rook.q44 (q55 n k) : ℤ) =
      q51 n (fun q => (((q25 (q:ℤ))^L).trace)^d) := by
    simpa only [Nat.cast_zero, add_zero, q70 hn k, q51, d, L] using h0
  have he := q2 d L hL
  rw [hsize] at he
  exact_mod_cast hr.trans he

end OMA.Menage

theorem OMA.solution : type_of% @OMA.S_oeis_a354408.main := by
  exact OMA.Menage.gcdExpansion_consequences _ _ OMA.Menage.shiftedBoardExpansion
    (fun _ _ hm hmn => OMA.Menage.U_mono hm hmn)
    OMA.Menage.U_pos OMA.Menage.U_two OMA.Menage.U_six
