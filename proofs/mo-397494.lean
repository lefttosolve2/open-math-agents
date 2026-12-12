import OMAStatements.S_mo_397494
import Mathlib

-- Problem: mo-397494
-- Upstream: https://mathoverflow.net/questions/397494
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_397494
open OMA.S_mo_397494
variable {n : ℕ}
abbrev P (n : ℕ) := Equiv.Perm (Fin n)

def val (p : P n) (i : ℕ) := if h : i < n then (p ⟨i,h⟩).val else n

def bit (p : P n) (k i : ℕ) : ℕ := if val p i < k then 1 else 0
def c (p : P n) (k i : ℕ) := ∑ j ∈ Finset.range i, bit p k j

lemma succ (p : P n) (k i : ℕ) : c p k (i+1) = c p k i + bit p k i :=
  Finset.sum_range_succ _ _

lemma total (p : P n) (k : ℕ) (hk : k ≤ n) : c p k n = k := by
  unfold c
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [bit, val, dif_pos (Fin.isLt _), Fin.eta]
  rw [Equiv.sum_comp p (fun x : Fin n => if x.val < k then (1 : ℕ) else 0)]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < k then (1 : ℕ) else 0)]
  rw [Finset.sum_boole, Nat.cast_id, show (Finset.range n).filter (· < k) = Finset.range k by
    ext x
    simp
    omega, Finset.card_range]

lemma bounds (p : P n) (k i : ℕ) (hi : i ≤ n) (hk : k ≤ n) :
    c p k i ≤ i ∧ c p k i ≤ k ∧ i+k ≤ c p k i+n := by
  have step (j : ℕ) : c p k j ≤ c p k (j+1) ∧ c p k (j+1) ≤ c p k j + 1 := by
    rw [succ]
    unfold bit
    split <;> omega
  have a : c p k i ≤ i := by
    clear hi
    induction i with
    | zero => simp [c]
    | succ i ih => have := step i; omega
  have b : c p k i ≤ c p k n ∧ i+c p k n ≤ c p k i+n := by
    suffices ∀ j, i ≤ j → c p k i ≤ c p k j ∧ i+c p k j ≤ c p k i+j from this n hi
    intro j h
    induction j, h using Nat.le_induction with
    | base => omega
    | succ j _ ih => have := step j; omega
  rw [total p k hk] at b
  omega

def edge (p : P n) (t i : ℕ) : Prop :=
  0 < i ∧ i < n ∧ i%2 = t%2 ∧ val p i < val p (i-1)

lemma apart (p : P n) (t i : ℕ) : edge p t i → ¬ edge p t (i+1) := by
  unfold edge
  omega

open Classical in
noncomputable def move (p : P n) (t : ℕ) (x : Fin n) : Fin n :=
  if h : edge p t x.val then ⟨x.val-1, by omega⟩
  else if h : edge p t (x.val+1) then ⟨x.val+1,h.2.1⟩ else x

lemma invol (p : P n) (t : ℕ) (x : Fin n) : move p t (move p t x) = x := by
  by_cases h : edge p t x.val
  · have hx := h.1
    have e : x.val-1+1 = x.val := by omega
    have a := apart p t (x.val-1)
    rw [e] at a
    apply Fin.ext
    simp [move, h, e, mt a (not_not.mpr h)]
  by_cases g : edge p t (x.val+1)
  · simp [move,h,g]
  simp [move,h,g]

noncomputable def rot (p : P n) (t : ℕ) : P n :=
  ⟨move p t, move p t, invol p t, invol p t⟩

lemma good (p : P n) (t : ℕ) : IsAdjSwapProd (rot p t) := by
  refine ⟨invol p t, fun x => ?_⟩
  change x.val ≤ (move p t x).val + 1 ∧ (move p t x).val ≤ x.val + 1
  unfold move
  split_ifs <;> simp <;> omega

lemma changeC (p : P n) (t k i : ℕ) (hi : i ≤ n) :
    (¬ edge p t i → c (p * rot p t) k i = c p k i) ∧
    (edge p t i → c (p * rot p t) k i + bit p k (i-1) = c p k i + bit p k i) := by
  induction i with
  | zero => simp [c, edge]
  | succ i ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    rw [succ, succ p, Nat.add_sub_cancel]
    have l : i < n := by omega
    have u : bit (p * rot p t) k i = bit p k (move p t ⟨i,l⟩).val := by
      simp [bit,val,l,rot]
    rw [u]
    by_cases h : edge p t i
    · have g := apart p t i h
      specialize b h
      simp only [move, dif_pos h]
      exact ⟨fun _ => b, fun e => (g e).elim⟩
    specialize a h
    by_cases g : edge p t (i+1)
    · simp [move,h,g,a,add_right_comm]
    simp [move,h,g,a]

lemma active (p : P n) (t k i : ℕ) (hi : i+1 < n) (ht : (i+1)%2 = t%2) :
    c (p * rot p t) k (i+1) = min (c p k i + 1) (c p k (i+2)) := by
  obtain ⟨a,b⟩ := changeC p t k (i+1) hi.le
  rw [succ p k (i+1), succ p k i]
  by_cases h : edge p t (i+1)
  · specialize b h
    rw [Nat.add_sub_cancel, succ p] at b
    simp [edge] at h
    unfold bit at *
    split_ifs at * <;> omega
  specialize a h
  rw [a, succ p]
  simp [edge,hi,ht] at h
  unfold bit
  split_ifs <;> omega

def invCount (p : P n) (t : ℕ) : Prop :=
  ∀ k ≤ n, ∀ i ≤ n, i ≤ c p k i ∨ k ≤ c p k i ∨
    i+k+t ≤ 2*c p k i+n+(if i%2 = t%2 then 1 else 0)

lemma advance (p : P n) (t : ℕ) (h : invCount p t) :
    invCount (p * rot p t) (t+1) := by
  intro k hk i hi
  by_cases e : i%2 = t%2
  · cases i with
    | zero => exact Or.inl (Nat.zero_le _)
    | succ i =>
      by_cases l : i+1 = n
      · rw [l,total _ _ hk]
        omega
      have a := h k hk i (by omega)
      have b := h k hk (i+2) (by omega)
      rw [if_neg (show i%2 ≠ t%2 by omega)] at a
      rw [if_neg (show (i+2)%2 ≠ t%2 by omega)] at b
      rw [active p t k i (by omega) e]
      omega
  have g : ¬ edge p t i := fun z => e z.2.2.1
  rw [(changeC p t k i hi).1 g, if_pos (show i%2 = (t+1)%2 by omega)]
  have a := h k hk i hi
  rw [if_neg e] at a
  omega

lemma sortedWord (p : P n) (t : ℕ) : ∃ q, ReachableIn t p q ∧ invCount q t := by
  induction t with
  | zero =>
    refine ⟨p, ⟨[], by simp⟩, ?_⟩
    intro k hk i hi
    have := bounds p k i hi hk
    omega
  | succ t ih =>
    obtain ⟨q,⟨w,hw,hg,he⟩,hq⟩ := ih
    refine ⟨_, ⟨w ++ [rot q t], by simp [hw], ?_, by simp [← mul_assoc,he]⟩,
      advance q t hq⟩
    intro g h
    simp at h
    rcases h with h | rfl
    · exact hg _ h
    exact good q t

lemma finish (q : P n) (h : invCount q n) : q = 1 := by
  have diag (i : ℕ) (hi : i ≤ n) : c q i i = i := by
    have := bounds q i i hi hi
    have a := h i hi i hi
    split at a <;> omega
  have small (i : Fin n) : (q i).val ≤ i.val := by
    have a := diag (i.val+1) i.isLt
    rw [succ] at a
    have b := (bounds q (i.val+1) i.val i.isLt.le i.isLt).1
    simp only [bit,val,dif_pos i.isLt,Fin.eta] at a
    split at a <;> omega
  ext i
  suffices ∀ j : ℕ, ∀ x : Fin n, x.val = j → (q x).val = j from this _ i rfl
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro x hx
    have a := small x
    by_contra e
    have b := ih (q x).val (by omega) (q x) rfl
    have d := q.injective (Fin.ext b : q (q x) = q x)
    exact e (by rw [d,hx])

lemma upper (p q : P n) : ReachableIn n p q := by
  obtain ⟨r,⟨w,a,b,d⟩,h⟩ := sortedWord (q⁻¹ * p) n
  rw [finish r h, mul_assoc, inv_mul_eq_one] at d
  exact ⟨w,a,b,d.symm⟩

lemma lip (n : ℕ) (hn : 0 < n) (k : ℕ) (p q : P n) (h : ReachableIn k p q) :
    posZero hn p ≤ posZero hn q + k ∧ posZero hn q ≤ posZero hn p + k := by
  obtain ⟨w,a,b,rfl⟩ := h
  induction w generalizing p k with
  | nil => simp
  | cons g w ih =>
    simp only [List.length_cons] at a
    have d := b g (by simp)
    have e : g⁻¹ = g := inv_eq_of_mul_eq_one_right (show g * g = 1 from
      Equiv.ext d.1)
    have u := d.2 (p⁻¹ ⟨0,hn⟩)
    have v := ih (k-1) (p*g) (by omega) (fun x hx => b x (by simp [hx]))
    rw [List.prod_cons, ← mul_assoc]
    simp only [posZero,mul_inv_rev,e,Equiv.Perm.mul_apply] at v ⊢
    omega

def fiber (hn : 0 < n) (i : ℕ) :=
  Finset.univ.filter (fun p : P n => posZero hn p = i)

lemma same (hn : 0 < n) (i j : Fin n) : (fiber hn i.val).card = (fiber hn j.val).card := by
  have f (x y : Fin n) (p : P n) (hp : p ∈ fiber hn x.val) :
      p * Equiv.swap x y ∈ fiber hn y.val := by
    have hp := (Finset.mem_filter.mp hp).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    unfold posZero
    have e : p⁻¹ ⟨0,hn⟩ = x := Fin.ext hp
    rw [mul_inv_rev, Equiv.Perm.mul_apply, e]
    simp
  refine Finset.card_bij' (fun p _ => p * Equiv.swap i j)
    (fun p _ => p * Equiv.swap j i) (f i j) (f j i) ?_ ?_
  · intro p _
    rw [Equiv.swap_comm j i,mul_assoc]
    simp
  intro p _
  rw [Equiv.swap_comm j i,mul_assoc]
  simp

lemma countSet (hn : 0 < n) (s : Finset ℕ) (hs : ∀ i ∈ s, i < n) (j : Fin n) :
    (Finset.univ.filter (fun p : P n => posZero hn p ∈ s)).card =
      s.card * (fiber hn j.val).card := by
  rw [Finset.card_eq_sum_card_fiberwise (s := Finset.univ.filter (fun p : P n => posZero hn p ∈ s)) (f := posZero hn) (t := s)
    (fun _ h => (Finset.mem_filter.mp h).2)]
  trans ∑ _i ∈ s, (fiber hn j.val).card
  · apply Finset.sum_congr rfl
    intro i hi
    rw [← same hn ⟨i,hs i hi⟩ j]
    congr 1
    ext p
    simp [fiber]
    grind
  simp

lemma uniform (n : ℕ) (hn : 0 < n) (j : Fin n) :
    n * (fiber hn j.val).card = Fintype.card (P n) := by
  have h := countSet hn (Finset.range n) (fun _ => Finset.mem_range.mp) j
  simpa [posZero] using h.symm

lemma spread (n : ℕ) (hn : 4 ≤ n) (m : ℕ) :
    Fintype.card (P n) ≤ 4 * (Finset.univ.filter (fun p : P n =>
      m+n/4 < posZero (by omega) p ∨ posZero (by omega) p + n/4 < m)).card := by
  have hn' : 0 < n := by omega
  let j : Fin n := ⟨0,hn'⟩
  let far := fun x : ℕ => m+n/4 < x ∨ x+n/4 < m
  let s := (Finset.range n).filter far
  have a : ((Finset.range n).filter (fun x => ¬ far x)).card ≤ 2*(n/4)+1 := by
    apply le_trans (b := (Finset.range (2*(n/4)+1)).card) _ (by simp)
    apply Finset.card_le_card_of_injOn (fun x => x+n/4-m)
    · intro x hx
      simp [far] at hx
      simp
      omega
    intro x hx y hy e
    simp [far] at hx hy
    dsimp at e
    omega
  have b : n ≤ 4*s.card := by
    have u := Finset.card_filter_add_card_filter_not (s := Finset.range n) far
    rw [Finset.card_range] at u
    unfold s
    omega
  rw [← uniform n hn' j]
  refine le_trans (Nat.mul_le_mul_right _ b) ?_
  rw [mul_assoc, ← countSet hn' s (fun _ h => Finset.mem_range.mp (Finset.mem_filter.mp h).1)]
  exact Nat.mul_le_mul_left _ (Finset.card_le_card (fun _ h =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_filter.mp h).2).2⟩))

lemma braid (a b d : Fin n) (ab : a ≠ b) (ad : a ≠ d) (bd : b ≠ d) :
    (Equiv.swap a b * Equiv.swap b d)^3 = 1 := by
  apply Equiv.ext
  intro x
  by_cases ha : x = a
  · subst x
    simp [pow_succ,Equiv.Perm.mul_apply,Equiv.swap_apply_def,ab,ad,Ne.symm ad,Ne.symm bd]
  by_cases hb : x = b
  · subst x
    simp [pow_succ,Equiv.Perm.mul_apply,Equiv.swap_apply_def,ab,ad,Ne.symm ad,Ne.symm bd]
  by_cases hd : x = d
  · subst x
    simp [pow_succ,Equiv.Perm.mul_apply,Equiv.swap_apply_def,ab,ad,Ne.symm ad,Ne.symm bd]
  simp [pow_succ,Equiv.Perm.mul_apply,Equiv.swap_apply_def,ha,hb,hd]

lemma farSq (a b d e : Fin n) (ad : a ≠ d) (ae : a ≠ e) (bd : b ≠ d) (be : b ≠ e) :
    (Equiv.swap a b * Equiv.swap d e)^2 = 1 := by
  have h : Commute (Equiv.swap a b) (Equiv.swap d e) := by
    show Equiv.swap a b * Equiv.swap d e = Equiv.swap d e * Equiv.swap a b
    apply Equiv.ext
    intro x
    simp only [Equiv.Perm.mul_apply,Equiv.swap_apply_def]
    grind
  rw [h.mul_pow]
  simp [pow_two]

end OMA.Aux_mo_397494

open OMA.Aux_mo_397494 OMA.S_mo_397494 in
theorem OMA.solution : type_of% @OMA.S_mo_397494.main := by
  refine ⟨lip, fun _ => upper, ?_, ⟨uniform, spread⟩, fun _ _ h => Equiv.ext h.1, ?_, ?_⟩
  · intro n hn
    let a : Fin n := ⟨0,hn⟩
    let b : Fin n := ⟨n-1,by omega⟩
    refine ⟨1, Equiv.swap a b, ?_⟩
    intro k hk
    have h := (lip n hn k _ _ hk).2
    change ((Equiv.swap a b)⁻¹ a).val ≤ ((1 : P n)⁻¹ a).val + k at h
    simpa [b,a] using h
  · intro n i hi hj
    constructor
    · constructor
      · intro x
        simp [adjSwap]
      intro x
      simp only [adjSwap,Equiv.swap_apply_def]
      split_ifs <;> simp_all only [Fin.ext_iff] <;> omega
    unfold adjSwap; apply braid <;> intro eq <;> have := congrArg Fin.val eq <;> simp at this
    omega
  intro n i j hi hj h
  unfold adjSwap; apply farSq <;> intro eq <;> have := congrArg Fin.val eq <;> simp at this <;> omega
