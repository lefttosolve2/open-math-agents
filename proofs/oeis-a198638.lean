import OMAStatements.S_oeis_a198638
import Mathlib

/-!
# Proof of OEIS A198638

Proves Colin Barker's generating function and closed-form formula for OEIS A198638:
the number of 2n by 2 arrays over 0..2 with values introduced in row-major order such
that every entry equals an even number of its orthogonal neighbors.

The proof has two parts:
1. S_3 color-permutation symmetry relates `a n` (with `RowMajorNew`) to the unrestricted
   count `S n`: `6 * a n = S n + 3 * (if n = 1 then 1 else 0)` for all `n >= 1`.
2. A 3-state row-by-row dynamic program counts `m x 2` prefixes, yielding the linear
   recurrence `S (n + 2) + 16 * S n = 12 * S (n + 1)` for `n >= 1`, from which both
   the rational generating function and the real closed form follow immediately.
-/

namespace OMA.P_oeis_a198638

open PowerSeries Finset OMA.S_oeis_a198638

/-! ### Basic neighbor-count lemmas for 2-column arrays -/

private lemma horiz_card {m : ℕ} (x : Fin m → Fin 2 → Fin 3) (i : Fin m) (j : Fin 2) :
    ((univ : Finset (Fin 2)).filter
      (fun j' => (j'.val + 1 = j.val ∨ j.val + 1 = j'.val) ∧ x i j' = x i j)).card =
    if x i 0 = x i 1 then 1 else 0 := by
  fin_cases j <;> rw [Finset.card_filter, Fin.sum_univ_two] <;> simp [eq_comm]

private lemma eqNbrs_one (x : Fin 1 → Fin 2 → Fin 3) (j : Fin 2) :
    eqNbrs x 0 j = if x 0 0 = x 0 1 then 1 else 0 := by
  unfold eqNbrs
  rw [horiz_card]
  have hv : ((univ : Finset (Fin 1)).filter
      (fun i' => (i'.val + 1 = (0 : Fin 1).val ∨ (0 : Fin 1).val + 1 = i'.val) ∧
        x i' j = x 0 j)).card = 0 := by
    rw [Finset.card_filter, Fin.sum_univ_one]; simp
  omega

private lemma eqNbrs_castSucc_lt {m : ℕ} (x : Fin (m + 2) → Fin 2 → Fin 3)
    (i : Fin m) (j : Fin 2) :
    eqNbrs x i.castSucc.castSucc j = eqNbrs (fun k => x k.castSucc) i.castSucc j := by
  unfold eqNbrs
  congr 1
  simp only [Finset.card_filter]
  rw [Fin.sum_univ_castSucc]
  have h0 : ¬(((Fin.last (m + 1)).val + 1 = i.castSucc.castSucc.val ∨
      i.castSucc.castSucc.val + 1 = (Fin.last (m + 1)).val) ∧
      x (Fin.last (m + 1)) j = x i.castSucc.castSucc j) := by
    simp only [Fin.val_last, Fin.val_castSucc]; omega
  rw [if_neg h0, add_zero]
  simp [Fin.val_castSucc]

private lemma eqNbrs_castSucc_last {m : ℕ} (x : Fin (m + 2) → Fin 2 → Fin 3) (j : Fin 2) :
    eqNbrs x (Fin.last m).castSucc j =
    eqNbrs (fun k => x k.castSucc) (Fin.last m) j +
      if x (Fin.last (m + 1)) j = x (Fin.last m).castSucc j then 1 else 0 := by
  unfold eqNbrs
  dsimp only
  have hv :
      ((univ : Finset (Fin (m + 2))).filter
        (fun i' => (i'.val + 1 = (Fin.last m).castSucc.val ∨
          (Fin.last m).castSucc.val + 1 = i'.val) ∧ x i' j = x (Fin.last m).castSucc j)).card =
      ((univ : Finset (Fin (m + 1))).filter
        (fun i' => (i'.val + 1 = (Fin.last m).val ∨
          (Fin.last m).val + 1 = i'.val) ∧ x i'.castSucc j = x (Fin.last m).castSucc j)).card +
      if x (Fin.last (m + 1)) j = x (Fin.last m).castSucc j then 1 else 0 := by
    simp only [Finset.card_filter]
    rw [Fin.sum_univ_castSucc]
    simp
  rw [hv]
  omega

private lemma eqNbrs_last {m : ℕ} (x : Fin (m + 2) → Fin 2 → Fin 3) (j : Fin 2) :
    eqNbrs x (Fin.last (m + 1)) j =
    (if x (Fin.last (m + 1)) 0 = x (Fin.last (m + 1)) 1 then 1 else 0) +
      if x (Fin.last m).castSucc j = x (Fin.last (m + 1)) j then 1 else 0 := by
  unfold eqNbrs
  rw [horiz_card]
  congr 1
  have hfilt :
      ((univ : Finset (Fin (m + 2))).filter
        (fun i' => (i'.val + 1 = (Fin.last (m + 1)).val ∨
          (Fin.last (m + 1)).val + 1 = i'.val) ∧ x i' j = x (Fin.last (m + 1)) j)) =
      if x (Fin.last m).castSucc j = x (Fin.last (m + 1)) j then {(Fin.last m).castSucc} else ∅ := by
    split_ifs with h
    · ext i'
      simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.val_last]
      constructor
      · rintro ⟨hi, _⟩; exact Fin.ext (by simp; omega)
      · rintro rfl; exact ⟨by simp, h⟩
    · ext i'
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, Fin.val_last, not_and]
      intro hi heq
      have : i' = (Fin.last m).castSucc := Fin.ext (by simp; omega)
      rw [this] at heq
      exact h heq
  rw [hfilt]
  split_ifs <;> simp

private lemma eqNbrs_comp_inj {m : ℕ} (f : Fin 3 → Fin 3) (hf : Function.Injective f)
    (x : Fin m → Fin 2 → Fin 3) (i : Fin m) (j : Fin 2) :
    eqNbrs (fun i j => f (x i j)) i j = eqNbrs x i j := by
  simp [eqNbrs, hf.eq_iff]

private lemma eqNbrs_cast {m₁ m₂ : ℕ} (h : m₁ = m₂) (x : Fin m₂ → Fin 2 → Fin 3)
    (i : Fin m₁) (j : Fin 2) :
    eqNbrs (fun k => x (k.cast h)) i j = eqNbrs x (i.cast h) j := by
  subst h
  rfl

/-! ### Part 1: S_3 color-permutation symmetry -/

private def S (n : ℕ) : ℕ :=
  ((univ : Finset (Fin (2 * n) → Fin 2 → Fin 3)).filter Cond).card

private def IsConst {m : ℕ} (x : Fin m → Fin 2 → Fin 3) : Prop :=
  ∃ c : Fin 3, ∀ i j, x i j = c

private instance {m : ℕ} : DecidablePred (@IsConst m) := fun x => by
  unfold IsConst; infer_instance

private lemma eqNbrs_const_row1 {m : ℕ} (hm : 3 ≤ m) (c : Fin 3) :
    eqNbrs (fun (_ : Fin m) (_ : Fin 2) => c) ⟨1, by omega⟩ 0 = 3 := by
  unfold eqNbrs
  rw [horiz_card (fun (_ : Fin m) (_ : Fin 2) => c) ⟨1, by omega⟩ 0]
  have hv :
      ((univ : Finset (Fin m)).filter
        (fun i' => (i'.val + 1 = 1 ∨ 1 + 1 = i'.val) ∧ c = c)).card = 2 := by
    have hfilt :
        ((univ : Finset (Fin m)).filter
          (fun i' => (i'.val + 1 = 1 ∨ 1 + 1 = i'.val) ∧ c = c)) =
        {⟨0, by omega⟩, ⟨2, by omega⟩} := by
      ext i'
      simp only [mem_filter, mem_univ, true_and, and_true, mem_insert, mem_singleton, Fin.ext_iff]
      omega
    rw [hfilt, Finset.card_pair]
    simp [Fin.ext_iff]
  change (if c = c then 1 else 0) +
      ((univ : Finset (Fin m)).filter
        (fun i' => (i'.val + 1 = 1 ∨ 1 + 1 = i'.val) ∧ c = c)).card = 3
  rw [hv]
  simp

private lemma not_cond_const_of_ge_two {n : ℕ} (hn : 2 ≤ n)
    {x : Fin (2 * n) → Fin 2 → Fin 3} (hc : Cond x) : ¬IsConst x := by
  rintro ⟨c, hxc⟩
  have hx : x = fun _ _ => c := funext fun i => funext fun j => hxc i j
  have h1 := hc ⟨1, by omega⟩ 0
  rw [hx, eqNbrs_const_row1 (by omega)] at h1
  omega

private lemma cond_const_one (c : Fin 3) :
    Cond (fun (_ : Fin (2 * 1)) (_ : Fin 2) => c) := by
  intro i j
  unfold eqNbrs
  rw [horiz_card (fun (_ : Fin (2 * 1)) (_ : Fin 2) => c) i j]
  have hv :
      ((univ : Finset (Fin (2 * 1))).filter
        (fun i' => (i'.val + 1 = i.val ∨ i.val + 1 = i'.val) ∧ c = c)).card = 1 := by
    fin_cases i <;> rw [Finset.card_filter, Fin.sum_univ_two] <;> simp
  change ((if c = c then 1 else 0) +
      ((univ : Finset (Fin (2 * 1))).filter
        (fun i' => (i'.val + 1 = i.val ∨ i.val + 1 = i'.val) ∧ c = c)).card) % 2 = 0
  rw [hv]
  simp

private lemma rowMajor_zero_zero {m : ℕ} (hm : 0 < m)
    {x : Fin m → Fin 2 → Fin 3} (hrm : RowMajorNew x) :
    x ⟨0, hm⟩ 0 = 0 := by
  by_contra hne
  have hpos : (0 : Fin 3) < x ⟨0, hm⟩ 0 := Fin.pos_of_ne_zero hne
  obtain ⟨i', j', hlt, _⟩ := hrm ⟨0, hm⟩ 0 0 hpos
  rcases hlt with hi | ⟨_, hj⟩
  · exact Nat.not_lt_zero _ hi
  · exact Nat.not_lt_zero _ hj

private noncomputable def mkPerm (c₀ c₁ : Fin 3) (hne : c₀ ≠ c₁) : Equiv.Perm (Fin 3) :=
  Equiv.ofBijective (fun k : Fin 3 => if k = 0 then c₀ else if k = 1 then c₁ else -(c₀ + c₁))
    (by
      have h : ∀ a b : Fin 3, a ≠ b →
          Function.Bijective (fun k : Fin 3 => if k = 0 then a else if k = 1 then b else -(a + b)) := by
        decide
      exact h c₀ c₁ hne)

private lemma perm_eq_one_of_fix01 (τ : Equiv.Perm (Fin 3)) (h0 : τ 0 = 0) (h1 : τ 1 = 1) :
    τ = 1 := by
  refine Equiv.ext fun k => ?_
  match k with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ =>
      have h20 : τ 2 ≠ 0 := by intro h; exact absurd (τ.injective (h.trans h0.symm)) (by decide)
      have h21 : τ 2 ≠ 1 := by intro h; exact absurd (τ.injective (h.trans h1.symm)) (by decide)
      match h2 : τ 2 with
      | ⟨0, _⟩ => exact absurd h2 h20
      | ⟨1, _⟩ => exact absurd h2 h21
      | ⟨2, _⟩ => rfl

private lemma card_nonconst_symm (n : ℕ) (hn : 1 ≤ n) :
    6 * ((univ : Finset (Fin (2 * n) → Fin 2 → Fin 3)).filter
        (fun x => Cond x ∧ RowMajorNew x ∧ ¬IsConst x)).card =
      ((univ : Finset (Fin (2 * n) → Fin 2 → Fin 3)).filter
        (fun x => Cond x ∧ ¬IsConst x)).card := by
  have hperm : (univ : Finset (Equiv.Perm (Fin 3))).card = 6 := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]; rfl
  rw [← hperm, ← Finset.card_product]
  refine Finset.card_bij (fun p _ => fun i j => p.1 (p.2 i j)) ?_ ?_ ?_
  · intro p hp
    simp only [mem_product, mem_univ, true_and, mem_filter] at hp ⊢
    rcases hp with ⟨hc, _, hnc⟩
    refine ⟨?_, ?_⟩
    · intro i j; rw [eqNbrs_comp_inj _ p.1.injective]; exact hc i j
    · rintro ⟨c, hconst⟩
      exact hnc ⟨p.1.symm c, fun i j => by rw [← hconst i j, Equiv.symm_apply_apply]⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [mem_product, mem_univ, true_and, mem_filter] at hp₁ hp₂
    rcases hp₁ with ⟨_, hrm₁, hnc₁⟩
    rcases hp₂ with ⟨_, hrm₂, _⟩
    set τ : Equiv.Perm (Fin 3) := p₂.1⁻¹ * p₁.1
    have hτ : ∀ i j, p₂.2 i j = τ (p₁.2 i j) := fun i j => by
      have hij := congr_fun (congr_fun heq i) j
      change p₂.2 i j = p₂.1.symm (p₁.1 (p₁.2 i j))
      rw [hij, Equiv.symm_apply_apply]
    have h0₁ := rowMajor_zero_zero (by omega) hrm₁
    have h0₂ := rowMajor_zero_zero (by omega) hrm₂
    have hτ0 : τ 0 = 0 := by
      have := hτ ⟨0, by omega⟩ 0
      rw [h0₁, h0₂] at this
      exact this.symm
    have hne0 : ∃ pos : Fin (2 * n * 2),
        p₁.2 ⟨pos.val / 2, by omega⟩ ⟨pos.val % 2, Nat.mod_lt _ (by omega)⟩ ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hnc₁
      refine ⟨0, fun i j => ?_⟩
      have := hall ⟨2 * i.val + j.val, by omega⟩
      have h1 : (⟨(2 * i.val + j.val) / 2, by omega⟩ : Fin (2 * n)) = i := Fin.ext (by simp; omega)
      have h2 : (⟨(2 * i.val + j.val) % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2) = j := Fin.ext (by simp; omega)
      rw [h1, h2] at this
      exact this
    let Spos := (univ : Finset (Fin (2 * n * 2))).filter fun pos =>
      p₁.2 ⟨pos.val / 2, by omega⟩ ⟨pos.val % 2, Nat.mod_lt _ (by omega)⟩ ≠ 0
    have hSne : Spos.Nonempty := by
      obtain ⟨pos, hpos⟩ := hne0
      exact ⟨pos, mem_filter.mpr ⟨mem_univ _, hpos⟩⟩
    let pmin := Spos.min' hSne
    have hpmin_mem : pmin ∈ Spos := Finset.min'_mem Spos hSne
    have hpmin_ne : p₁.2 ⟨pmin.val / 2, by omega⟩ ⟨pmin.val % 2, Nat.mod_lt _ (by omega)⟩ ≠ 0 :=
      (mem_filter.mp hpmin_mem).2
    have hbefore : ∀ i' j', (i' < ⟨pmin.val / 2, by omega⟩ ∨
        (i' = ⟨pmin.val / 2, by omega⟩ ∧ j' < ⟨pmin.val % 2, Nat.mod_lt _ (by omega)⟩)) →
        p₁.2 i' j' = 0 := by
      intro i' j' hlt
      by_contra hne
      let pos' : Fin (2 * n * 2) := ⟨2 * i'.val + j'.val, by omega⟩
      have hpos'_mem : pos' ∈ Spos := by
        rw [mem_filter]
        refine ⟨mem_univ _, ?_⟩
        have h1 : (⟨pos'.val / 2, by omega⟩ : Fin (2 * n)) = i' := Fin.ext (by simp [pos']; omega)
        have h2 : (⟨pos'.val % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2) = j' := Fin.ext (by simp [pos']; omega)
        simpa [h1, h2] using hne
      have hle := Finset.min'_le Spos pos' hpos'_mem
      rcases hlt with hi | ⟨hi, hj⟩
      · have : pos'.val < pmin.val := by
          simp only [pos', Fin.lt_def] at hi ⊢; omega
        exact not_lt_of_ge hle this
      · have hi' : i'.val = pmin.val / 2 := congr_arg Fin.val hi
        have : pos'.val < pmin.val := by
          simp only [pos', Fin.lt_def] at hj ⊢; omega
        exact not_lt_of_ge hle this
    have hp₁_one : p₁.2 ⟨pmin.val / 2, by omega⟩ ⟨pmin.val % 2, Nat.mod_lt _ (by omega)⟩ = 1 := by
      have hv_lt := (p₁.2 ⟨pmin.val / 2, by omega⟩ ⟨pmin.val % 2, Nat.mod_lt _ (by omega)⟩).isLt
      have hv_ne0 : (p₁.2 ⟨pmin.val / 2, by omega⟩ ⟨pmin.val % 2, Nat.mod_lt _ (by omega)⟩).val ≠ 0 :=
        fun h0 => hpmin_ne (Fin.ext h0)
      by_contra hne1
      have hv_ne1 : (p₁.2 ⟨pmin.val / 2, by omega⟩ ⟨pmin.val % 2, Nat.mod_lt _ (by omega)⟩).val ≠ 1 :=
        fun h1 => hne1 (Fin.ext h1)
      have hv2 : (1 : Fin 3) < p₁.2 ⟨pmin.val / 2, by omega⟩ ⟨pmin.val % 2, Nat.mod_lt _ (by omega)⟩ :=
        Fin.lt_def.mpr (by change 1 < _; omega)
      obtain ⟨i', j', hlt, hval⟩ := hrm₁ _ _ 1 hv2
      rw [hbefore i' j' hlt] at hval
      exact absurd hval (by decide)
    have hp₂_one : p₂.2 ⟨pmin.val / 2, by omega⟩ ⟨pmin.val % 2, Nat.mod_lt _ (by omega)⟩ = 1 := by
      have hne₂ : p₂.2 ⟨pmin.val / 2, by omega⟩ ⟨pmin.val % 2, Nat.mod_lt _ (by omega)⟩ ≠ 0 := by
        rw [hτ, hp₁_one, ← hτ0]
        exact fun h => absurd (τ.injective h) (by decide)
      have hv_lt := (p₂.2 ⟨pmin.val / 2, by omega⟩ ⟨pmin.val % 2, Nat.mod_lt _ (by omega)⟩).isLt
      have hv_ne0 : (p₂.2 ⟨pmin.val / 2, by omega⟩ ⟨pmin.val % 2, Nat.mod_lt _ (by omega)⟩).val ≠ 0 :=
        fun h0 => hne₂ (Fin.ext h0)
      by_contra hne1
      have hv_ne1 : (p₂.2 ⟨pmin.val / 2, by omega⟩ ⟨pmin.val % 2, Nat.mod_lt _ (by omega)⟩).val ≠ 1 :=
        fun h1 => hne1 (Fin.ext h1)
      have hv2 : (1 : Fin 3) < p₂.2 ⟨pmin.val / 2, by omega⟩ ⟨pmin.val % 2, Nat.mod_lt _ (by omega)⟩ :=
        Fin.lt_def.mpr (by change 1 < _; omega)
      obtain ⟨i', j', hlt, hval⟩ := hrm₂ _ _ 1 hv2
      rw [hτ, hbefore i' j' hlt, hτ0] at hval
      exact absurd hval (by decide)
    have hτ1 : τ 1 = 1 := by
      have := hτ ⟨pmin.val / 2, by omega⟩ ⟨pmin.val % 2, Nat.mod_lt _ (by omega)⟩
      rw [hp₁_one, hp₂_one] at this
      exact this.symm
    have hτeq : τ = 1 := perm_eq_one_of_fix01 τ hτ0 hτ1
    have hp1eq : p₁.1 = p₂.1 := by
      have : p₂.1⁻¹ * p₁.1 = 1 := hτeq
      exact (inv_mul_eq_one.mp this).symm
    refine Prod.ext hp1eq (funext fun i => funext fun j => ?_)
    have := hτ i j
    rw [hτeq] at this
    exact this.symm
  · intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy
    rcases hy with ⟨hcy, hncy⟩
    let c₀ := y ⟨0, by omega⟩ 0
    have hne0 : ∃ pos : Fin (2 * n * 2),
        y ⟨pos.val / 2, by omega⟩ ⟨pos.val % 2, Nat.mod_lt _ (by omega)⟩ ≠ c₀ := by
      by_contra hall
      push Not at hall
      apply hncy
      refine ⟨c₀, fun i j => ?_⟩
      have := hall ⟨2 * i.val + j.val, by omega⟩
      have h1 : (⟨(2 * i.val + j.val) / 2, by omega⟩ : Fin (2 * n)) = i := Fin.ext (by simp; omega)
      have h2 : (⟨(2 * i.val + j.val) % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2) = j := Fin.ext (by simp; omega)
      rw [h1, h2] at this
      exact this
    let Spos := (univ : Finset (Fin (2 * n * 2))).filter fun pos =>
      y ⟨pos.val / 2, by omega⟩ ⟨pos.val % 2, Nat.mod_lt _ (by omega)⟩ ≠ c₀
    have hSne : Spos.Nonempty := by
      obtain ⟨pos, hpos⟩ := hne0
      exact ⟨pos, mem_filter.mpr ⟨mem_univ _, hpos⟩⟩
    let pmin := Spos.min' hSne
    have hpmin_mem : pmin ∈ Spos := Finset.min'_mem Spos hSne
    let c₁ := y ⟨pmin.val / 2, by omega⟩ ⟨pmin.val % 2, Nat.mod_lt _ (by omega)⟩
    have hne : c₀ ≠ c₁ := Ne.symm (mem_filter.mp hpmin_mem).2
    let σ := mkPerm c₀ c₁ hne
    have hσ0 : σ 0 = c₀ := rfl
    have hσ1 : σ 1 = c₁ := rfl
    let x : Fin (2 * n) → Fin 2 → Fin 3 := fun i j => σ.symm (y i j)
    refine ⟨(σ, x), ?_, ?_⟩
    · simp only [mem_product, mem_univ, true_and, mem_filter]
      refine ⟨?_, ?_, ?_⟩
      · intro i j; rw [eqNbrs_comp_inj _ σ.symm.injective]; exact hcy i j
      · intro i j u hu
        have hx00 : x ⟨0, by omega⟩ 0 = 0 := by
          change σ.symm c₀ = 0; rw [← hσ0, Equiv.symm_apply_apply]
        have hx1 : x ⟨pmin.val / 2, by omega⟩ ⟨pmin.val % 2, Nat.mod_lt _ (by omega)⟩ = 1 := by
          change σ.symm c₁ = 1; rw [← hσ1, Equiv.symm_apply_apply]
        have hu_lt : u.val < (x i j).val := hu
        have hx_lt : (x i j).val < 3 := (x i j).isLt
        by_cases hu0 : u.val = 0
        · have hu_eq : u = 0 := Fin.ext hu0
          rw [hu_eq]
          refine ⟨⟨0, by omega⟩, 0, ?_, hx00⟩
          have hne_pos : ¬(i = ⟨0, by omega⟩ ∧ j = 0) := by
            rintro ⟨hi, hj⟩; rw [hi, hj, hx00] at hu_lt; omega
          by_cases hi : i.val = 0
          · right
            refine ⟨Fin.ext hi.symm, ?_⟩
            have hj : j.val ≠ 0 := fun hj0 => hne_pos ⟨Fin.ext hi, Fin.ext hj0⟩
            simp only [Fin.lt_def, Fin.val_zero]; omega
          · left; simp only [Fin.lt_def]; omega
        · have hu1 : u.val = 1 := by omega
          have hu_eq : u = 1 := Fin.ext hu1
          rw [hu_eq]
          have hx2 : x i j = 2 := Fin.ext (by change (x i j).val = 2; omega)
          have hyij_ne_c0 : y i j ≠ c₀ := by
            intro h
            have : x i j = 0 := by change σ.symm (y i j) = 0; rw [h, ← hσ0, Equiv.symm_apply_apply]
            rw [hx2] at this; exact absurd this (by decide)
          have hyij_ne_c1 : y i j ≠ c₁ := by
            intro h
            have : x i j = 1 := by change σ.symm (y i j) = 1; rw [h, ← hσ1, Equiv.symm_apply_apply]
            rw [hx2] at this; exact absurd this (by decide)
          let pos : Fin (2 * n * 2) := ⟨2 * i.val + j.val, by omega⟩
          have hpos_mem : pos ∈ Spos := by
            rw [mem_filter]
            refine ⟨mem_univ _, ?_⟩
            have h1 : (⟨pos.val / 2, by omega⟩ : Fin (2 * n)) = i := Fin.ext (by simp [pos]; omega)
            have h2 : (⟨pos.val % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2) = j := Fin.ext (by simp [pos]; omega)
            rw [h1, h2]
            exact hyij_ne_c0
          have hle : pmin.val ≤ pos.val := Finset.min'_le Spos pos hpos_mem
          have hne_pos : pmin.val ≠ pos.val := by
            intro heq
            apply hyij_ne_c1
            change y i j = y ⟨pmin.val / 2, by omega⟩ ⟨pmin.val % 2, Nat.mod_lt _ (by omega)⟩
            have heq' : pmin.val = 2 * i.val + j.val := heq
            have h1 : i = ⟨pmin.val / 2, by omega⟩ := Fin.ext (by simp; omega)
            have h2 : j = ⟨pmin.val % 2, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by simp; omega)
            exact congr (congr_arg y h1) h2
          have hlt : pmin.val < 2 * i.val + j.val := by
            simp only [pos] at hle hne_pos; omega
          refine ⟨⟨pmin.val / 2, by omega⟩, ⟨pmin.val % 2, Nat.mod_lt _ (by omega)⟩, ?_, hx1⟩
          by_cases hdiv : pmin.val / 2 < i.val
          · left; exact hdiv
          · right
            refine ⟨Fin.ext (by simp; omega), ?_⟩
            simp only [Fin.lt_def]; omega
      · rintro ⟨c, hconst⟩
        exact hncy ⟨σ c, fun i j => by rw [← hconst i j]; exact (Equiv.apply_symm_apply σ _).symm⟩
    · exact funext fun i => funext fun j => Equiv.apply_symm_apply σ (y i j)

private lemma six_mul_a_eq_S {n : ℕ} (hn : 2 ≤ n) : 6 * a n = S n := by
  have hsym := card_nonconst_symm n (by omega)
  have h1 : ((univ : Finset (Fin (2 * n) → Fin 2 → Fin 3)).filter
      (fun x => Cond x ∧ RowMajorNew x ∧ ¬IsConst x)) =
      (univ : Finset (Fin (2 * n) → Fin 2 → Fin 3)).filter (fun x => Cond x ∧ RowMajorNew x) := by
    ext x; simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨hc, hr, _⟩ => ⟨hc, hr⟩, fun ⟨hc, hr⟩ => ⟨hc, hr, not_cond_const_of_ge_two hn hc⟩⟩
  have h2 : ((univ : Finset (Fin (2 * n) → Fin 2 → Fin 3)).filter
      (fun x => Cond x ∧ ¬IsConst x)) =
      (univ : Finset (Fin (2 * n) → Fin 2 → Fin 3)).filter Cond := by
    ext x; simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨hc, _⟩ => hc, fun hc => ⟨hc, not_cond_const_of_ge_two hn hc⟩⟩
  rw [h1, h2] at hsym
  exact hsym

private lemma six_mul_a_one : 6 * a 1 = S 1 + 3 := by
  have hsym := card_nonconst_symm 1 (by omega)
  have ha_split : a 1 =
      ((univ : Finset (Fin (2 * 1) → Fin 2 → Fin 3)).filter
        (fun x => Cond x ∧ RowMajorNew x ∧ ¬IsConst x)).card +
      ((univ : Finset (Fin (2 * 1) → Fin 2 → Fin 3)).filter
        (fun x => Cond x ∧ RowMajorNew x ∧ IsConst x)).card := by
    unfold a
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext x; simp only [mem_union, mem_filter, mem_univ, true_and]; tauto
    · rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [mem_filter] at hx1 hx2; exact hx1.2.2.2 hx2.2.2.2
  have hS_split : S 1 =
      ((univ : Finset (Fin (2 * 1) → Fin 2 → Fin 3)).filter
        (fun x => Cond x ∧ ¬IsConst x)).card +
      ((univ : Finset (Fin (2 * 1) → Fin 2 → Fin 3)).filter
        (fun x => Cond x ∧ IsConst x)).card := by
    unfold S
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext x; simp only [mem_union, mem_filter, mem_univ, true_and]; tauto
    · rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [mem_filter] at hx1 hx2; exact hx1.2.2 hx2.2.2
  have hc_rm : ((univ : Finset (Fin (2 * 1) → Fin 2 → Fin 3)).filter
      (fun x => Cond x ∧ RowMajorNew x ∧ IsConst x)).card = 1 := by
    have hset : (univ : Finset (Fin (2 * 1) → Fin 2 → Fin 3)).filter
        (fun x => Cond x ∧ RowMajorNew x ∧ IsConst x) = {fun _ _ => 0} := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨_, hrm, ⟨c, hxc⟩⟩
        have h0 := rowMajor_zero_zero (by omega) hrm
        rw [hxc ⟨0, by omega⟩ 0] at h0
        exact funext fun i => funext fun j => by rw [hxc i j, h0]
      · rintro rfl
        refine ⟨cond_const_one 0, ?_, ⟨0, fun _ _ => rfl⟩⟩
        intro i j u hu; exact absurd hu (Nat.not_lt_zero _)
    rw [hset, Finset.card_singleton]
  have hc_all : ((univ : Finset (Fin (2 * 1) → Fin 2 → Fin 3)).filter
      (fun x => Cond x ∧ IsConst x)).card = 3 := by
    have hbij : ((univ : Finset (Fin (2 * 1) → Fin 2 → Fin 3)).filter
        (fun x => Cond x ∧ IsConst x)).card = (univ : Finset (Fin 3)).card := by
      refine Finset.card_bij (fun x _ => x ⟨0, by omega⟩ 0) ?_ ?_ ?_
      · intro _ _; exact mem_univ _
      · intro x₁ hx₁ x₂ hx₂ heq
        obtain ⟨c₁, hc₁⟩ := (mem_filter.mp hx₁).2.2
        obtain ⟨c₂, hc₂⟩ := (mem_filter.mp hx₂).2.2
        rw [hc₁, hc₂] at heq
        exact funext fun i => funext fun j => by rw [hc₁ i j, hc₂ i j, heq]
      · intro c _
        refine ⟨fun _ _ => c, ?_, rfl⟩
        exact mem_filter.mpr ⟨mem_univ _, cond_const_one c, ⟨c, fun _ _ => rfl⟩⟩
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  omega

/-! ### Part 2: 3-state row-by-row dynamic program -/

private def GoodPrefix {m : ℕ} (x : Fin (m + 1) → Fin 2 → Fin 3) : Prop :=
  ∀ i : Fin m, ∀ j : Fin 2, eqNbrs x i.castSucc j % 2 = 0

private instance {m : ℕ} : DecidablePred (@GoodPrefix m) := fun x => by
  unfold GoodPrefix; infer_instance

private lemma lastRow_parity_eq : ∀ {m : ℕ} (x : Fin (m + 1) → Fin 2 → Fin 3),
    GoodPrefix x → eqNbrs x (Fin.last m) 0 % 2 = eqNbrs x (Fin.last m) 1 % 2
  | 0, x, _ => by
      rw [show Fin.last 0 = (0 : Fin 1) from rfl, eqNbrs_one, eqNbrs_one]
  | m + 1, x, hgp => by
      have hgp' : GoodPrefix (fun k : Fin (m + 1) => x k.castSucc) := by
        intro i j
        have hi := hgp i.castSucc j
        rw [eqNbrs_castSucc_lt] at hi
        exact hi
      have ih := lastRow_parity_eq (fun k : Fin (m + 1) => x k.castSucc) hgp'
      have h0 := hgp (Fin.last m) 0
      have h1 := hgp (Fin.last m) 1
      rw [eqNbrs_castSucc_last] at h0 h1
      rw [eqNbrs_last, eqNbrs_last]
      split_ifs at h0 h1 ⊢ <;> omega

private def StateSet (m : ℕ) (s b : Bool) : Finset (Fin (m + 1) → Fin 2 → Fin 3) :=
  (univ : Finset (Fin (m + 1) → Fin 2 → Fin 3)).filter fun x =>
    GoodPrefix x ∧ decide (x (Fin.last m) 0 = x (Fin.last m) 1) = s ∧
      decide (eqNbrs x (Fin.last m) 0 % 2 = 1) = b

private def dp (m : ℕ) (s b : Bool) : ℕ := (StateSet m s b).card

private def transWeight : Bool → Bool → Bool → Bool → ℕ
  | true, true, true, false => 1
  | true, false, true, true => 2
  | true, false, false, false => 2
  | false, false, true, true => 1
  | false, false, false, false => 3
  | false, true, false, true => 1
  | _, _, _, _ => 0

private lemma stepCount_eq (r₀ r₁ : Fin 3) (b s' b' : Bool) :
    ((univ : Finset (Fin 3 × Fin 3)).filter fun p =>
      decide (p.1 = r₀) = b ∧ decide (p.2 = r₁) = b ∧
      decide (p.1 = p.2) = s' ∧ xor (decide (p.1 = p.2)) b = b').card =
    transWeight (decide (r₀ = r₁)) b s' b' := by
  revert r₀ r₁ b s' b'
  decide

private lemma dp_zero (s b : Bool) :
    dp 0 s b = ((univ : Finset (Fin 3 × Fin 3)).filter fun p =>
      decide (p.1 = p.2) = s ∧ decide (p.1 = p.2) = b).card := by
  unfold dp StateSet
  refine Finset.card_bij (fun x _ => (x 0 0, x 0 1)) ?_ ?_ ?_
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    rcases hx with ⟨_, hs, hb⟩
    rw [show Fin.last 0 = (0 : Fin 1) from rfl] at hs hb
    rw [eqNbrs_one] at hb
    refine ⟨hs, ?_⟩
    by_cases h : x 0 0 = x 0 1 <;> simp_all
  · intro x₁ _ x₂ _ heq
    have h0 : x₁ 0 0 = x₂ 0 0 := congr_arg Prod.fst heq
    have h1 : x₁ 0 1 = x₂ 0 1 := congr_arg Prod.snd heq
    refine funext fun i => funext fun j => ?_
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => exact h0
    | ⟨0, _⟩, ⟨1, _⟩ => exact h1
  · intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp
    refine ⟨fun _ j => if j = 0 then p.1 else p.2, ?_, by simp⟩
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨fun i => Fin.elim0 i, ?_, ?_⟩
    · simp [hp.1]
    · rw [show Fin.last 0 = (0 : Fin 1) from rfl, eqNbrs_one]
      by_cases h : p.1 = p.2 <;> simp_all

private lemma xor_parity_helper (a b : Prop) [Decidable a] [Decidable b] :
    decide (((if a then 1 else 0) + (if b then 1 else 0)) % 2 = 1) =
      xor (decide a) (decide b) := by
  by_cases ha : a <;> by_cases hb : b <;> simp [ha, hb]

private lemma dp_succ (m : ℕ) (s' b' : Bool) :
    dp (m + 1) s' b' =
      transWeight true true s' b' * dp m true true +
      transWeight true false s' b' * dp m true false +
      transWeight false true s' b' * dp m false true +
      transWeight false false s' b' * dp m false false := by
  let extRow : (Fin (m + 1) → Fin 2 → Fin 3) → Fin 3 × Fin 3 → (Fin (m + 2) → Fin 2 → Fin 3) :=
    fun x' p => Fin.snoc x' (fun j => if j = 0 then p.1 else p.2)
  let G : Finset (Fin (m + 1) → Fin 2 → Fin 3) := univ.filter GoodPrefix
  have hbij :
      dp (m + 1) s' b' =
      (G.sigma fun x' => (univ : Finset (Fin 3 × Fin 3)).filter fun p =>
        decide (p.1 = x' (Fin.last m) 0) = decide (eqNbrs x' (Fin.last m) 0 % 2 = 1) ∧
        decide (p.2 = x' (Fin.last m) 1) = decide (eqNbrs x' (Fin.last m) 0 % 2 = 1) ∧
        decide (p.1 = p.2) = s' ∧
        xor (decide (p.1 = p.2)) (decide (eqNbrs x' (Fin.last m) 0 % 2 = 1)) = b').card := by
    unfold dp StateSet
    refine Finset.card_bij
      (fun x _ => ⟨fun k => x k.castSucc, (x (Fin.last (m + 1)) 0, x (Fin.last (m + 1)) 1)⟩)
      ?_ ?_ ?_
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx
      rcases hx with ⟨hgp, hs, hb⟩
      have hgp' : GoodPrefix (fun k : Fin (m + 1) => x k.castSucc) := by
        intro i j
        have := hgp i.castSucc j
        rw [eqNbrs_castSucc_lt] at this
        exact this
      have hpar := lastRow_parity_eq (fun k : Fin (m + 1) => x k.castSucc) hgp'
      have h0 := hgp (Fin.last m) 0
      have h1 := hgp (Fin.last m) 1
      rw [eqNbrs_castSucc_last] at h0 h1
      rw [eqNbrs_last] at hb
      simp only [G, mem_sigma, mem_filter, mem_univ, true_and]
      have hm0 : decide (x (Fin.last (m + 1)) 0 = x (Fin.last m).castSucc 0) =
          decide (eqNbrs (fun k => x k.castSucc) (Fin.last m) 0 % 2 = 1) := by
        by_cases h : x (Fin.last (m + 1)) 0 = x (Fin.last m).castSucc 0
        · simp_all; omega
        · simp_all
      have hm1 : decide (x (Fin.last (m + 1)) 1 = x (Fin.last m).castSucc 1) =
          decide (eqNbrs (fun k => x k.castSucc) (Fin.last m) 0 % 2 = 1) := by
        by_cases h : x (Fin.last (m + 1)) 1 = x (Fin.last m).castSucc 1
        · simp_all; omega
        · simp_all
      refine ⟨hgp', hm0, hm1, hs, ?_⟩
      rw [xor_parity_helper] at hb
      have hsym : decide (x (Fin.last m).castSucc 0 = x (Fin.last (m + 1)) 0) =
          decide (x (Fin.last (m + 1)) 0 = x (Fin.last m).castSucc 0) := by
        by_cases h : x (Fin.last (m + 1)) 0 = x (Fin.last m).castSucc 0
        · simp [h]
        · simp [h, Ne.symm h]
      rw [hsym, hm0] at hb
      exact hb
    · intro x₁ _ x₂ _ heq
      simp only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq] at heq
      rcases heq with ⟨hpref, h0, h1⟩
      refine funext fun i => funext fun j => ?_
      refine Fin.lastCases ?_ (fun k => congr_fun (congr_fun hpref k) j) i
      match j with
      | ⟨0, _⟩ => exact h0
      | ⟨1, _⟩ => exact h1
    · intro q hq
      simp only [G, mem_sigma, mem_filter, mem_univ, true_and] at hq
      rcases hq with ⟨hgp', hm0, hm1, hs, hb⟩
      let x := extRow q.1 q.2
      have hx_cast : (fun k : Fin (m + 1) => x k.castSucc) = q.1 :=
        funext fun k => funext fun j => by simp [x, extRow, Fin.snoc_castSucc]
      have hx_last0 : x (Fin.last (m + 1)) 0 = q.2.1 := by simp [x, extRow]
      have hx_last1 : x (Fin.last (m + 1)) 1 = q.2.2 := by simp [x, extRow]
      refine ⟨x, ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and]
        have hpar := lastRow_parity_eq q.1 hgp'
        refine ⟨?_, ?_, ?_⟩
        · intro i j
          refine Fin.lastCases ?_ (fun k => ?_) i
          · rw [eqNbrs_castSucc_last, hx_cast]
            match j with
            | ⟨0, _⟩ =>
                have hcast0 : x (Fin.last m).castSucc 0 = q.1 (Fin.last m) 0 :=
                  congr_fun (congr_fun hx_cast (Fin.last m)) 0
                change (eqNbrs q.1 (Fin.last m) 0 +
                  if x (Fin.last (m + 1)) 0 = x (Fin.last m).castSucc 0 then 1 else 0) % 2 = 0
                rw [hx_last0, hcast0]
                by_cases h : q.2.1 = q.1 (Fin.last m) 0
                · simp_all; omega
                · simp_all
            | ⟨1, _⟩ =>
                have hcast1 : x (Fin.last m).castSucc 1 = q.1 (Fin.last m) 1 :=
                  congr_fun (congr_fun hx_cast (Fin.last m)) 1
                change (eqNbrs q.1 (Fin.last m) 1 +
                  if x (Fin.last (m + 1)) 1 = x (Fin.last m).castSucc 1 then 1 else 0) % 2 = 0
                rw [hx_last1, hcast1]
                by_cases h : q.2.2 = q.1 (Fin.last m) 1
                · simp_all; omega
                · simp_all
          · rw [eqNbrs_castSucc_lt, hx_cast]
            exact hgp' k j
        · rw [hx_last0, hx_last1]; exact hs
        · rw [eqNbrs_last, hx_last0, hx_last1]
          have hlast : x (Fin.last m).castSucc 0 = q.1 (Fin.last m) 0 :=
            congr_fun (congr_fun hx_cast (Fin.last m)) 0
          rw [hlast, xor_parity_helper]
          have hsym : decide (q.1 (Fin.last m) 0 = q.2.1) = decide (q.2.1 = q.1 (Fin.last m) 0) := by
            by_cases h : q.2.1 = q.1 (Fin.last m) 0
            · simp [h]
            · simp [h, Ne.symm h]
          rw [hsym, hm0]
          exact hb
      · exact Sigma.ext hx_cast (heq_of_eq (Prod.ext hx_last0 hx_last1))
  rw [hbij, Finset.card_sigma]
  have hsum : ∑ x' ∈ G,
      ((univ : Finset (Fin 3 × Fin 3)).filter fun p =>
        decide (p.1 = x' (Fin.last m) 0) = decide (eqNbrs x' (Fin.last m) 0 % 2 = 1) ∧
        decide (p.2 = x' (Fin.last m) 1) = decide (eqNbrs x' (Fin.last m) 0 % 2 = 1) ∧
        decide (p.1 = p.2) = s' ∧
        xor (decide (p.1 = p.2)) (decide (eqNbrs x' (Fin.last m) 0 % 2 = 1)) = b').card =
      ∑ x' ∈ G, transWeight (decide (x' (Fin.last m) 0 = x' (Fin.last m) 1))
        (decide (eqNbrs x' (Fin.last m) 0 % 2 = 1)) s' b' := by
    refine Finset.sum_congr rfl fun x' _ => ?_
    exact stepCount_eq (x' (Fin.last m) 0) (x' (Fin.last m) 1)
      (decide (eqNbrs x' (Fin.last m) 0 % 2 = 1)) s' b'
  rw [hsum]
  have hpart : G = StateSet m true true ∪ StateSet m true false ∪
      StateSet m false true ∪ StateSet m false false := by
    ext x
    simp only [G, StateSet, mem_union, mem_filter, mem_univ, true_and]
    cases decide (x (Fin.last m) 0 = x (Fin.last m) 1) <;>
    cases decide (eqNbrs x (Fin.last m) 0 % 2 = 1) <;> simp
  have hdisj : ∀ s₁ b₁ s₂ b₂, (s₁, b₁) ≠ (s₂, b₂) →
      Disjoint (StateSet m s₁ b₁) (StateSet m s₂ b₂) := by
    intro s₁ b₁ s₂ b₂ hne
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [StateSet, mem_filter, mem_univ, true_and] at h1 h2
    apply hne
    exact Prod.ext (h1.2.1.symm.trans h2.2.1) (h1.2.2.symm.trans h2.2.2)
  have hconst : ∀ s b, ∑ x' ∈ StateSet m s b,
      transWeight (decide (x' (Fin.last m) 0 = x' (Fin.last m) 1))
        (decide (eqNbrs x' (Fin.last m) 0 % 2 = 1)) s' b' =
      transWeight s b s' b' * dp m s b := by
    intro s b
    have : ∑ x' ∈ StateSet m s b,
        transWeight (decide (x' (Fin.last m) 0 = x' (Fin.last m) 1))
          (decide (eqNbrs x' (Fin.last m) 0 % 2 = 1)) s' b' =
        ∑ _x' ∈ StateSet m s b, transWeight s b s' b' := by
      refine Finset.sum_congr rfl fun x' hx' => ?_
      simp only [StateSet, mem_filter, mem_univ, true_and] at hx'
      rw [hx'.2.1, hx'.2.2]
    rw [this, Finset.sum_const, smul_eq_mul, mul_comm]; rfl
  have hd1 : Disjoint (StateSet m true true) (StateSet m true false) :=
    hdisj true true true false (by decide)
  have hd2 : Disjoint (StateSet m true true ∪ StateSet m true false) (StateSet m false true) :=
    Finset.disjoint_union_left.mpr ⟨hdisj true true false true (by decide),
      hdisj true false false true (by decide)⟩
  have hd3 : Disjoint (StateSet m true true ∪ StateSet m true false ∪ StateSet m false true)
      (StateSet m false false) :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
      ⟨hdisj true true false false (by decide), hdisj true false false false (by decide)⟩,
      hdisj false true false false (by decide)⟩
  rw [hpart, Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_union hd1,
      hconst, hconst, hconst, hconst]

private lemma dp_A0 : dp 0 true true = 3 := by rw [dp_zero]; decide
private lemma dp_B0 : dp 0 true false = 0 := by rw [dp_zero]; decide
private lemma dp_C0 : dp 0 false false = 6 := by rw [dp_zero]; decide
private lemma dp_D0 : dp 0 false true = 0 := by rw [dp_zero]; decide

private lemma dp_A_succ (m : ℕ) : dp (m + 1) true true = 2 * dp m true false + dp m false false := by
  rw [dp_succ]; simp [transWeight]

private lemma dp_B_succ (m : ℕ) : dp (m + 1) true false = dp m true true := by
  rw [dp_succ]; simp [transWeight]

private lemma dp_C_succ (m : ℕ) :
    dp (m + 1) false false = 2 * dp m true false + 3 * dp m false false := by
  rw [dp_succ]; simp [transWeight]

private lemma S_eq_dp {n : ℕ} (hn : 1 ≤ n) :
    S n = dp (2 * n - 1) true false + dp (2 * n - 1) false false := by
  have hm : 2 * n - 1 + 1 = 2 * n := by omega
  unfold S dp
  rw [← Finset.card_union_of_disjoint]
  · refine Finset.card_bij (fun x _ i => x (i.cast hm)) ?_ ?_ ?_
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx
      simp only [StateSet, mem_union, mem_filter, mem_univ, true_and]
      have hgp : GoodPrefix (fun i : Fin (2 * n - 1 + 1) => x (i.cast hm)) := by
        intro i j
        rw [eqNbrs_cast hm x i.castSucc j]
        exact hx (i.castSucc.cast hm) j
      have hlast : eqNbrs (fun i : Fin (2 * n - 1 + 1) => x (i.cast hm))
          (Fin.last (2 * n - 1)) 0 % 2 = 0 := by
        rw [eqNbrs_cast hm x (Fin.last (2 * n - 1)) 0]
        exact hx ((Fin.last (2 * n - 1)).cast hm) 0
      cases hsame : decide (x ((Fin.last (2 * n - 1)).cast hm) 0 =
          x ((Fin.last (2 * n - 1)).cast hm) 1)
      · right; refine ⟨hgp, rfl, by simp [hlast]⟩
      · left; refine ⟨hgp, rfl, by simp [hlast]⟩
    · intro x₁ _ x₂ _ heq
      refine funext fun i => funext fun j => ?_
      have := congr_fun (congr_fun heq (i.cast hm.symm)) j
      simpa using this
    · intro y hy
      simp only [StateSet, mem_union, mem_filter, mem_univ, true_and] at hy
      have hgp : GoodPrefix y := by rcases hy with ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> exact h
      have hlast0 : eqNbrs y (Fin.last (2 * n - 1)) 0 % 2 = 0 := by
        rcases hy with ⟨_, _, hb⟩ | ⟨_, _, hb⟩ <;>
        · simp only [decide_eq_false_iff_not] at hb; omega
      have hlast1 : eqNbrs y (Fin.last (2 * n - 1)) 1 % 2 = 0 := by
        rw [← lastRow_parity_eq y hgp]; exact hlast0
      refine ⟨fun i => y (i.cast hm.symm), ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and]
        intro i j
        rw [eqNbrs_cast hm.symm y i j]
        refine Fin.lastCases ?_ (fun k => hgp k j) (i.cast hm.symm)
        match j with
        | ⟨0, _⟩ => exact hlast0
        | ⟨1, _⟩ => exact hlast1
      · exact funext fun i => funext fun j => by simp
  · rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [StateSet, mem_filter, mem_univ, true_and] at h1 h2
    exact Bool.noConfusion (h1.2.1.symm.trans h2.2.1)

/-! ### Part 3: Recurrence and initial values -/

private lemma dp_invariant (k : ℕ) :
    2 * dp (2 * k + 1) true true + 2 * dp (2 * k + 1) true false = dp (2 * k + 1) false false := by
  induction k with
  | zero =>
      simp only [Nat.mul_zero, Nat.zero_add, dp_A_succ, dp_B_succ, dp_C_succ, dp_A0, dp_B0, dp_C0]
  | succ k ih =>
      obtain ⟨m, hm⟩ : ∃ m, 2 * k + 1 = m := ⟨_, rfl⟩
      rw [hm] at ih
      have h1 : 2 * (k + 1) + 1 = m + 2 := by omega
      rw [h1]
      simp only [dp_A_succ, dp_B_succ, dp_C_succ]
      omega

private lemma S_rec {n : ℕ} (hn : 1 ≤ n) :
    S (n + 2) + 16 * S n = 12 * S (n + 1) := by
  rw [S_eq_dp (by omega), S_eq_dp (by omega), S_eq_dp (by omega)]
  set k := n - 1
  have hinv_k := dp_invariant k
  have hinv_k1 := dp_invariant (k + 1)
  obtain ⟨m, hm⟩ : ∃ m, 2 * k + 1 = m := ⟨_, rfl⟩
  have h0 : 2 * n - 1 = m := by omega
  have h1 : 2 * (n + 1) - 1 = m + 2 := by omega
  have h2 : 2 * (n + 2) - 1 = m + 4 := by omega
  have hinv : 2 * dp m true true + 2 * dp m true false = dp m false false := by
    rw [← hm]; exact hinv_k
  have hinv1 : 2 * dp (m + 2) true true + 2 * dp (m + 2) true false = dp (m + 2) false false := by
    rw [show m + 2 = 2 * (k + 1) + 1 by omega]; exact hinv_k1
  rw [h0, h1, h2]
  simp only [dp_A_succ, dp_B_succ, dp_C_succ] at hinv1 ⊢
  omega

private lemma S_one : S 1 = 21 := by
  rw [S_eq_dp (by omega), show 2 * 1 - 1 = 1 from rfl]
  simp only [dp_B_succ, dp_C_succ, dp_A0, dp_B0, dp_C0]

private lemma S_two : S 2 = 216 := by
  have h1a : dp 1 true true = 6 := by rw [dp_A_succ 0, dp_B0, dp_C0]
  have h1b : dp 1 true false = 3 := by rw [dp_B_succ 0, dp_A0]
  have h1c : dp 1 false false = 18 := by rw [dp_C_succ 0, dp_B0, dp_C0]
  have h2a : dp 2 true true = 24 := by rw [dp_A_succ 1, h1b, h1c]
  have h2b : dp 2 true false = 6 := by rw [dp_B_succ 1, h1a]
  have h2c : dp 2 false false = 60 := by rw [dp_C_succ 1, h1b, h1c]
  have h3b : dp 3 true false = 24 := by rw [dp_B_succ 2, h2a]
  have h3c : dp 3 false false = 192 := by rw [dp_C_succ 2, h2b, h2c]
  rw [S_eq_dp (by omega), show 2 * 2 - 1 = 3 from rfl, h3b, h3c]

private lemma S_three : S 3 = 2256 := by
  have h := S_rec (n := 1) (by omega)
  rw [show (1 : ℕ) + 2 = 3 from rfl, show (1 : ℕ) + 1 = 2 from rfl, S_one, S_two] at h
  linarith

private lemma a_one : a 1 = 4 := by
  have h := six_mul_a_one
  rw [S_one] at h
  omega

private lemma a_two : a 2 = 36 := by
  have h := six_mul_a_eq_S (n := 2) (by omega)
  rw [S_two] at h
  omega

private lemma a_three : a 3 = 376 := by
  have h := six_mul_a_eq_S (n := 3) (by omega)
  rw [S_three] at h
  omega

private lemma a_rec {n : ℕ} (hn : 2 ≤ n) :
    a (n + 2) + 16 * a n = 12 * a (n + 1) := by
  have h0 := six_mul_a_eq_S (n := n) (by omega)
  have h1 := six_mul_a_eq_S (n := n + 1) (by omega)
  have h2 := six_mul_a_eq_S (n := n + 2) (by omega)
  have hr := S_rec (n := n) (by omega)
  omega

/-! ### Part 4: Generating function and closed form -/

private lemma coeff_mul_X_eq (F : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (F * X) = if n = 0 then 0 else PowerSeries.coeff (n - 1) F := by
  rw [PowerSeries.coeff_mul]
  cases n with
  | zero =>
      simp only [↓reduceIte]
      refine Finset.sum_eq_zero fun p hp => ?_
      simp at hp
      simp [hp, PowerSeries.coeff_X]
  | succ m =>
      rw [Finset.sum_eq_single (m, 1)]
      · simp [PowerSeries.coeff_X]
      · intro p hp hne
        simp at hp
        have hp2 : p.2 ≠ 1 := by
          intro h1
          apply hne
          exact Prod.ext (by omega) h1
        simp [PowerSeries.coeff_X, hp2]
      · intro h
        simp at h

private lemma coeff_mul_X_sq_eq (F : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (F * X ^ 2) = if n < 2 then 0 else PowerSeries.coeff (n - 2) F := by
  rw [sq, ← mul_assoc, coeff_mul_X_eq, coeff_mul_X_eq]
  cases n with
  | zero => simp
  | succ m =>
      cases m with
      | zero => simp
      | succ k => simp

private theorem gf_proof :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
      (1 - 12 * X + 16 * X ^ 2) = 4 * X * (1 - X) * (1 - 2 * X) := by
  set F : PowerSeries ℚ := PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ))
  have hrhs : (4 * X * (1 - X) * (1 - 2 * X) : PowerSeries ℚ) =
      (4 : ℚ) • X - (12 : ℚ) • X ^ 2 + (8 : ℚ) • X ^ 3 := by
    simp [Algebra.smul_def, map_ofNat]; ring
  rw [hrhs]
  ext n
  have hmul :
      PowerSeries.coeff n (F * (1 - 12 * X + 16 * X ^ 2)) =
      PowerSeries.coeff n F - 12 * PowerSeries.coeff n (F * X) +
        16 * PowerSeries.coeff n (F * X ^ 2) := by
    have : F * (1 - 12 * X + 16 * X ^ 2) =
        F - (12 : ℚ) • (F * X) + (16 : ℚ) • (F * X ^ 2) := by
      simp [Algebra.smul_def, map_ofNat]; ring
    rw [this, map_add, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [hmul, map_add, map_sub, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  simp only [PowerSeries.coeff_X, PowerSeries.coeff_X_pow, coeff_mul_X_eq, coeff_mul_X_sq_eq]
  match n with
  | 0 =>
      simp [F]
  | 1 =>
      simp [F, a_one]
  | 2 =>
      simp [F, a_one, a_two]
      norm_num
  | 3 =>
      simp [F, a_one, a_two, a_three]
      norm_num
  | k + 4 =>
      have hrec : (a (k + 4) : ℚ) + 16 * (a (k + 2) : ℚ) = 12 * (a (k + 3) : ℚ) := by
        exact_mod_cast a_rec (n := k + 2) (by omega)
      simp only [show ¬(k + 4 = 1) by omega, show ¬(k + 4 = 2) by omega,
        show ¬(k + 4 = 3) by omega, show ¬(k + 4 = 0) by omega,
        show ¬(k + 4 < 2) by omega, ite_false,
        show k + 4 - 2 = k + 2 by omega, show k + 4 - 1 = k + 3 by omega]
      simp only [F, PowerSeries.coeff_mk, show k + 4 ≠ 0 by omega,
        show k + 3 ≠ 0 by omega, show k + 2 ≠ 0 by omega, ite_false]
      linarith

private noncomputable def closedForm (n : ℕ) : ℝ :=
  ((6 - 2 * Real.sqrt 5) ^ n * (-5 + 3 * Real.sqrt 5) +
    (2 * (3 + Real.sqrt 5)) ^ n * (5 + 3 * Real.sqrt 5)) / (16 * Real.sqrt 5)

private lemma closedForm_rec (n : ℕ) :
    closedForm (n + 2) = 12 * closedForm (n + 1) - 16 * closedForm n := by
  unfold closedForm
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h1 : (6 - 2 * Real.sqrt 5) ^ 2 = 12 * (6 - 2 * Real.sqrt 5) - 16 := by
    nlinarith
  have h2 : (2 * (3 + Real.sqrt 5)) ^ 2 = 12 * (2 * (3 + Real.sqrt 5)) - 16 := by
    nlinarith
  have hp1 : (6 - 2 * Real.sqrt 5) ^ (n + 2) =
      12 * (6 - 2 * Real.sqrt 5) ^ (n + 1) - 16 * (6 - 2 * Real.sqrt 5) ^ n := by
    rw [pow_add, h1, pow_succ]; ring
  have hp2 : (2 * (3 + Real.sqrt 5)) ^ (n + 2) =
      12 * (2 * (3 + Real.sqrt 5)) ^ (n + 1) - 16 * (2 * (3 + Real.sqrt 5)) ^ n := by
    rw [pow_add, h2, pow_succ]; ring
  rw [hp1, hp2]
  ring

private lemma closedForm_two : closedForm 2 = 36 := by
  unfold closedForm
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 5 ≠ 0 := by positivity
  field_simp
  nlinarith

private lemma closedForm_three : closedForm 3 = 376 := by
  unfold closedForm
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 5 ≠ 0 := by positivity
  field_simp
  ring_nf
  rw [show Real.sqrt 5 ^ 3 = Real.sqrt 5 ^ 2 * Real.sqrt 5 by ring, h5]
  ring

private theorem closedForm_proof : ∀ n : ℕ, 1 < n → (a n : ℝ) = closedForm n := by
  have haux : ∀ k : ℕ, (a (k + 2) : ℝ) = closedForm (k + 2) ∧
      (a (k + 3) : ℝ) = closedForm (k + 3) := by
    intro k
    induction k with
    | zero =>
        exact ⟨by rw [a_two, closedForm_two]; norm_num,
               by rw [a_three, closedForm_three]; norm_num⟩
    | succ k ih =>
        refine ⟨ih.2, ?_⟩
        have hrec : (a (k + 4) : ℝ) + 16 * (a (k + 2) : ℝ) = 12 * (a (k + 3) : ℝ) := by
          exact_mod_cast a_rec (n := k + 2) (by omega)
        have hcf := closedForm_rec (k + 2)
        rw [show k + 1 + 3 = k + 4 by omega]
        linarith [ih.1, ih.2]
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  exact (haux k).1

end OMA.P_oeis_a198638

open OMA.P_oeis_a198638 in
theorem OMA.solution : type_of% @OMA.S_oeis_a198638.main :=
  ⟨gf_proof, closedForm_proof⟩
