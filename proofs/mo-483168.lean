import OMAStatements.S_mo_483168

open scoped BigOperators
open OMA.S_mo_483168

private def coord (a : Fin 3) : ℤ := (a.val : ℤ) - 1

private abbrev Vec (k : ℕ) (t : ℤ) := {v : Fin k → Fin 3 // ∑ i, coord (v i) ^ 2 = t}

noncomputable local instance (k : ℕ) (t : ℤ) : Fintype (Vec k t) := Fintype.ofFinite _

private def ct : ℕ → ℤ → ℕ
  | 0, t => if t = 0 then 1 else 0
  | k + 1, t => ct k t + 2 * ct k (t - 1)

private theorem cardVec (k : ℕ) (t : ℤ) : Fintype.card (Vec k t) = ct k t := by
  classical
  induction k generalizing t with
  | zero =>
    rw [ct]
    split_ifs with ht
    · subst t
      let e : Vec 0 0 ≃ Unit :=
        { toFun := fun _ => ()
          invFun := fun _ => ⟨Fin.elim0, by simp⟩
          left_inv := fun x => Subtype.ext (funext fun i => Fin.elim0 i)
          right_inv := fun x => by cases x; rfl }
      rw [Fintype.card_congr e]
      decide +kernel
    · let : IsEmpty (Vec 0 t) := ⟨fun v => ht (by simpa using v.property.symm)⟩
      exact Fintype.card_eq_zero
  | succ k ih =>
    let e : Vec (k+1) t ≃ Σ a : Fin 3, Vec k (t - coord a ^ 2) :=
      { toFun := fun v => ⟨v.val 0, ⟨fun i => v.val i.succ, by
          have hv := v.property
          rw [Fin.sum_univ_succ] at hv
          dsimp at *
          omega⟩⟩
        invFun := fun v => ⟨Fin.cons v.1 v.2.val, by
          rw [Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ, v.2.property]
          omega⟩
        left_inv := fun v => Subtype.ext (funext fun i => by
          refine Fin.cases ?_ (fun j => ?_) i <;> simp)
        right_inv := fun ⟨a, v⟩ => by simp; exact heq_of_eq (Subtype.ext rfl) }
    rw [Fintype.card_congr e, Fintype.card_sigma, ct]
    simp only [ih, Fin.sum_univ_three]
    have hc0 : coord 0 ^ 2 = (1 : ℤ) := by decide +kernel
    have hc1 : coord 1 ^ 2 = (0 : ℤ) := by decide +kernel
    have hc2 : coord 2 ^ 2 = (1 : ℤ) := by decide +kernel
    rw [hc0, hc1, hc2, sub_zero]
    omega

private theorem card_r (k n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 3) : r k n = ct k n := by
  classical
  unfold r
  let X := ((Fintype.piFinset fun _ : Fin k => Finset.Icc (-(n : ℤ)) n).filter
    fun v => ∑ i, v i ^ 2 = (n : ℤ))
  change X.card = _
  have hbound (v : ↥X) (i : Fin k) : -1 ≤ v.val i ∧ v.val i ≤ 1 := by
    have heq := (Finset.mem_filter.mp v.property).2
    have hle : v.val i ^ 2 ≤ (n : ℤ) := by
      rw [← heq]
      exact Finset.single_le_sum (fun j _ => sq_nonneg (v.val j)) (Finset.mem_univ i)
    have hl : -(3 : ℤ) ≤ v.val i := by
      by_contra! h
      have hs := sq_nonneg (v.val i + 3)
      nlinarith
    have hu : v.val i ≤ (3 : ℤ) := by
      by_contra! h
      have hs := sq_nonneg (v.val i - 3)
      nlinarith
    have h3 : (n : ℤ) ≤ 3 := by exact_mod_cast hn'
    interval_cases h : v.val i <;> norm_num at hle ⊢ <;> omega
  have hcoord (a : Fin 3) : -1 ≤ coord a ∧ coord a ≤ 1 := by
    have ha := a.isLt
    unfold coord
    omega
  let enc (v : ↥X) (i : Fin k) : Fin 3 := ⟨(v.val i + 1).toNat, by have := hbound v i; omega⟩
  have henc (v : ↥X) (i : Fin k) : coord (enc v i) = v.val i := by
    have := hbound v i
    change (((v.val i + 1).toNat : ℕ) : ℤ) - 1 = v.val i
    omega
  let dec (v : Vec k n) : ↥X := ⟨fun i => coord (v.val i), by
    apply Finset.mem_filter.mpr
    refine ⟨Fintype.mem_piFinset.mpr (fun i => Finset.mem_Icc.mpr ?_), v.property⟩
    have := hcoord (v.val i)
    omega⟩
  let e : ↥X ≃ Vec k n :=
    { toFun := fun v => ⟨enc v, by
        simp only [henc]
        exact (Finset.mem_filter.mp v.property).2⟩
      invFun := dec
      left_inv := fun v => Subtype.ext (funext (henc v))
      right_inv := fun v => Subtype.ext (funext fun i => by
        change enc (dec v) i = v.val i
        have hh := henc (dec v) i
        change coord (enc (dec v) i) = coord (v.val i) at hh
        apply Fin.ext
        unfold coord at hh
        omega) }
  simpa only [Fintype.card_coe] using (Fintype.card_congr e).trans (cardVec k n)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_483168.main := by
  intro h
  have h3 := h 3 (by decide) 3 (by decide)
  change (3 : ℤ) ∣ ∑ d ∈ (3 : ℕ).divisors, (ArithmeticFunction.moebius d : ℤ) *
    (r 12 (3 / d) : ℤ) at h3
  have hdiv : (3 : ℕ).divisors = {1, 3} := by decide +kernel
  rw [hdiv, Finset.sum_insert (by decide : (1 : ℕ) ∉ ({3} : Finset ℕ)), Finset.sum_singleton] at h3
  have h1 : ArithmeticFunction.moebius 1 = 1 := by simp
  have hμ3 := ArithmeticFunction.moebius_apply_prime (show Nat.Prime 3 by decide +kernel)
  rw [h1, hμ3] at h3
  have h31 : r 12 1 = 24 := (card_r 12 1 (by decide) (by decide)).trans (by decide +kernel)
  have h33 : r 12 3 = 1760 := (card_r 12 3 (by decide) (by decide)).trans (by decide +kernel)
  change (3 : ℤ) ∣ 1 * (r 12 3 : ℤ) + (-1) * (r 12 1 : ℤ) at h3
  rw [h31, h33] at h3
  exact (by decide +kernel : ¬ (3 : ℤ) ∣ 1736) h3
