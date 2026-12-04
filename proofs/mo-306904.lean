import OMAStatements.S_mo_306904

namespace OMA.X_mo_306904
open Equiv Equiv.Perm OMA.S_mo_306904

theorem gen {α : Type*} (π : Perm α) (R : α → α → Prop) (hR : Equivalence R)
    (h : ∀ z, R z (π z)) {a b : α} (hab : π.SameCycle a b) : R a b := by
  obtain ⟨i, rfl⟩ := hab
  refine Int.induction_on i ?_ ?_ ?_
  · simpa using hR.refl a
  · intro k ih
    have e : (π ^ ((k : ℤ) + 1)) a = π ((π ^ (k : ℤ)) a) := by
      rw [add_comm, zpow_add, zpow_one, Perm.mul_apply]
    rw [e]; exact hR.trans ih (h _)
  · intro k ih
    have e : (π ^ (-(k : ℤ) - 1)) a = π⁻¹ ((π ^ (-(k : ℤ))) a) := by
      rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Perm.mul_apply]
    rw [e]
    have := h (π⁻¹ ((π ^ (-(k : ℤ))) a))
    rw [show π (π⁻¹ ((π ^ (-(k : ℤ))) a)) = (π ^ (-(k : ℤ))) a by simp] at this
    exact hR.trans ih (hR.symm this)

theorem sc_equiv {α : Type*} (σ : Perm α) {β : Type*} (f : β → α) :
    Equivalence (fun u v => σ.SameCycle (f u) (f v)) :=
  ⟨fun _ => SameCycle.refl _ _, fun h => h.symm, fun h1 h2 => h1.trans h2⟩

theorem fixed_sc {α : Type*} (σ : Perm α) (x w : α) (hx : σ x = x) (h : σ.SameCycle x w) :
    w = x := by
  obtain ⟨i, rfl⟩ := h
  exact zpow_apply_eq_self_of_apply_eq_self hx i

section swapping
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem sc_swap (σ : Perm α) (x y : α) (hx : σ x = x) (hxy : y ≠ x) (u v : α) :
    (swap x y * σ).SameCycle u v ↔
      σ.SameCycle (if u = x then y else u) (if v = x then y else v) := by
  set τ := swap x y * σ
  set f : α → α := fun u => if u = x then y else u with hf
  set r := σ.symm y
  have hr : σ r = y := σ.apply_symm_apply y
  have hrx : r ≠ x := by
    intro h; rw [h, hx] at hr; exact hxy hr.symm
  have tx : τ x = y := by simp [τ, hx]
  have tr : τ r = x := by simp [τ, hr]
  have tz : ∀ z, z ≠ x → z ≠ r → τ z = σ z := by
    intro z hz1 hz2
    simp only [τ, Perm.mul_apply]
    apply swap_apply_of_ne_of_ne
    · intro h; rw [← hx] at h; exact hz1 (σ.injective h)
    · intro h; apply hz2; simp only [r, ← h, Equiv.symm_apply_apply]
  have fx : f x = y := by simp [f]
  have fne : ∀ z, z ≠ x → f z = z := by intro z hz; simp [f, hz]
  have fy : f y = y := fne y hxy
  have fnx : ∀ z, f z ≠ x := by
    intro z; by_cases hz : z = x
    · rw [hz, fx]; exact hxy
    · rw [fne z hz]; exact hz
  have sne : ∀ z, z ≠ x → σ z ≠ x := by
    intro z hz h; rw [← hx] at h; exact hz (σ.injective h)
  constructor
  · intro h
    refine gen τ (fun u v => σ.SameCycle (f u) (f v)) (sc_equiv σ f) ?_ h
    intro z
    by_cases hz : z = x
    · rw [hz]; show σ.SameCycle (f x) (f (τ x)); rw [tx, fx, fy]
    · by_cases hzr : z = r
      · rw [hzr]; show σ.SameCycle (f r) (f (τ r)); rw [tr, fx, fne r hrx, ← hr]
        exact sameCycle_apply_right.mpr (SameCycle.refl _ _)
      · show σ.SameCycle (f z) (f (τ z))
        rw [tz z hz hzr, fne z hz, fne _ (sne z hz)]
        exact sameCycle_apply_right.mpr (SameCycle.refl _ _)
  · intro h
    have hu : ∀ u, τ.SameCycle u (f u) := by
      intro u
      by_cases hu : u = x
      · rw [hu, fx, ← tx]; exact sameCycle_apply_right.mpr (SameCycle.refl _ _)
      · rw [fne u hu]
    have key : τ.SameCycle (f (f u)) (f (f v)) := by
      refine gen σ (fun a b => τ.SameCycle (f a) (f b)) (sc_equiv τ f) ?_ h
      intro z
      show τ.SameCycle (f z) (f (σ z))
      by_cases hz : z = x
      · rw [hz, hx]
      · rw [fne z hz, fne _ (sne z hz)]
        by_cases hzr : z = r
        · rw [hzr, hr, ← tx, ← tr]
          exact sameCycle_apply_right.mpr (sameCycle_apply_right.mpr (SameCycle.refl _ _))
        · rw [← tz z hz hzr]; exact sameCycle_apply_right.mpr (SameCycle.refl _ _)
    have ff : ∀ w, f (f w) = f w := fun w => fne _ (fnx w)
    rw [ff, ff] at key
    exact (hu u).trans (key.trans (hu v).symm)

theorem card_swap (σ : Perm α) (x y : α) (hx : σ x = x) (hxy : y ≠ x) :
    Nat.card (Quotient (SameCycle.setoid (swap x y * σ))) + 1 =
      Nat.card (Quotient (SameCycle.setoid σ)) := by
  set f : α → α := fun u => if u = x then y else u with hf
  have fx : f x = y := by simp [f]
  have fne : ∀ z, z ≠ x → f z = z := by intro z hz; simp [f, hz]
  have fnx : ∀ z, f z ≠ x := by
    intro z; by_cases hz : z = x
    · rw [hz, fx]; exact hxy
    · rw [fne z hz]; exact hz
  let g : Quotient (SameCycle.setoid (swap x y * σ)) → Quotient (SameCycle.setoid σ) :=
    Quotient.lift (fun u => Quotient.mk (SameCycle.setoid σ) (f u))
      (fun a b h => Quotient.sound ((sc_swap σ x y hx hxy a b).mp h))
  let G : Option (Quotient (SameCycle.setoid (swap x y * σ))) → Quotient (SameCycle.setoid σ) :=
    fun o => o.elim (Quotient.mk _ x) g
  have hG : Function.Bijective G := by
    constructor
    · rintro (_ | q) (_ | q')
      · intro; rfl
      · induction q' using Quotient.inductionOn with
        | h v =>
          intro h
          have := Quotient.exact h
          exact absurd (fixed_sc σ x (f v) hx this) (fnx v)
      · induction q using Quotient.inductionOn with
        | h v =>
          intro h
          have := Quotient.exact h
          exact absurd (fixed_sc σ x (f v) hx this.symm) (fnx v)
      · induction q using Quotient.inductionOn with
        | h u =>
        induction q' using Quotient.inductionOn with
        | h v =>
          intro h
          have := Quotient.exact h
          exact congrArg some (Quotient.sound ((sc_swap σ x y hx hxy u v).mpr this))
    · intro q
      induction q using Quotient.inductionOn with
      | h w =>
        by_cases hw : w = x
        · exact ⟨none, by rw [hw]; rfl⟩
        · refine ⟨some (Quotient.mk _ w), ?_⟩
          show Quotient.mk _ (f w) = _
          rw [fne w hw]
  rw [← Nat.card_eq_of_bijective G hG, Finite.card_option]

end swapping

/-- The lift of a permutation of Fin m fixing 0. -/
def lift {m : ℕ} (e : Perm (Fin m)) : Perm (Fin (m + 1)) := decomposeFin.symm (0, e)

theorem lift_zero {m : ℕ} (e : Perm (Fin m)) : lift e 0 = 0 := by
  simp [lift, decomposeFin_symm_apply_zero]

theorem lift_succ {m : ℕ} (e : Perm (Fin m)) (i : Fin m) : lift e i.succ = (e i).succ := by
  simp [lift, decomposeFin_symm_apply_succ]

theorem decomp {m : ℕ} (p : Fin (m + 1)) (e : Perm (Fin m)) :
    decomposeFin.symm (p, e) = swap 0 p * lift e := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [decomposeFin_symm_apply_zero, Perm.mul_apply, lift_zero]
  · simp [decomposeFin_symm_apply_succ, Perm.mul_apply, lift_succ]

theorem sc_lift {m : ℕ} (e : Perm (Fin m)) (a b : Fin m) :
    (lift e).SameCycle a.succ b.succ ↔ e.SameCycle a b := by
  constructor
  · intro h
    let R : Fin (m + 1) → Fin (m + 1) → Prop := fun u v =>
      (u = 0 ↔ v = 0) ∧ ∀ a b, u = Fin.succ a → v = Fin.succ b → e.SameCycle a b
    have hR : Equivalence R := by
      refine ⟨fun u => ⟨Iff.rfl, fun a b ha hb => ?_⟩, fun h => ⟨h.1.symm, fun a b ha hb => (h.2 b a hb ha).symm⟩, ?_⟩
      · rw [ha] at hb; rw [Fin.succ_inj.mp hb]
      · intro u v w h1 h2
        refine ⟨h1.1.trans h2.1, fun a c ha hc => ?_⟩
        have hv : v ≠ 0 := fun hv => Fin.succ_ne_zero a (ha ▸ h1.1.mpr hv)
        obtain ⟨b, rfl⟩ := Fin.exists_succ_eq.mpr hv
        exact (h1.2 a b ha rfl).trans (h2.2 b c rfl hc)
    have := gen (lift e) R hR ?_ h
    · exact this.2 a b rfl rfl
    · intro z
      refine Fin.cases ?_ (fun c => ?_) z
      · rw [lift_zero]; exact hR.refl 0
      · rw [lift_succ]
        refine ⟨⟨fun h => absurd h (Fin.succ_ne_zero _), fun h => absurd h (Fin.succ_ne_zero _)⟩, ?_⟩
        intro a b ha hb
        rw [← Fin.succ_inj.mp ha, ← Fin.succ_inj.mp hb]
        exact sameCycle_apply_right.mpr (SameCycle.refl _ _)
  · intro h
    refine gen e (fun a b => (lift e).SameCycle a.succ b.succ) (sc_equiv (lift e) Fin.succ) ?_ h
    intro z
    show (lift e).SameCycle z.succ (e z).succ
    rw [← lift_succ]
    exact sameCycle_apply_right.mpr (SameCycle.refl _ _)

theorem card_lift {m : ℕ} (e : Perm (Fin m)) :
    Nat.card (Quotient (SameCycle.setoid (lift e))) =
      Nat.card (Quotient (SameCycle.setoid e)) + 1 := by
  let g : Quotient (SameCycle.setoid e) → Quotient (SameCycle.setoid (lift e)) :=
    Quotient.lift (fun u => Quotient.mk (SameCycle.setoid (lift e)) u.succ)
      (fun a b h => Quotient.sound ((sc_lift e a b).mpr h))
  let G : Option (Quotient (SameCycle.setoid e)) → Quotient (SameCycle.setoid (lift e)) :=
    fun o => o.elim (Quotient.mk _ 0) g
  have hG : Function.Bijective G := by
    constructor
    · rintro (_ | q) (_ | q')
      · intro; rfl
      · induction q' using Quotient.inductionOn with
        | h v =>
          intro h
          have := Quotient.exact h
          exact absurd (fixed_sc (lift e) 0 v.succ (lift_zero e) this) (Fin.succ_ne_zero _)
      · induction q using Quotient.inductionOn with
        | h v =>
          intro h
          have := Quotient.exact h
          exact absurd (fixed_sc (lift e) 0 v.succ (lift_zero e) this.symm) (Fin.succ_ne_zero _)
      · induction q using Quotient.inductionOn with
        | h u =>
        induction q' using Quotient.inductionOn with
        | h v =>
          intro h
          have := Quotient.exact h
          exact congrArg some (Quotient.sound ((sc_lift e u v).mp this))
    · intro q
      induction q using Quotient.inductionOn with
      | h w =>
        refine Fin.cases ⟨none, rfl⟩ (fun c => ⟨some (Quotient.mk _ c), rfl⟩) w
  rw [← Nat.card_eq_of_bijective G hG, Finite.card_option]

theorem cyc_sum (z : ℝ) : ∀ m : ℕ,
    ∑ σ : Perm (Fin m), z ^ Nat.card (Quotient (SameCycle.setoid σ)) = ∏ i : Fin m, (z + i.val)
  | 0 => by
    rw [Fintype.sum_unique]
    simp
  | m + 1 => by
    rw [← (decomposeFin.symm).sum_comp, Fintype.sum_prod_type_right]
    have inner : ∀ e : Perm (Fin m),
        ∑ p : Fin (m + 1), z ^ Nat.card (Quotient (SameCycle.setoid (decomposeFin.symm (p, e)))) =
          (z + m) * z ^ Nat.card (Quotient (SameCycle.setoid e)) := by
      intro e
      rw [Fin.sum_univ_succ, decomp, swap_self, Equiv.Perm.refl_mul, card_lift]
      have hs : ∀ i : Fin m, Nat.card (Quotient (SameCycle.setoid (decomposeFin.symm (i.succ, e)))) =
          Nat.card (Quotient (SameCycle.setoid e)) := by
        intro i
        have := card_swap (lift e) 0 i.succ (lift_zero e) (Fin.succ_ne_zero i)
        rw [card_lift] at this
        rw [decomp]; omega
      simp only [hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_succ]
      ring
    simp only [inner]
    rw [← Finset.mul_sum, cyc_sum z m, Fin.prod_univ_castSucc]
    simp only [Fin.coe_castSucc, Fin.val_last]
    ring

theorem merged_card {m : ℕ} (a : Fin m → ℕ) (σ : Perm (Fin m)) :
    (mergedParts a σ).card = Nat.card (Cycles σ) := by
  simp only [mergedParts, Multiset.card_map, Finset.card_val, Finset.card_univ]
  exact Fintype.card_eq_nat_card

theorem merged_sum {m : ℕ} (a : Fin m → ℕ) (σ : Perm (Fin m)) :
    (mergedParts a σ).sum = ∑ i, a i := by
  classical
  simp only [mergedParts, Finset.sum_map_val]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_ite_eq]
  simp

theorem merged_pos {m : ℕ} (a : Fin m → ℕ) (ha : ∀ i, 0 < a i) (σ : Perm (Fin m)) :
    ∀ x ∈ mergedParts a σ, 0 < x := by
  classical
  intro x hx
  simp only [mergedParts, Multiset.mem_map] at hx
  obtain ⟨c, _, rfl⟩ := hx
  obtain ⟨i0, rfl⟩ := Quotient.exists_rep c
  refine lt_of_lt_of_le (ha i0) ?_
  have := Finset.single_le_sum (f := fun i => if Quotient.mk (Equiv.Perm.SameCycle.setoid σ) i =
      Quotient.mk (Equiv.Perm.SameCycle.setoid σ) i0 then a i else 0)
    (fun i _ => Nat.zero_le _) (Finset.mem_univ i0)
  simp only [if_true] at this
  convert this using 1

theorem final : ∀ (m : ℕ) (a : Fin m → ℕ), (∀ i, 0 < a i) → ∀ (z : ℝ), 0 < z →
    (∑ b : Nat.Partition (∑ i, a i), |coefficient a b.parts| * z ^ b.parts.card) =
      (∏ i : Fin m, (z + i.val)) / labelingFactor a := by
  intro m a ha z _
  classical
  have hLF : (0:ℝ) < (labelingFactor a : ℝ) := by
    unfold labelingFactor
    exact_mod_cast Finset.prod_pos (fun j _ => Nat.factorial_pos _)
  let P : Perm (Fin m) → Nat.Partition (∑ i, a i) := fun σ =>
    ⟨mergedParts a σ, fun hx => merged_pos a ha σ _ hx, merged_sum a σ⟩
  have hPe : ∀ σ (b : Nat.Partition (∑ i, a i)), mergedParts a σ = b.parts ↔ P σ = b :=
    fun σ b => ⟨fun h => Nat.Partition.ext h, fun h => by rw [← h]⟩
  have hcoef : ∀ b : Nat.Partition (∑ i, a i), |coefficient a b.parts| =
      (∑ σ : Perm (Fin m), if P σ = b then (1:ℝ) else 0) / labelingFactor a := by
    intro b
    unfold coefficient
    have e : (∑ σ : Perm (Fin m), if mergedParts a σ = b.parts then
        (-1:ℝ) ^ (m - Nat.card (Cycles σ)) else 0) =
        (-1:ℝ) ^ (m - b.parts.card) * ∑ σ : Perm (Fin m), if P σ = b then (1:ℝ) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun σ _ => ?_)
      by_cases h : P σ = b
      · rw [if_pos ((hPe σ b).mpr h), if_pos h, ← merged_card a σ, (hPe σ b).mpr h, mul_one]
      · rw [if_neg (fun h' => h ((hPe σ b).mp h')), if_neg h, mul_zero]
    rw [e, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast,
      abs_of_nonneg (Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num))]
  calc (∑ b : Nat.Partition (∑ i, a i), |coefficient a b.parts| * z ^ b.parts.card)
      = (∑ b : Nat.Partition (∑ i, a i), ∑ σ : Perm (Fin m),
          if P σ = b then z ^ Nat.card (Cycles σ) else 0) / labelingFactor a := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl (fun b _ => ?_)
        rw [hcoef, div_mul_eq_mul_div, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl (fun σ _ => ?_)
        by_cases h : P σ = b
        · rw [if_pos h, if_pos h, one_mul, ← merged_card a σ, (hPe σ b).mpr h]
        · rw [if_neg h, if_neg h, zero_mul]
    _ = (∑ σ : Perm (Fin m), z ^ Nat.card (Cycles σ)) / labelingFactor a := by
        rw [Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl (fun σ _ => ?_)
        rw [Finset.sum_ite_eq]
        simp
    _ = (∏ i : Fin m, (z + i.val)) / labelingFactor a := by
        rw [cyc_sum z m]

end OMA.X_mo_306904

theorem OMA.solution : type_of% @OMA.S_mo_306904.main := OMA.X_mo_306904.final
