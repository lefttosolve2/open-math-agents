import OMAStatements.S_mo_334883

namespace OMA.S_mo_334883

private def singlePlacement (m : ℕ) : Placement 0 m ≃ Fin m where
  toFun f := f.val 0
  invFun a := ⟨fun _ => a, by
    intro i j hij
    have hi := i.isLt
    have hj := j.isLt
    omega⟩
  left_inv f := by
    apply Subtype.ext
    funext i
    have hi : i = 0 := by
      apply Fin.ext
      have hlt := i.isLt
      simp only [Fin.val_zero]
      omega
    change f.val 0 = f.val i
    rw [hi]
  right_inv _ := rfl

private def placementTail {t m : ℕ} (f : Placement (t + 1) m) : Placement t m :=
  ⟨Fin.tail f.val, fun i j hij => f.property i.succ j.succ (by
    simp only [Fin.val_succ]
    omega)⟩

private def placementCons {t m : ℕ} (f : Placement t m) (a : Fin m)
    (ha : a ≠ f.val 0) : Placement (t + 1) m :=
  ⟨Fin.cons a f.val, by
    intro i j hij
    refine Fin.cases ?_ (fun k => ?_) i hij
    · intro h
      have hj : j = Fin.succ (0 : Fin (t + 1)) := Fin.ext h
      subst j
      simpa only [Fin.cons_zero, Fin.cons_succ] using ha
    · intro h
      refine Fin.cases ?_ (fun l => ?_) j h
      · simp only [Fin.val_zero, Fin.val_succ]
        omega
      · intro hkl
        simp only [Fin.val_succ] at hkl
        simpa only [Fin.cons_succ] using f.property k l (by omega)⟩

private def placementStep (t m : ℕ) :
    Placement (t + 1) (m + 1) ≃ Placement t (m + 1) × Fin m where
  toFun f :=
    ⟨placementTail f, (finSuccAboveEquiv ((placementTail f).val 0)).symm
      ⟨f.val 0, f.property 0 (Fin.succ (0 : Fin (t + 1))) rfl⟩⟩
  invFun p := placementCons p.1
    ((finSuccAboveEquiv (p.1.val 0) p.2).val)
    ((finSuccAboveEquiv (p.1.val 0) p.2).property)
  left_inv f := by
    apply Subtype.ext
    change Fin.cons
      (((finSuccAboveEquiv ((placementTail f).val 0))
        ((finSuccAboveEquiv ((placementTail f).val 0)).symm _)).val)
      (Fin.tail f.val) = f.val
    rw [Equiv.apply_symm_apply]
    exact Fin.cons_self_tail f.val
  right_inv p := by
    rcases p with ⟨f, k⟩
    let a := finSuccAboveEquiv (f.val 0) k
    let p := placementCons f a.val a.property
    have ht : placementTail p = f := by
      apply Subtype.ext
      exact Fin.tail_cons (n := t + 1) (α := fun _ => Fin (m + 1)) a.val f.val
    have hp : (placementTail p).val 0 = f.val 0 :=
      congrArg (fun g : Placement t (m + 1) => g.val 0) ht
    have hhead : p.val 0 = a.val :=
      Fin.cons_zero (n := t + 1) (α := fun _ => Fin (m + 1)) a.val f.val
    apply Prod.ext
    · exact ht
    · change (finSuccAboveEquiv ((placementTail p).val 0)).symm
        ⟨p.val 0, p.property 0 (Fin.succ (0 : Fin (t + 1))) rfl⟩ = k
      apply (finSuccAboveEquiv ((placementTail p).val 0)).injective
      rw [Equiv.apply_symm_apply]
      apply Subtype.ext
      change p.val 0 = (finSuccAboveEquiv ((placementTail p).val 0) k).val
      rw [hhead, hp]

private lemma countPlacements (t m : ℕ) :
    Nat.card (Placement t m) = placementCount t m := by
  cases m with
  | zero =>
    let : IsEmpty (Placement t 0) := ⟨fun f => (f.val 0).elim0⟩
    simp [placementCount]
  | succ m =>
    induction t with
    | zero =>
      rw [Nat.card_congr (singlePlacement (m + 1))]
      simp [placementCount]
    | succ t ih =>
      rw [Nat.card_congr (placementStep t m), Nat.card_prod, ih]
      simp [placementCount, pow_succ, mul_assoc]

private lemma weightedSum_by_profile {t ℓ m : ℕ} (a : Fin m → ℤ) (f : Placement t m) :
    weightedSum ℓ a f = ∑ j : Fin m, profile ℓ f j * a j := by
  classical
  unfold weightedSum profile
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m)))]
  simp

private lemma profile_injective_of_ruler {t ℓ m : ℕ} {a : Fin m → ℤ}
    (ha : IsRuler (t := t) ℓ a) : Function.Injective (profile (t := t) (m := m) ℓ) := by
  intro f g h
  apply ha.2
  rw [weightedSum_by_profile, weightedSum_by_profile, h]

private def widenPlacement {t m q : ℕ} (h : m ≤ q) (f : Placement t m) : Placement t q :=
  ⟨fun i => Fin.castLE h (f.val i),
    fun i j hij => (Fin.castLE_injective h).ne (f.property i j hij)⟩

private lemma restrict_ruler {t ℓ m q : ℕ} (h : m ≤ q) {a : Fin q → ℤ}
    (ha : IsRuler (t := t) ℓ a) : IsRuler (t := t) ℓ (fun i => a (Fin.castLE h i)) := by
  refine ⟨fun i j hij => ha.1 (show Fin.castLE h i ≤ Fin.castLE h j from hij), ?_⟩
  intro f g eq
  have hw : widenPlacement h f = widenPlacement h g := ha.2 eq
  apply Subtype.ext
  funext i
  exact Fin.castLE_injective h (congrArg (fun p : Placement t q => p.val i) hw)

private lemma profile_abs_bound {t ℓ m : ℕ} (f : Placement t m) (j : Fin m) :
    |profile ℓ f j| ≤ ((∑ i : Fin (t + 1), (weight t ℓ i).natAbs : ℕ) : ℤ) := by
  unfold profile
  calc
    _ ≤ ∑ i : Fin (t + 1), |if f.val i = j then weight t ℓ i else 0| :=
      Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ i : Fin (t + 1), ((weight t ℓ i).natAbs : ℤ) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases h : f.val i = j <;> simp [h]
    _ = _ := by push_cast; rfl

private lemma signed_digits_zero {B : ℤ} (hB : 0 < B) {n : ℕ} (c : Fin n → ℤ)
    (hc : ∀ j, |c j| < B) (hz : ∑ j : Fin n, c j * B ^ j.val = 0) :
    ∀ j, c j = 0 := by
  induction n with
  | zero => exact fun j => j.elim0
  | succ n ih =>
    rw [Fin.sum_univ_succ] at hz
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ] at hz
    have hs : (∑ i : Fin n, c i.succ * B ^ (i.val + 1)) =
        B * ∑ i : Fin n, c i.succ * B ^ i.val := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_succ]
      ring
    rw [hs] at hz
    -- The first digit is a multiple of the base within one base unit of zero.
    have hzero : c 0 = 0 := Int.eq_zero_of_abs_lt_dvd
      ⟨-(∑ i : Fin n, c i.succ * B ^ i.val), by linarith only [hz]⟩ (hc 0)
    have htail : (∑ i : Fin n, c i.succ * B ^ i.val) = 0 := by
      apply (mul_eq_zero.mp ?_).resolve_left hB.ne'
      simpa only [hzero, zero_add] using hz
    exact Fin.cases hzero (ih (fun i => c i.succ) (fun i => hc i.succ) htail)

private lemma base_one_le (t ℓ : ℕ) : 1 ≤ separatingBase t ℓ := by
  unfold separatingBase
  omega

private lemma powers_ruler {t ℓ m : ℕ}
    (hp : Function.Injective (profile (t := t) (m := m) ℓ)) :
    IsRuler (t := t) ℓ (fun j : Fin m => (separatingBase t ℓ : ℤ) ^ j.val) := by
  have hB : (1 : ℤ) ≤ (separatingBase t ℓ : ℤ) := by exact_mod_cast base_one_le t ℓ
  refine ⟨fun i j hij => pow_right_mono₀ hB (show i.val ≤ j.val from hij), ?_⟩
  intro f g h
  rw [weightedSum_by_profile, weightedSum_by_profile] at h
  apply hp
  funext j
  apply sub_eq_zero.mp
  refine signed_digits_zero (zero_lt_one.trans_le hB) (fun k => profile ℓ f k - profile ℓ g k) ?_ ?_ j
  · intro k
    obtain ⟨hf₁, hf₂⟩ := abs_le.mp (profile_abs_bound (ℓ := ℓ) f k)
    obtain ⟨hg₁, hg₂⟩ := abs_le.mp (profile_abs_bound (ℓ := ℓ) g k)
    simp only [separatingBase, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · simp only [sub_mul, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr h

private lemma translate_into_span {t ℓ m s : ℕ} {a : Fin m → ℤ} {c : ℤ}
    (ha : IsRuler (t := t) ℓ a) (hmin : ∀ i, c ≤ a i) (hmax : ∀ i, a i - c ≤ (s : ℤ)) :
    HasRulerInSpan t ℓ m s := by
  have hval (i : Fin m) : ((a i - c).toNat : ℤ) = a i - c :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (hmin i))
  let marks (i : Fin m) : Fin (s + 1) := ⟨(a i - c).toNat, by
    have := hmax i
    omega⟩
  have he : (fun i => ((marks i).val : ℤ)) = fun i => a i - c := funext hval
  refine ⟨marks, ?_⟩
  rw [he]
  refine ⟨fun i j hij => sub_le_sub_right (ha.1 hij) c, ?_⟩
  intro f g h
  apply ha.2
  simp only [weightedSum, mul_sub, Finset.sum_sub_distrib] at h ⊢
  exact sub_left_inj.mp h

private lemma positional_span {t ℓ m : ℕ}
    (hp : Function.Injective (profile (t := t) (m := m) ℓ)) :
    HasRulerInSpan t ℓ m (separatingBase t ℓ ^ (m - 1) - 1) := by
  have hB := base_one_le t ℓ
  have hpow : 1 ≤ separatingBase t ℓ ^ (m - 1) := one_le_pow₀ hB
  refine translate_into_span (c := 1) (powers_ruler hp) ?_ ?_
  · intro j
    exact_mod_cast (one_le_pow₀ hB : 1 ≤ separatingBase t ℓ ^ j.val)
  · intro j
    have hj : j.val ≤ m - 1 := by have := j.isLt; omega
    have hle : (separatingBase t ℓ : ℤ) ^ j.val ≤ (separatingBase t ℓ : ℤ) ^ (m - 1) := by
      exact_mod_cast (pow_right_mono₀ hB hj)
    rw [Nat.cast_sub hpow, Nat.cast_pow, Nat.cast_one]
    exact sub_le_sub_right hle 1

private lemma exists_least_mark_count (t d : ℕ) : ∃ m, LeastMarkCount t d m := by
  let P (q : ℕ) := 0 < q ∧ d ≤ placementCount t q
  have hP : ∃ q, P q := by
    refine ⟨d + 2, by omega, ?_⟩
    unfold placementCount
    have hpow : 1 ≤ ((d + 2) - 1) ^ t := one_le_pow₀ (by omega)
    calc
      d ≤ (d + 2) * 1 := by omega
      _ ≤ _ := Nat.mul_le_mul_left _ hpow
  classical
  have hm := Nat.find_spec hP
  exact ⟨Nat.find hP, hm.1, hm.2, fun q hq hd => Nat.find_min' hP (show P q from ⟨hq, hd⟩)⟩

private lemma optimal_ruler (t ℓ d : ℕ) :
    ∃ m : ℕ, LeastMarkCount t d m ∧
      ((∃ (q : ℕ) (a : Fin q → ℤ),
          0 < q ∧ d ≤ placementCount t q ∧ IsRuler (t := t) ℓ a) ↔
        Function.Injective (profile (t := t) (m := m) ℓ)) ∧
      (Function.Injective (profile (t := t) (m := m) ℓ) →
        ∃ s : ℕ, s ≤ separatingBase t ℓ ^ (m - 1) - 1 ∧ HasRulerInSpan t ℓ m s ∧
          ∀ q s' : ℕ, 0 < q → d ≤ placementCount t q →
            HasRulerInSpan t ℓ q s' → s ≤ s') := by
  obtain ⟨m, hm⟩ := exists_least_mark_count t d
  refine ⟨m, hm, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨q, a, hq, hd, ha⟩
    exact profile_injective_of_ruler (restrict_ruler (hm.2.2 q hq hd) ha)
  · intro hp
    obtain ⟨a, ha⟩ := positional_span hp
    exact ⟨m, fun i => (a i).val, hm.1, hm.2.1, ha⟩
  · intro hp
    classical
    have hspan : ∃ s, HasRulerInSpan t ℓ m s := ⟨_, positional_span hp⟩
    refine ⟨Nat.find hspan, Nat.find_min' hspan (positional_span hp), Nat.find_spec hspan, ?_⟩
    rintro q s' hq hd ⟨a, ha⟩
    have hmq := hm.2.2 q hq hd
    exact Nat.find_min' hspan (show HasRulerInSpan t ℓ m s' from
      ⟨fun i => a (Fin.castLE hmq i), restrict_ruler hmq ha⟩)

end OMA.S_mo_334883

open OMA.S_mo_334883

theorem OMA.solution : type_of% @OMA.S_mo_334883.main := by
  intro t ℓ d _
  exact ⟨countPlacements t, optimal_ruler t ℓ d⟩
