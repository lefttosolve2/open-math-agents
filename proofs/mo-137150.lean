import OMAStatements.S_mo_137150
import Mathlib
-- Credit: @pankajarm

namespace OMA.P137150
open OMA.S_mo_137150

section
variable {n : ℕ} {R C : Type} [CommRing R] [AddCommGroup C]
  [Module (MvPolynomial (Fin n) R) C] (M : GStarModule n R C)

def ιh (a : Fin n) : C →+ C where
  toFun := M.ι a
  map_zero' := by have := M.ι_add a 0 0; simpa using this
  map_add' := M.ι_add a

def dh : C →+ C where
  toFun := M.d
  map_zero' := by have := M.d_add 0 0; simpa using this
  map_add' := M.d_add

lemma ι_zero (a : Fin n) : M.ι a 0 = 0 := (ιh M a).map_zero
lemma ι_zsmul (a : Fin n) (z : ℤ) (x : C) : M.ι a (z • x) = z • M.ι a x :=
  (ιh M a).map_zsmul z x
lemma ι_neg (a : Fin n) (x : C) : M.ι a (-x) = - M.ι a x := (ιh M a).map_neg x
lemma ι_sub (a : Fin n) (x y : C) : M.ι a (x - y) = M.ι a x - M.ι a y :=
  (ιh M a).map_sub x y
lemma ι_sum (a : Fin n) (f : Fin n → C) : M.ι a (∑ b, f b) = ∑ b, M.ι a (f b) :=
  map_sum (ιh M a) f _
lemma d_zsmul (z : ℤ) (x : C) : M.d (z • x) = z • M.d x := (dh M).map_zsmul z x
lemma d_neg (x : C) : M.d (-x) = - M.d x := (dh M).map_neg x
lemma d_sub (x y : C) : M.d (x - y) = M.d x - M.d y := (dh M).map_sub x y
lemma d_sum (f : Fin n → C) : M.d (∑ b, f b) = ∑ b, M.d (f b) := map_sum (dh M) f _

lemma ι_swap (a b : Fin n) (x : C) : M.ι b (M.ι a x) = - M.ι a (M.ι b x) :=
  eq_neg_of_add_eq_zero_right (M.ι_anticomm a b x)

/-- the operator `θ^a ⊗ ι_a`. -/
def T (a : Fin n) (ω : Finset (Fin n) → C) : Finset (Fin n) → C :=
  wedgeGen M a (contrA M a ω)

lemma T_apply (a : Fin n) (ω : Finset (Fin n) → C) (I : Finset (Fin n)) :
    T M a ω I = if a ∈ I then (extSign a I * (-1) ^ (I.erase a).card) • M.ι a (ω (I.erase a))
      else 0 := by
  simp [T, wedgeGen, contrA, mul_smul]

lemma D_apply (a : Fin n) (ω : Finset (Fin n) → C) (I : Finset (Fin n)) :
    derivTheta M a ω I = if a ∉ I then extSign a I • ω (insert a I) else 0 := rfl

lemma c_apply (a : Fin n) (ω : Finset (Fin n) → C) (I : Finset (Fin n)) :
    contrA M a ω I = ((-1 : ℤ) ^ I.card) • M.ι a (ω I) := rfl

end

lemma sgn_erase {n : ℕ} {a : Fin n} {I : Finset (Fin n)} (h : a ∈ I) :
    ((-1 : ℤ)) ^ I.card = -(-1) ^ (I.erase a).card := by
  rw [← Finset.card_erase_add_one h, pow_succ]; ring

lemma ext_erase {n : ℕ} {a b : Fin n} {I : Finset (Fin n)} (hb : b ∈ I) :
    extSign a I = (if b < a then -1 else 1) * extSign a (I.erase b) := by
  unfold extSign
  rw [Finset.filter_erase]
  split_ifs with h
  · rw [← Finset.card_erase_add_one (Finset.mem_filter.2 ⟨hb, h⟩), pow_succ]; ring
  · rw [Finset.erase_eq_of_notMem (by simp [h])]; ring

lemma ext_erase_self {n : ℕ} (a : Fin n) (I : Finset (Fin n)) :
    extSign a (I.erase a) = extSign a I := by
  unfold extSign
  rw [Finset.filter_erase, Finset.erase_eq_of_notMem (by simp)]

lemma ext_insert_self {n : ℕ} (a : Fin n) (I : Finset (Fin n)) :
    extSign a (insert a I) = extSign a I := by
  unfold extSign
  rw [Finset.filter_insert]; simp

lemma ext_sq {n : ℕ} (a : Fin n) (I : Finset (Fin n)) :
    extSign a I * extSign a I = 1 := by
  unfold extSign; rw [← pow_add]; exact Even.neg_one_pow ⟨_, rfl⟩

lemma sgn_sq (k : ℕ) : ((-1 : ℤ) ^ k) * (-1) ^ k = 1 := by
  rw [← pow_add]; exact Even.neg_one_pow ⟨_, rfl⟩

lemma sigma_neg {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    ((if b < a then -1 else 1 : ℤ)) = -(if a < b then -1 else 1) := by
  rcases lt_or_gt_of_ne hab with h | h
  · simp [h, not_lt.2 h.le]
  · simp [h, not_lt.2 h.le]


section
variable {n : ℕ} {R C : Type} [CommRing R] [AddCommGroup C]
  [Module (MvPolynomial (Fin n) R) C] (M : GStarModule n R C)

lemma T_T (a : Fin n) (ω : Finset (Fin n) → C) : T M a (T M a ω) = 0 := by
  funext I
  rw [T_apply]
  split_ifs
  · rw [T_apply, if_neg (by simp), ι_zero, smul_zero]; rfl
  · rfl

lemma T_comm (a b : Fin n) (ω : Finset (Fin n) → C) : T M a (T M b ω) = T M b (T M a ω) := by
  by_cases hab : a = b
  · subst hab; rfl
  funext I
  by_cases ha : a ∈ I
  · by_cases hb : b ∈ I
    · have e1 : T M b ω (I.erase a) = (extSign b (I.erase a) * (-1) ^ ((I.erase a).erase b).card)
          • M.ι b (ω ((I.erase a).erase b)) := by
        rw [T_apply, if_pos (Finset.mem_erase.2 ⟨Ne.symm hab, hb⟩)]
      have e2 : T M a ω (I.erase b) = (extSign a (I.erase b) * (-1) ^ ((I.erase b).erase a).card)
          • M.ι a (ω ((I.erase b).erase a)) := by
        rw [T_apply, if_pos (Finset.mem_erase.2 ⟨hab, ha⟩)]
      rw [T_apply M a (T M b ω) I, T_apply M b (T M a ω) I, if_pos ha, if_pos hb, e1, e2, ι_zsmul, ι_zsmul, smul_smul, smul_smul,
        Finset.erase_right_comm (s := I) (a := b) (b := a), ι_swap M a b, smul_neg, ← neg_smul]
      congr 1
      rw [ext_erase (a := a) hb, ext_erase (a := b) ha, Finset.card_erase_of_mem ha,
        Finset.card_erase_of_mem hb, sigma_neg hab]
      ring
    · rw [T_apply M a (T M b ω) I, T_apply M b (T M a ω) I, if_pos ha, if_neg hb, T_apply,
        if_neg (by simp [hb]), ι_zero, smul_zero]
  · rw [T_apply M a (T M b ω) I, if_neg ha]
    by_cases hb : b ∈ I
    · rw [T_apply M b (T M a ω) I, if_pos hb, T_apply, if_neg (by simp [ha]), ι_zero, smul_zero]
    · rw [T_apply M b (T M a ω) I, if_neg hb]

lemma D_T_ne (a b : Fin n) (hab : a ≠ b) (ω : Finset (Fin n) → C) :
    derivTheta M a (T M b ω) = T M b (derivTheta M a ω) := by
  funext I
  rw [D_apply M a (T M b ω) I, T_apply M b (derivTheta M a ω) I]
  by_cases ha : a ∈ I
  · rw [if_neg (by simp [ha])]
    split_ifs with hb
    · rw [D_apply, if_neg (by simp [Finset.mem_erase, ha, hab]), ι_zero, smul_zero]
    · rfl
  · rw [if_pos ha]
    by_cases hb : b ∈ I
    · rw [if_pos hb, T_apply, if_pos (Finset.mem_insert_of_mem hb), D_apply,
        if_pos (by simp [Finset.mem_erase, ha]), ι_zsmul, smul_smul, smul_smul,
        Finset.erase_insert_of_ne hab]
      congr 1
      have h1 : extSign b (insert a I) = (if a < b then -1 else 1) * extSign b I := by
        rw [ext_erase (a := b) (Finset.mem_insert_self a I), Finset.erase_insert ha]
      have h2 : ((-1 : ℤ)) ^ (insert a (I.erase b)).card = -(-1) ^ (I.erase b).card := by
        rw [Finset.card_insert_of_notMem (by simp [ha]), pow_succ]; ring
      rw [h1, h2, ext_erase (a := a) hb, sigma_neg hab]
      have hs : (if a < b then -1 else 1 : ℤ) * (if a < b then -1 else 1) = 1 := by
        split_ifs <;> norm_num
      linear_combination (extSign a (I.erase b) * extSign b I * (-1) ^ (I.erase b).card) * hs
    · rw [if_neg hb, T_apply, if_neg (by simp [hb, Ne.symm hab]), smul_zero]

lemma D_T_self (a : Fin n) (ω : Finset (Fin n) → C) :
    derivTheta M a (T M a ω) = T M a (derivTheta M a ω) + contrA M a ω := by
  funext I
  rw [Pi.add_apply, D_apply M a (T M a ω) I, T_apply M a (derivTheta M a ω) I, c_apply]
  by_cases ha : a ∈ I
  · rw [if_neg (by simp [ha]), if_pos ha, D_apply, if_pos (by simp), Finset.insert_erase ha,
      ι_zsmul, smul_smul, ← add_smul, ext_erase_self, sgn_erase ha]
    have : extSign a I * (-1) ^ (I.erase a).card * extSign a I + -(-1 : ℤ) ^ (I.erase a).card
        = 0 := by
      linear_combination ((-1 : ℤ) ^ (I.erase a).card) * ext_sq a I
    rw [this, zero_smul]
  · rw [if_pos ha, if_neg ha, zero_add, T_apply, if_pos (Finset.mem_insert_self a I),
      Finset.erase_insert ha, ext_insert_self, smul_smul, ← mul_assoc, ext_sq, one_mul]

lemma c_T (a b : Fin n) (ω : Finset (Fin n) → C) :
    contrA M a (T M b ω) = T M b (contrA M a ω) := by
  funext I
  rw [c_apply M a (T M b ω) I, T_apply M b (contrA M a ω) I, T_apply]
  split_ifs with hb
  · rw [c_apply, ι_zsmul, ι_zsmul, smul_smul, smul_smul, ι_swap M a b, smul_neg,
      ← neg_smul, sgn_erase hb]
    congr 1; ring
  · rw [ι_zero, smul_zero]

lemma T_c (a : Fin n) (ω : Finset (Fin n) → C) : T M a (contrA M a ω) = 0 := by
  funext I
  rw [T_apply]
  split_ifs
  · rw [c_apply, ι_zsmul, M.ι_sq, smul_zero, smul_zero]; rfl
  · rfl

/-- `T` as an additive map. -/
def Th (a : Fin n) : (Finset (Fin n) → C) →+ (Finset (Fin n) → C) where
  toFun := T M a
  map_zero' := by
    funext I; rw [T_apply]; split_ifs
    · rw [Pi.zero_apply, ι_zero, smul_zero]; rfl
    · rfl
  map_add' ω η := by
    funext I; rw [Pi.add_apply, T_apply, T_apply, T_apply]; split_ifs <;> simp [M.ι_add, smul_add]

def Dh (a : Fin n) : (Finset (Fin n) → C) →+ (Finset (Fin n) → C) where
  toFun := derivTheta M a
  map_zero' := by funext I; rw [D_apply]; split_ifs <;> simp
  map_add' ω η := by
    funext I; rw [Pi.add_apply, D_apply, D_apply, D_apply]; split_ifs <;> simp [smul_add]

def ch (a : Fin n) : (Finset (Fin n) → C) →+ (Finset (Fin n) → C) where
  toFun := contrA M a
  map_zero' := by funext I; rw [c_apply]; simp [ι_zero]
  map_add' ω η := by
    funext I; rw [Pi.add_apply, c_apply, c_apply, c_apply, Pi.add_apply, M.ι_add, smul_add]

lemma step_eq (a : Fin n) (s : ℤ) (ω : Finset (Fin n) → C) :
    kalkmanStep M a s ω = ω + s • T M a ω := rfl

def steph (a : Fin n) (s : ℤ) : (Finset (Fin n) → C) →+ (Finset (Fin n) → C) :=
  AddMonoidHom.id _ + s • Th M a

lemma steph_apply (a : Fin n) (s : ℤ) (ω : Finset (Fin n) → C) :
    steph M a s ω = kalkmanStep M a s ω := rfl

lemma fold_succ (s : ℤ) (k : ℕ) (hk : k + 1 ≤ n) (ω : Finset (Fin n) → C) :
    kalkmanFold M s (k + 1) hk ω = kalkmanStep M ⟨k, by omega⟩ s (kalkmanFold M s k (by omega) ω) :=
  rfl

lemma fold_add (s : ℤ) (k : ℕ) (hk : k ≤ n) (ω η : Finset (Fin n) → C) :
    kalkmanFold M s k hk (ω + η) = kalkmanFold M s k hk ω + kalkmanFold M s k hk η := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [fold_succ, fold_succ, fold_succ, ih, ← steph_apply, ← steph_apply, ← steph_apply, map_add]

lemma fold_zero (s : ℤ) (k : ℕ) (hk : k ≤ n) :
    kalkmanFold M s k hk 0 = 0 := by
  have := fold_add M s k hk 0 0
  simpa using this

lemma fold_comm (L : (Finset (Fin n) → C) →+ (Finset (Fin n) → C))
    (hL : ∀ b ω, L (T M b ω) = T M b (L ω)) (s : ℤ) (k : ℕ) (hk : k ≤ n)
    (ω : Finset (Fin n) → C) :
    L (kalkmanFold M s k hk ω) = kalkmanFold M s k hk (L ω) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [fold_succ, fold_succ, step_eq, step_eq, map_add, map_zsmul, hL, ih]

lemma fold_T (b : Fin n) (s : ℤ) (k : ℕ) (hk : k ≤ n) (ω : Finset (Fin n) → C) :
    T M b (kalkmanFold M s k hk ω) = kalkmanFold M s k hk (T M b ω) :=
  fold_comm M (Th M b) (fun c η => T_comm M b c η) s k hk ω

lemma fold_c (b : Fin n) (s : ℤ) (k : ℕ) (hk : k ≤ n) (ω : Finset (Fin n) → C) :
    contrA M b (kalkmanFold M s k hk ω) = kalkmanFold M s k hk (contrA M b ω) :=
  fold_comm M (ch M b) (fun c η => c_T M b c η) s k hk ω

lemma fold_step (b : Fin n) (t s : ℤ) (k : ℕ) (hk : k ≤ n) (ω : Finset (Fin n) → C) :
    kalkmanStep M b t (kalkmanFold M s k hk ω) = kalkmanFold M s k hk (kalkmanStep M b t ω) :=
  fold_comm M (steph M b t) (fun c η => by
    change kalkmanStep M b t (T M c η) = T M c (kalkmanStep M b t η)
    rw [step_eq, step_eq]
    change _ = Th M c (η + t • T M b η)
    rw [map_add, map_zsmul]
    change _ = T M c η + t • T M c (T M b η)
    rw [T_comm]) s k hk ω

lemma step_inv (b : Fin n) (s t : ℤ) (hst : s + t = 0) (ω : Finset (Fin n) → C) :
    kalkmanStep M b t (kalkmanStep M b s ω) = ω := by
  rw [step_eq, step_eq]
  change ω + s • T M b ω + t • Th M b (ω + s • T M b ω) = ω
  rw [map_add, map_zsmul]
  change ω + s • T M b ω + t • (T M b ω + s • T M b (T M b ω)) = ω
  rw [T_T, smul_zero, add_zero, add_assoc, ← add_smul, hst, zero_smul, add_zero]

lemma T_add (a : Fin n) (ω η : Finset (Fin n) → C) : T M a (ω + η) = T M a ω + T M a η :=
  map_add (Th M a) ω η
lemma T_zsmul (a : Fin n) (z : ℤ) (ω : Finset (Fin n) → C) : T M a (z • ω) = z • T M a ω :=
  map_zsmul (Th M a) z ω

lemma fold_inv (s t : ℤ) (hst : s + t = 0) (k : ℕ) (hk : k ≤ n) (ω : Finset (Fin n) → C) :
    kalkmanFold M t k hk (kalkmanFold M s k hk ω) = ω := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [fold_succ, fold_succ, ← fold_step, step_inv M _ s t hst, ih]

lemma D_fold (a : Fin n) (s : ℤ) (k : ℕ) (hk : k ≤ n) (ω : Finset (Fin n) → C) :
    derivTheta M a (kalkmanFold M s k hk ω) = kalkmanFold M s k hk (derivTheta M a ω) +
      (if a.val < k then s • kalkmanFold M s k hk (contrA M a ω) else 0) := by
  induction k with
  | zero => simp; rfl
  | succ k ih =>
    have hk' : k ≤ n := by omega
    have e : ∀ ω', kalkmanFold M s (k+1) hk ω' = kalkmanFold M s k hk' ω' +
        s • T M ⟨k, by omega⟩ (kalkmanFold M s k hk' ω') := fun ω' => rfl
    rw [e, e, e]
    change Dh M a (_ + _) = _
    rw [map_add, map_zsmul]
    change derivTheta M a _ + s • derivTheta M a (T M ⟨k, by omega⟩ _) = _
    by_cases hka : a.val = k
    · have hfa : (⟨k, by omega⟩ : Fin n) = a := Fin.ext hka.symm
      rw [hfa, D_T_self, ih hk', if_neg (by omega), if_pos (by omega), add_zero,
        fold_c]
      have hz : T M a (kalkmanFold M s k hk' (contrA M a ω)) = 0 := by
        rw [fold_T, T_c, fold_zero]
      rw [hz, smul_zero, add_zero, smul_add]
      abel
    · have hne : a ≠ ⟨k, by omega⟩ := fun h => hka (by rw [h])
      rw [D_T_ne M _ _ hne, ih hk']
      by_cases hak : a.val < k
      · rw [if_pos hak, if_pos (by omega), T_add, T_zsmul]
        simp only [smul_add]
        abel
      · rw [if_neg hak, if_neg (by omega), add_zero, add_zero]

lemma fold_empty (s : ℤ) (k : ℕ) (hk : k ≤ n) (ω : Finset (Fin n) → C) :
    kalkmanFold M s k hk ω ∅ = ω ∅ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [fold_succ, step_eq, Pi.add_apply, Pi.smul_apply, T_apply, if_neg (by simp), smul_zero,
      add_zero, ih]

lemma pure_of_D (η : Finset (Fin n) → C) (h : ∀ a, derivTheta M a η = 0) :
    η = pureZero M (η ∅) := by
  funext I
  unfold pureZero
  split_ifs with hI
  · rw [hI]
  · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.2 hI
    have := congrFun (h a) (I.erase a)
    rw [D_apply, if_pos (by simp), Finset.insert_erase ha, Pi.zero_apply] at this
    calc η I = (extSign a (I.erase a) * extSign a (I.erase a)) • η I := by
            rw [ext_sq, one_smul]
      _ = 0 := by rw [mul_smul, this, smul_zero]

lemma D_pure (a : Fin n) (x : C) : derivTheta M a (pureZero M x) = 0 := by
  funext I
  rw [D_apply]
  split_ifs <;> simp [pureZero]

lemma Phi_D (a : Fin n) (ω : Finset (Fin n) → C) :
    derivTheta M a (kalkmanMap M 1 ω) = kalkmanMap M 1 (horizContr M a ω) := by
  unfold kalkmanMap
  rw [D_fold, if_pos a.isLt, one_smul, ← fold_add]
  rfl

noncomputable def dCh : C →+ C where
  toFun := dCartan M
  map_zero' := by simp [dCartan, ι_zero]; exact (dh M).map_zero
  map_add' x y := by
    simp only [dCartan, M.d_add, M.ι_add, smul_add, Finset.sum_add_distrib]
    abel

lemma dC_ι (b : Fin n) (x : C) :
    dCartan M (M.ι b x) + M.ι b (dCartan M x) = lieA M b x := by
  unfold dCartan lieA
  rw [ι_sub, ι_sum]
  have h : ∀ a, M.ι b (M.ι a x) = -M.ι a (M.ι b x) := fun a => ι_swap M a b x
  simp only [M.ι_smul, h, smul_neg, Finset.sum_neg_distrib]
  abel

lemma double_zero (x : C) :
    ∑ b : Fin n, (MvPolynomial.X b : MvPolynomial (Fin n) R) •
      ∑ a : Fin n, (MvPolynomial.X a : MvPolynomial (Fin n) R) • M.ι b (M.ι a x) = 0 := by
  simp only [Finset.smul_sum, smul_smul]
  rw [← Finset.sum_product' (s := Finset.univ) (t := Finset.univ)
    (f := fun b a => ((MvPolynomial.X b * MvPolynomial.X a : MvPolynomial (Fin n) R)) •
      M.ι b (M.ι a x))]
  refine Finset.sum_involution (fun p _ => (p.2, p.1)) ?_ ?_ (fun _ _ => by simp) (fun _ _ => rfl)
  · intro p _
    simp only
    rw [ι_swap M p.2 p.1, smul_neg, mul_comm]
    abel
  · intro p _ hp heq
    apply hp
    have : p.1 = p.2 := (congrArg Prod.fst heq).symm
    rw [this, M.ι_sq, smul_zero]

lemma dCdC (x : C) : dCartan M (dCartan M x) =
    - ∑ a : Fin n, (MvPolynomial.X a : MvPolynomial (Fin n) R) • lieA M a x := by
  have h1 : M.d (∑ a : Fin n, (MvPolynomial.X a : MvPolynomial (Fin n) R) • M.ι a x) =
      ∑ a : Fin n, (MvPolynomial.X a : MvPolynomial (Fin n) R) • M.d (M.ι a x) := by
    rw [d_sum]; simp [M.d_smul]
  have h2 : ∀ b, M.ι b (M.d x - ∑ a : Fin n, (MvPolynomial.X a : MvPolynomial (Fin n) R) •
      M.ι a x) = M.ι b (M.d x) -
        ∑ a : Fin n, (MvPolynomial.X a : MvPolynomial (Fin n) R) • M.ι b (M.ι a x) := by
    intro b; rw [ι_sub, ι_sum]; simp [M.ι_smul]
  have h3 := double_zero M x
  simp only [dCartan, d_sub, M.d_sq, h1, h2, smul_sub, Finset.sum_sub_distrib, h3, lieA,
    smul_add, Finset.sum_add_distrib]
  abel

lemma hD_of (ω : Finset (Fin n) → C) (h : ∀ a : Fin n, horizContr M a ω = 0) (a : Fin n)
    (J : Finset (Fin n)) : derivTheta M a ω J = -(((-1 : ℤ) ^ J.card) • M.ι a (ω J)) := by
  have := congrFun (h a) J
  exact eq_neg_of_add_eq_zero_left this

lemma W_eq (ω : Finset (Fin n) → C) (h : ∀ a : Fin n, horizContr M a ω = 0)
    (J : Finset (Fin n)) : weilDiff M ω J = ((-1 : ℤ) ^ J.card) • dCartan M (ω J) := by
  unfold weilDiff dCartan
  simp only [hD_of M ω h, smul_neg, Finset.sum_neg_distrib, smul_sub, Finset.smul_sum,
    smul_comm ((-1 : ℤ) ^ J.card)]
  abel

lemma hω_of (ω : Finset (Fin n) → C) (h : ∀ a : Fin n, horizContr M a ω = 0) (b : Fin n)
    (I : Finset (Fin n)) (hb : b ∉ I) :
    ω (insert b I) = -((extSign b I * (-1) ^ I.card) • M.ι b (ω I)) := by
  have := hD_of M ω h b I
  rw [D_apply, if_pos hb] at this
  calc ω (insert b I) = (extSign b I * extSign b I) • ω (insert b I) := by
          rw [ext_sq, one_smul]
    _ = _ := by rw [mul_smul, this, smul_neg, smul_smul]

lemma dC_neg_smul (c : ℤ) (z : C) : dCartan M (-(c • z)) = -(c • dCartan M z) := by
  change dCh M (-(c • z)) = -(c • dCh M z)
  rw [map_neg, map_zsmul]

lemma horiz_W (ω : Finset (Fin n) → C) (h : ∀ a : Fin n, horizContr M a ω = 0)
    (hL : ∀ (a : Fin n) (I : Finset (Fin n)), lieA M a (ω I) = 0) (b : Fin n) :
    horizContr M b (weilDiff M ω) = 0 := by
  funext I
  change derivTheta M b (weilDiff M ω) I + contrA M b (weilDiff M ω) I = 0
  rw [D_apply, c_apply]
  simp only [W_eq M ω h]
  by_cases hb : b ∈ I
  · rw [if_neg (not_not.2 hb), zero_add]
    have hI := hω_of M ω h b (I.erase b) (by simp)
    rw [Finset.insert_erase hb] at hI
    have hz : dCartan M (M.ι b (ω (I.erase b))) = - M.ι b (dCartan M (ω (I.erase b))) := by
      rw [eq_neg_iff_add_eq_zero, dC_ι, hL]
    rw [hI, dC_neg_smul, hz, ι_zsmul, ι_neg, ι_zsmul, ι_neg,
      M.ι_sq]
    simp
  · rw [if_pos hb, ι_zsmul, hω_of M ω h b I hb, dC_neg_smul, smul_smul, smul_neg, smul_smul,
      Finset.card_insert_of_notMem hb, pow_succ]
    have e1 : extSign b I * ((-1 : ℤ) ^ I.card * -1) * (extSign b I * (-1) ^ I.card) = -1 := by
      linear_combination (-((-1 : ℤ) ^ I.card * (-1) ^ I.card)) * ext_sq b I - sgn_sq I.card
    have e2 : ((-1 : ℤ) ^ I.card) * (-1) ^ I.card = 1 := sgn_sq I.card
    rw [e1, smul_smul, e2, neg_one_smul, neg_neg, one_smul, dC_ι, hL]

theorem part1 : ∀ {n : ℕ} {R C : Type} [CommRing R] [AddCommGroup C]
      [Module (MvPolynomial (Fin n) R) C] (M : GStarModule n R C),
      (∀ x : C, dCartan M (dCartan M x) =
        - ∑ a : Fin n, (MvPolynomial.X a : MvPolynomial (Fin n) R) • lieA M a x) ∧
      (∀ x : C, (∀ a : Fin n, lieTot M a x = 0) → dCartan M (dCartan M x) = 0) ∧
      (∀ ω : Finset (Fin n) → C,
        kalkmanMap M 1 (kalkmanMap M (-1) ω) = ω ∧
        kalkmanMap M (-1) (kalkmanMap M 1 ω) = ω) ∧
      (∀ (a : Fin n) (ω : Finset (Fin n) → C),
        derivTheta M a (kalkmanMap M 1 ω) = kalkmanMap M 1 (horizContr M a ω)) ∧
      (∀ ω : Finset (Fin n) → C,
        (∀ a : Fin n, horizContr M a ω = 0) →
          kalkmanMap M (-1) (pureZero M (ω ∅)) = ω) ∧
      (∀ x : C,
        (∀ a : Fin n, horizContr M a (kalkmanMap M (-1) (pureZero M x)) = 0) ∧
        kalkmanMap M (-1) (pureZero M x) ∅ = x) ∧
      (∀ ω : Finset (Fin n) → C,
        (∀ a : Fin n, horizContr M a ω = 0) →
          kalkmanMap M 1 (weilDiff M ω) ∅ = dCartan M (kalkmanMap M 1 ω ∅) ∧
          ((∀ (a : Fin n) (I : Finset (Fin n)), lieA M a (ω I) = 0) →
            ∀ a : Fin n, horizContr M a (weilDiff M ω) = 0)) := by
  intro n R C _ _ _ M
  refine ⟨dCdC M, ?_, ?_, Phi_D M, ?_, ?_, ?_⟩
  · intro x hx
    rw [dCdC]
    have : ∀ a, lieA M a x = - M.L_sym a x := fun a =>
      eq_neg_of_add_eq_zero_right (hx a)
    simp only [this, smul_neg, Finset.sum_neg_distrib, neg_neg]
    exact M.L_sym_coadj x
  · intro ω
    exact ⟨fold_inv M (-1) 1 (by norm_num) n le_rfl ω, fold_inv M 1 (-1) (by norm_num) n le_rfl ω⟩
  · intro ω hω
    have h1 : kalkmanMap M 1 ω = pureZero M (ω ∅) := by
      have := pure_of_D M (kalkmanMap M 1 ω) (fun a => by
        rw [Phi_D, show horizContr M a ω = 0 from hω a]; exact fold_zero M 1 n le_rfl)
      rw [this]; unfold kalkmanMap; rw [fold_empty]
    rw [← h1]; exact fold_inv M 1 (-1) (by norm_num) n le_rfl ω
  · intro x
    refine ⟨fun a => ?_, ?_⟩
    · have h2 : kalkmanMap M 1 (horizContr M a (kalkmanMap M (-1) (pureZero M x))) = 0 := by
        rw [← Phi_D]
        unfold kalkmanMap
        rw [fold_inv M (-1) 1 (by norm_num) n le_rfl, D_pure]
      have := congrArg (kalkmanMap M (-1)) h2
      unfold kalkmanMap at this
      rw [fold_inv M 1 (-1) (by norm_num) n le_rfl, fold_zero] at this
      exact this
    · unfold kalkmanMap; rw [fold_empty]; simp [pureZero]
  · intro ω hω
    refine ⟨?_, fun hL a => horiz_W M ω hω hL a⟩
    unfold kalkmanMap
    rw [fold_empty, fold_empty, W_eq M ω hω]
    simp

end

end OMA.P137150

theorem OMA.solution : type_of% @OMA.S_mo_137150.main := by
  refine ⟨fun M => OMA.P137150.part1 M, ?_⟩
  refine ⟨⟨fun _ => 0, fun _ _ => 0, fun _ _ => 0, by simp, by simp, by simp, by simp, by simp,
    by simp, by simp, by simp⟩, fun k => MvPolynomial.C (k : ℤ), ?_⟩
  intro a b hab
  exact_mod_cast MvPolynomial.C_injective _ _ hab
