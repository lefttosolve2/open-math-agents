import OMAStatements.S_mo_370703
import Mathlib

open Equiv Function
open OMA.S_mo_370703

namespace OMA.P_mo_370703

/-- Helper `incAt` for the zero-testing construction. -/
def incAt (j : ℕ) : Perm (ℕ → ℤ) where
  toFun v := update v j (v j + 1)
  invFun v := update v j (v j - 1)
  left_inv v := by funext i; by_cases h : i = j <;> simp [update, h]
  right_inv v := by funext i; by_cases h : i = j <;> simp [update, h]

/-- Helper `addTo` for the zero-testing construction. -/
def addTo (i j : ℕ) : Perm (ℕ → ℤ) where
  toFun v := update v j (v j + update v j 0 i)
  invFun v := update v j (v j - update v j 0 i)
  left_inv v := by funext k; by_cases h : k = j <;> by_cases h' : i = j <;> simp [update, h, h']
  right_inv v := by funext k; by_cases h : k = j <;> by_cases h' : i = j <;> simp [update, h, h']

/-- Helper `sw` for the zero-testing construction. -/
def sw (a b : ℕ) : Perm (ℕ → ℤ) := argPerm (Equiv.swap a b)

/-- Helper `IterE` for the zero-testing construction. -/
def IterE (e : ℕ) (f : Perm (ℕ → ℤ)) : Perm (ℕ → ℤ) := sw e 0 * expo f * sw e 0

/-- Helper `hOp` for the zero-testing construction. -/
def hOp (n b c : ℕ) : Perm (ℕ → ℤ) := sw b c * addTo b n

/-- Helper `sw_apply` for the zero-testing construction. -/
lemma sw_apply (a b : ℕ) (v : ℕ → ℤ) : sw a b v = v ∘ Equiv.swap a b := rfl
/-- Helper `addTo_apply` for the zero-testing construction. -/
lemma addTo_apply (i j : ℕ) (v : ℕ → ℤ) (h : i ≠ j) : addTo i j v = update v j (v j + v i) := by
  show update v j (v j + update v j 0 i) = _
  rw [update_of_ne h]
/-- Helper `incAt_apply` for the zero-testing construction. -/
lemma incAt_apply (j : ℕ) (v : ℕ → ℤ) : incAt j v = update v j (v j + 1) := rfl
/-- Helper `incr_apply` for the zero-testing construction. -/
lemma incr_apply (v : ℕ → ℤ) : incr v = update v 0 (v 0 + 1) := rfl
/-- Helper `expo_apply` for the zero-testing construction. -/
lemma expo_apply (f : Perm (ℕ → ℤ)) (v : ℕ → ℤ) :
    expo f v = consSeq (v 0) ((f ^ v 0) (tailSeq v)) := rfl
@[simp] lemma consSeq_zero (a : ℤ) (w : ℕ → ℤ) : consSeq a w 0 = a := rfl
@[simp] lemma consSeq_succ (a : ℤ) (w : ℕ → ℤ) (i : ℕ) : consSeq a w (i+1) = w i := rfl
@[simp] lemma tailSeq_apply (v : ℕ → ℤ) (i : ℕ) : tailSeq v i = v (i+1) := rfl

/-- Helper `pinv1` for the zero-testing construction. -/
lemma pinv1 (f : Perm (ℕ → ℤ)) (x : ℕ → ℤ) : f⁻¹ (f x) = x := f.symm_apply_apply x
/-- Helper `pinv2` for the zero-testing construction. -/
lemma pinv2 (f : Perm (ℕ → ℤ)) (x : ℕ → ℤ) : f (f⁻¹ x) = x := f.apply_symm_apply x

/-- powers of incr -/
lemma incr_zpow (m : ℤ) (w : ℕ → ℤ) : (incr ^ m) w = update w 0 (w 0 + m) := by
  induction m using Int.induction_on generalizing w with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, Perm.mul_apply, incr_apply, ih]
    funext k; by_cases h : k = 0 <;> simp [update, h]; ring
  | pred n ih =>
    have : (incr ^ (-(n:ℤ))) w = incr ((incr ^ (-(n:ℤ) - 1)) w) := by
      rw [← Perm.mul_apply, ← zpow_one_add]; ring_nf
    rw [ih] at this
    have h2 : (incr ^ (-(n:ℤ) - 1)) w = incr⁻¹ (update w 0 (w 0 + -(n:ℤ))) := by
      rw [this, pinv1]
    rw [h2]
    apply incr.injective
    rw [show incr (incr⁻¹ _) = _ from pinv2 _ _, incr_apply]
    funext k; by_cases h : k = 0 <;> simp [update, h]; ring

/-- Helper `addTo_zpow` for the zero-testing construction. -/
lemma addTo_zpow (i j : ℕ) (h : i ≠ j) (m : ℤ) (w : ℕ → ℤ) :
    (addTo i j ^ m) w = update w j (w j + m * w i) := by
  induction m using Int.induction_on generalizing w with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, Perm.mul_apply, addTo_apply _ _ _ h, ih]
    funext k; by_cases hk : k = j <;> simp [update, hk, h]; ring
  | pred n ih =>
    have : (addTo i j ^ (-(n:ℤ))) w = addTo i j ((addTo i j ^ (-(n:ℤ) - 1)) w) := by
      rw [← Perm.mul_apply, ← zpow_one_add]; ring_nf
    rw [ih] at this
    have h2 : (addTo i j ^ (-(n:ℤ) - 1)) w = (addTo i j)⁻¹ (update w j (w j + -(n:ℤ) * w i)) := by
      rw [this, pinv1]
    rw [h2]
    apply (addTo i j).injective
    rw [show addTo i j ((addTo i j)⁻¹ _) = _ from pinv2 _ _, addTo_apply _ _ _ h]
    funext k; by_cases hk : k = j <;> simp [update, hk, h]; ring

/-- Helper `expo_addTo01` for the zero-testing construction. -/
lemma expo_addTo01 : expo incr = addTo 0 1 := by
  ext v k
  rw [expo_apply, addTo_apply _ _ _ (by norm_num)]
  rcases k with _ | _ | k
  · simp
  · simp [incr_zpow]; try ring
  · simp [incr_zpow, update]

section mem
variable (H : Subgroup (Perm (ℕ → ℤ))) (hH : {incr} ⊆ (H : Set _) ∧ IsMinRec H)
include hH

/-- Helper `sw_mem` for the zero-testing construction. -/
lemma sw_mem (a b : ℕ) : sw a b ∈ H := by
  have := hH.2.2 1 H.one_mem (Equiv.swap a b) (by
    apply (Set.toFinite ({a, b} : Set ℕ)).subset
    intro i hi
    simp only [Set.mem_setOf_eq] at hi
    by_contra hc
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hc
    exact hi (Equiv.swap_apply_of_ne_of_ne hc.1 hc.2))
  rw [one_mul] at this; exact this

/-- Helper `incr_mem` for the zero-testing construction. -/
lemma incr_mem : incr ∈ H := hH.1 rfl

/-- Helper `expo_mem` for the zero-testing construction. -/
lemma expo_mem {f} (hf : f ∈ H) : expo f ∈ H := hH.2.1 f hf

/-- Helper `IterE_mem` for the zero-testing construction. -/
lemma IterE_mem (e : ℕ) {f} (hf : f ∈ H) : IterE e f ∈ H :=
  H.mul_mem (H.mul_mem (sw_mem H hH _ _) (expo_mem H hH hf)) (sw_mem H hH _ _)

/-- Helper `conj_mem` for the zero-testing construction. -/
lemma conj_mem (a b : ℕ) {f} (hf : f ∈ H) : sw a b * f * sw a b ∈ H :=
  H.mul_mem (H.mul_mem (sw_mem H hH _ _) hf) (sw_mem H hH _ _)

/-- Helper `addTo01_mem` for the zero-testing construction. -/
lemma addTo01_mem : addTo 0 1 ∈ H := expo_addTo01 ▸ expo_mem H hH (incr_mem H hH)

end mem


/-- Helper `conj_addTo` for the zero-testing construction. -/
lemma conj_addTo (a b i j : ℕ) (h : i ≠ j) :
    sw a b * addTo i j * sw a b = addTo (Equiv.swap a b i) (Equiv.swap a b j) := by
  have h' : Equiv.swap a b i ≠ Equiv.swap a b j := fun e => h ((Equiv.swap a b).injective e)
  ext v k
  simp only [Perm.mul_apply, sw_apply, addTo_apply _ _ _ h, addTo_apply _ _ _ h', Function.comp_apply]
  by_cases hk : k = Equiv.swap a b j
  · subst hk; simp [Equiv.swap_apply_self]
  · have : Equiv.swap a b k ≠ j := fun e => hk (by rw [← e, Equiv.swap_apply_self])
    simp [update_apply, hk, this, Equiv.swap_apply_self]

/-- Helper `conj_incAt` for the zero-testing construction. -/
lemma conj_incAt (a b j : ℕ) :
    sw a b * incAt j * sw a b = incAt (Equiv.swap a b j) := by
  ext v k
  simp only [Perm.mul_apply, sw_apply, incAt_apply, Function.comp_apply]
  by_cases hk : k = Equiv.swap a b j
  · subst hk; simp [Equiv.swap_apply_self]
  · have : Equiv.swap a b k ≠ j := fun e => hk (by rw [← e, Equiv.swap_apply_self])
    simp [update_apply, hk, this, Equiv.swap_apply_self]

/-- Helper `hOp_apply` for the zero-testing construction. -/
lemma hOp_apply (n b c : ℕ) (v : ℕ → ℤ) (h1 : n ≠ b) (h2 : n ≠ c) (h3 : b ≠ c) :
    hOp n b c v = update (update (update v n (v n + v b)) b (v c)) c (v b) := by
  show sw b c (addTo b n v) = _
  rw [addTo_apply _ _ _ h1.symm, sw_apply]
  funext k
  simp only [Function.comp_apply, update_apply, Equiv.swap_apply_def]
  split_ifs <;> subst_vars <;> simp_all

/-- Helper `hOp_zpow` for the zero-testing construction. -/
lemma hOp_zpow (n b c : ℕ) (h1 : n ≠ b) (h2 : n ≠ c) (h3 : b ≠ c) (m : ℤ) (w : ℕ → ℤ)
    (hb : w b = 0) (hc : w c = 1) :
    (hOp n b c ^ m) w = update (update (update w n (w n + m / 2)) b (m % 2)) c (1 - m % 2) := by
  induction m using Int.induction_on with
  | zero => funext k; simp only [zpow_zero, Perm.one_apply, update_apply]; split_ifs <;> simp_all
  | succ i ih =>
    have e0 : hOp n b c ^ ((i:ℤ)+1) = hOp n b c * hOp n b c ^ (i:ℤ) := by
      rw [add_comm, zpow_one_add]
    rw [e0, Perm.mul_apply, ih, hOp_apply _ _ _ _ h1 h2 h3]
    funext k
    simp only [update_apply]
    split_ifs <;> simp_all <;> omega
  | pred i ih =>
    have e1 : (hOp n b c ^ (-(i:ℤ))) w = hOp n b c ((hOp n b c ^ (-(i:ℤ) - 1)) w) := by
      rw [← Perm.mul_apply, ← zpow_one_add]; ring_nf
    have e2 : update (update (update w n (w n + (-(i:ℤ)) / 2)) b ((-(i:ℤ)) % 2)) c (1 - (-(i:ℤ)) % 2)
        = hOp n b c (update (update (update w n (w n + (-(i:ℤ) - 1) / 2)) b ((-(i:ℤ) - 1) % 2)) c
            (1 - (-(i:ℤ) - 1) % 2)) := by
      rw [hOp_apply _ _ _ _ h1 h2 h3]
      funext k
      simp only [update_apply]
      split_ifs <;> simp_all <;> omega
    rw [ih, e2] at e1
    exact (hOp n b c).injective e1.symm

/-- Helper `IterE_apply` for the zero-testing construction. -/
lemma IterE_apply (e : ℕ) (f : Perm (ℕ → ℤ)) (v : ℕ → ℤ) :
    IterE e f v = expo f (v ∘ Equiv.swap e 0) ∘ Equiv.swap e 0 := rfl

/-- Helper `iterH` for the zero-testing construction. -/
lemma iterH (w : ℕ → ℤ) (h5 : w 5 = 0) (h6 : w 6 = 1) :
    IterE 3 (hOp 3 4 5) w =
      update (update (update w 4 (w 4 + w 3 / 2)) 5 (w 3 % 2)) 6 (1 - w 3 % 2) := by
  rw [IterE_apply, expo_apply]
  rw [hOp_zpow 3 4 5 (by norm_num) (by norm_num) (by norm_num) _ _
    (by simp [Equiv.swap_apply_of_ne_of_ne, h5]) (by simp [Equiv.swap_apply_of_ne_of_ne, h6])]
  funext k
  rcases k with _ | _ | _ | _ | _ | _ | _ | k
  all_goals simp [Equiv.swap_apply_of_ne_of_ne]


/-- Helper `Sop` for the zero-testing construction. -/
def Sop : Perm (ℕ → ℤ) := (IterE 3 (hOp 3 4 5))⁻¹ * addTo 4 3 * addTo 3 4

/-- Helper `Sop_apply` for the zero-testing construction. -/
lemma Sop_apply (w : ℕ → ℤ) (h4 : w 4 = 0) (h5 : w 5 = 0) (h6 : w 6 = 1) :
    Sop w = update w 3 (2 * w 3) := by
  show (IterE 3 (hOp 3 4 5))⁻¹ (addTo 4 3 (addTo 3 4 w)) = _
  rw [addTo_apply _ _ _ (by norm_num), addTo_apply _ _ _ (by norm_num)]
  apply (IterE 3 (hOp 3 4 5)).injective
  rw [pinv2, iterH _ (by simp [h5]) (by simp [h6])]
  funext k
  rcases k with _ | _ | _ | _ | _ | _ | _ | k
  all_goals simp [h4, h5, h6]
  all_goals omega

/-- Helper `Sop_pow` for the zero-testing construction. -/
lemma Sop_pow (n : ℕ) (w : ℕ → ℤ) (h4 : w 4 = 0) (h5 : w 5 = 0) (h6 : w 6 = 1) :
    (Sop ^ n) w = update w 3 (2 ^ n * w 3) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply, ih, Sop_apply _ (by simp [h4]) (by simp [h5]) (by simp [h6])]
    funext k
    rcases k with _ | _ | _ | _ | k
    all_goals simp
    ring

/-- Helper `iterS` for the zero-testing construction. -/
lemma iterS (N : ℕ) (v : ℕ → ℤ) (h3 : v 3 = N) (h5 : v 5 = 0) (h6 : v 6 = 0) (h7 : v 7 = 1) :
    IterE 3 Sop v = update v 4 (2 ^ N * v 4) := by
  rw [IterE_apply, expo_apply]
  have hu : (v ∘ Equiv.swap 3 0) 0 = N := by simp [h3]
  rw [hu, zpow_natCast, Sop_pow _ _ (by simp [Equiv.swap_apply_of_ne_of_ne, h5])
    (by simp [Equiv.swap_apply_of_ne_of_ne, h6]) (by simp [Equiv.swap_apply_of_ne_of_ne, h7])]
  funext k
  rcases k with _ | _ | _ | _ | _ | _ | _ | k
  all_goals simp [Equiv.swap_apply_of_ne_of_ne, h3]

/-- Helper `iterFinal` for the zero-testing construction. -/
lemma iterFinal (v : ℕ → ℤ) (h1 : v 1 = 0) (h8 : v 8 = 0) (h9 : v 9 = 1) :
    IterE 4 (hOp 7 0 8) v 0 = v 0 ∧ IterE 4 (hOp 7 0 8) v 1 = v 4 % 2 := by
  rw [IterE_apply, expo_apply]
  rw [hOp_zpow 7 0 8 (by norm_num) (by norm_num) (by norm_num) _ _
    (by simp [Equiv.swap_apply_of_ne_of_ne, h1]) (by simp [Equiv.swap_apply_of_ne_of_ne, h9])]
  constructor
  · simp [Equiv.swap_apply_of_ne_of_ne]
  · simp [Equiv.swap_apply_of_ne_of_ne]

/-- Helper `expoMul` for the zero-testing construction. -/
lemma expoMul (v : ℕ → ℤ) : expo (addTo 1 2) v = update v 3 (v 3 + v 0 * v 2) := by
  rw [expo_apply, addTo_zpow _ _ (by norm_num)]
  funext k
  rcases k with _ | _ | _ | _ | k
  all_goals simp

/-- Helper `F` for the zero-testing construction. -/
def F : Perm (ℕ → ℤ) :=
  IterE 4 (hOp 7 0 8) * incAt 9 * IterE 3 Sop * incAt 7 * incAt 4 * expo (addTo 1 2) * addTo 0 2

/-- Helper `F_mem` for the zero-testing construction. -/
lemma F_mem (H : Subgroup (Perm (ℕ → ℤ))) (hH : {incr} ⊆ (H : Set _) ∧ IsMinRec H) : F ∈ H := by
  have a01 := addTo01_mem H hH
  have a02 : addTo 0 2 ∈ H := by
    have := conj_mem H hH 1 2 a01; rwa [conj_addTo _ _ _ _ (by norm_num)] at this
  have a12 : addTo 1 2 ∈ H := by
    have := conj_mem H hH 0 1 a02; rwa [conj_addTo _ _ _ _ (by norm_num)] at this
  have a07 : addTo 0 7 ∈ H := by
    have := conj_mem H hH 1 7 a01; rwa [conj_addTo _ _ _ _ (by norm_num)] at this
  have a31 : addTo 3 1 ∈ H := by
    have := conj_mem H hH 0 3 a01; rwa [conj_addTo _ _ _ _ (by norm_num)] at this
  have a34 : addTo 3 4 ∈ H := by
    have := conj_mem H hH 1 4 a31; rwa [conj_addTo _ _ _ _ (by norm_num)] at this
  have a43 : addTo 4 3 ∈ H := by
    have := conj_mem H hH 3 4 a34; rwa [conj_addTo _ _ _ _ (by norm_num)] at this
  have i0 : incAt 0 ∈ H := incr_mem H hH
  have inc : ∀ j, incAt j ∈ H := fun j => by
    have := conj_mem H hH 0 j i0; rwa [conj_incAt] at this
  have hS : Sop ∈ H := H.mul_mem (H.mul_mem (H.inv_mem (IterE_mem H hH 3
    (H.mul_mem (sw_mem H hH 4 5) a43))) a43) a34
  unfold F
  refine H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem ?_ (inc 9))
    (IterE_mem H hH 3 hS)) (inc 7)) (inc 4)) (expo_mem H hH a12)) a02
  exact IterE_mem H hH 4 (H.mul_mem (sw_mem H hH 0 8) a07)

end OMA.P_mo_370703

theorem OMA.solution : type_of% @OMA.S_mo_370703.main := by
  refine ⟨OMA.P_mo_370703.F, ?_, ?_⟩
  · exact (Subgroup.mem_sInf).2 fun H hH => OMA.P_mo_370703.F_mem H hH
  · intro z
    open OMA.P_mo_370703 in
    have hN : z * z = ((z * z).toNat : ℤ) := (Int.toNat_of_nonneg (mul_self_nonneg z)).symm
    set N := (z * z).toNat with hNdef
    let s0 : ℕ → ℤ := fun i => if i = 0 then z else 0
    have e1 : addTo 0 2 s0 = update s0 2 z := by
      rw [addTo_apply _ _ _ (by norm_num)]; simp [s0]
    have e2 : expo (addTo 1 2) (update s0 2 z) = update (update s0 2 z) 3 (z * z) := by
      rw [expoMul]; simp [s0]
    set s4 := incAt 7 (incAt 4 (update (update s0 2 z) 3 (z * z))) with hs4
    have hs4' : s4 = update (update (update (update s0 2 z) 3 (z * z)) 4 1) 7 1 := by
      rw [hs4, incAt_apply, incAt_apply]; simp [s0]
    have e3 : IterE 3 Sop s4 = update s4 4 (2 ^ N * s4 4) :=
      iterS N s4 (by rw [hs4']; simp [hN]) (by rw [hs4']; simp [s0]) (by rw [hs4']; simp [s0])
        (by rw [hs4']; simp)
    set s6 := incAt 9 (update s4 4 (2 ^ N * s4 4)) with hs6
    have hfin := iterFinal s6 (by rw [hs6, incAt_apply, hs4']; simp [s0])
      (by rw [hs6, incAt_apply, hs4']; simp [s0]) (by rw [hs6, incAt_apply, hs4']; simp [s0])
    have hF : F s0 = IterE 4 (hOp 7 0 8) s6 := by
      simp only [F, Perm.mul_apply]; rw [e1, e2, ← hs4, e3]
    rw [hF, hfin.1, hfin.2]
    have h64 : s6 4 = 2 ^ N := by rw [hs6, incAt_apply, hs4']; simp [s0]
    have h60 : s6 0 = z := by rw [hs6, incAt_apply, hs4']; simp [s0]
    refine ⟨h60, ?_⟩
    rw [h64]
    by_cases hz : z = 0
    · subst hz; simp [N]
    · have hNpos : N ≠ 0 := by
        intro h0; apply hz
        have : z * z = 0 := by rw [hN, h0]; rfl
        exact mul_self_eq_zero.mp this
      obtain ⟨M, hM⟩ := Nat.exists_eq_succ_of_ne_zero hNpos
      rw [hM, pow_succ, if_neg hz]
      simp
