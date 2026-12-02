import OMAStatements.S_mo_319891
import Mathlib

namespace H319891
open OMA.S_mo_319891 Matrix

instance instLR (n : ℕ) : LieRing (Matrix (Fin n) (Fin n) ℚ) := LieRing.ofAssociativeRing
instance instLA (n : ℕ) : LieAlgebra ℚ (Matrix (Fin n) (Fin n) ℚ) := LieAlgebra.ofAssociativeAlgebra

def fT (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun r s => if (r : ℕ) = s + 1 then ((n : ℚ) - 1 - (s : ℕ)) else 0

def hT (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.diagonal fun r => ((n : ℚ) - 1 - 2 * (r : ℕ))

lemma eT_mul (n : ℕ) (B : Matrix (Fin n) (Fin n) ℚ) (r s : Fin n) :
    (eT n * B) r s = if h : (r : ℕ) + 1 < n then ((r : ℕ) + 1 : ℚ) * B ⟨r + 1, h⟩ s else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨r + 1, h⟩]
    · simp [eT]
    · intro b _ hb
      have : (r : ℕ) + 1 ≠ b := fun e => hb (Fin.ext e.symm)
      simp [eT, this]
    · simp
  · apply Finset.sum_eq_zero
    intro b _
    have : (r : ℕ) + 1 ≠ b := by omega
    simp [eT, this]

lemma mul_eT (n : ℕ) (B : Matrix (Fin n) (Fin n) ℚ) (r s : Fin n) :
    (B * eT n) r s = if h : 1 ≤ (s : ℕ) then ((s : ℕ) : ℚ) * B r ⟨s - 1, by omega⟩ else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨s - 1, by omega⟩]
    · simp [eT]
      rw [if_pos (by omega)]
      have : ((s - 1 : ℕ) : ℚ) + 1 = (s : ℕ) := by
        rw [Nat.cast_sub h]; ring
      rw [this, mul_comm]
    · intro b _ hb
      have : (b : ℕ) + 1 ≠ s := fun e => hb (Fin.ext (by simp; omega))
      simp [eT, this]
    · simp
  · apply Finset.sum_eq_zero
    intro b _
    have : (b : ℕ) + 1 ≠ s := by omega
    simp [eT, this]

lemma fT_mul (n : ℕ) (B : Matrix (Fin n) (Fin n) ℚ) (r s : Fin n) :
    (fT n * B) r s = if h : 1 ≤ (r : ℕ) then ((n : ℚ) - (r : ℕ)) * B ⟨r - 1, by omega⟩ s else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨r - 1, by omega⟩]
    · simp only [fT, Matrix.of_apply]
      rw [if_pos (by omega)]
      congr 1
      simp [Nat.cast_sub h]
    · intro b _ hb
      have : (r : ℕ) ≠ b + 1 := fun e => hb (Fin.ext (by simp; omega))
      simp [fT, this]
    · simp
  · apply Finset.sum_eq_zero
    intro b _
    have : (r : ℕ) ≠ b + 1 := by omega
    simp [fT, this]

lemma mul_fT (n : ℕ) (B : Matrix (Fin n) (Fin n) ℚ) (r s : Fin n) :
    (B * fT n) r s = if h : (s : ℕ) + 1 < n then B r ⟨s + 1, h⟩ * ((n : ℚ) - 1 - (s : ℕ)) else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨s + 1, h⟩]
    · simp [fT]
    · intro b _ hb
      have : (b : ℕ) ≠ s + 1 := fun e => hb (Fin.ext e)
      simp [fT, this]
    · simp
  · apply Finset.sum_eq_zero
    intro b _
    have : (b : ℕ) ≠ s + 1 := by omega
    simp [fT, this]

lemma lie_eq (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℚ) : ⁅A, B⁆ = A * B - B * A := Ring.lie_def A B

lemma e_f (n : ℕ) : ⁅eT n, fT n⁆ = hT n := by
  rw [lie_eq]; ext r s
  rw [Matrix.sub_apply, eT_mul, mul_eT]
  simp only [fT, eT, hT, Matrix.of_apply, Matrix.diagonal_apply]
  split_ifs <;> simp_all [Fin.ext_iff]
  · ring
  · have hn : (n:ℚ) = (s:ℕ)+1 := by exact_mod_cast (show n = (s:ℕ)+1 by omega)
    rw [hn]; ring
  · have hn : (n:ℚ) = 1 := by exact_mod_cast (show n = 1 by omega)
    rw [hn]; ring

lemma h_e (n : ℕ) : ⁅hT n, eT n⁆ = (2:ℕ) • eT n := by
  rw [lie_eq]; ext r s
  simp only [hT, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.sub_apply, eT, Matrix.of_apply, Matrix.smul_apply]
  split_ifs with h
  · simp; rw [← h]; push_cast; ring
  · simp

lemma h_f (n : ℕ) : ⁅hT n, fT n⁆ = -((2:ℕ) • fT n) := by
  rw [lie_eq]; ext r s
  simp only [hT, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.sub_apply, fT, Matrix.of_apply, Matrix.smul_apply, Matrix.neg_apply]
  split_ifs with h
  · simp; rw [h]; push_cast; ring
  · simp

lemma hT_ne (n : ℕ) (hn : 2 ≤ n) : hT n ≠ 0 := by
  intro H
  have := congrFun (congrFun H ⟨0, by omega⟩) ⟨0, by omega⟩
  simp [hT] at this
  have : (n:ℚ) = 1 := by linarith
  norm_cast at this; omega

lemma triple (n : ℕ) (hn : 2 ≤ n) : IsSl2Triple (hT n) (eT n) (fT n) where
  h_ne_zero := hT_ne n hn
  lie_e_f := e_f n
  lie_h_e_nsmul := h_e n
  lie_h_f_nsmul := h_f n

lemma fk_eq (n k : ℕ) : fk n k = Matrix.of fun (r s : Fin n) => if (r : ℕ) = s + k then ((Nat.choose (n - 1 - (s : ℕ)) k : ℕ) : ℚ) else 0 := by
  ext r s
  simp only [fk, Matrix.of_apply]
  split_ifs with h
  · congr 3; omega
  · rfl

lemma h_fk (n k : ℕ) : ⁅hT n, fk n k⁆ = (-(2 * k : ℚ)) • fk n k := by
  rw [lie_eq, fk_eq]; ext r s
  simp only [hT, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.sub_apply, Matrix.of_apply, Matrix.smul_apply]
  split_ifs with h
  · simp; rw [h]; push_cast; ring
  · simp

lemma f_fk (n k : ℕ) : ⁅fT n, fk n k⁆ = 0 := by
  rw [lie_eq, fk_eq]; ext r s
  rw [Matrix.sub_apply, fT_mul, mul_fT]
  simp only [Matrix.of_apply, Matrix.zero_apply]
  split_ifs <;> first | omega | simp_all
  rename_i h1 h2 h3
  obtain ⟨m, hm⟩ : ∃ m, n = m + 2 + (s : ℕ) := ⟨n - 2 - s, by omega⟩
  have e1 : n - 1 - (s : ℕ) = m + 1 := by omega
  have e2 : n - 1 - ((s : ℕ) + 1) = m := by omega
  have hk : k ≤ m := by omega
  rw [e1, e2]
  have := Nat.choose_mul_succ_eq m k
  have h4 : ((m.choose k * (m + 1) : ℕ) : ℚ) = (((m + 1).choose k * (m + 1 - k) : ℕ) : ℚ) := by rw [this]
  push_cast [Nat.cast_sub (show k ≤ m + 1 by omega)] at h4
  have hq : (n : ℚ) = m + 2 + (s : ℕ) := by exact_mod_cast hm
  rw [hq]
  linear_combination -h4

lemma fk_ne (n k : ℕ) (hk : k < n) : fk n k ≠ 0 := by
  intro H
  have := congrFun (congrFun H ⟨k, hk⟩) ⟨0, by omega⟩
  simp [fk] at this
  exact (Nat.choose_pos (by omega : k ≤ n - (k + 1) + k)).ne' this

lemma prim (n k : ℕ) (hn : 2 ≤ n) (hk : k < n) :
    (triple n hn).symm.HasPrimitiveVectorWith (fk n k) ((2 * k : ℕ) : ℚ) where
  ne_zero := fk_ne n k hk
  lie_h := by rw [neg_lie, h_fk]; push_cast; rw [neg_smul, neg_neg]
  lie_e := f_fk n k

lemma toEnd_pow (n : ℕ) (i : ℕ) (M : Matrix (Fin n) (Fin n) ℚ) :
    ((LieModule.toEnd ℚ (Matrix (Fin n) (Fin n) ℚ) (Matrix (Fin n) (Fin n) ℚ) (eT n)) ^ i) M =
      (fun M => br (eT n) M)^[i] M := by
  rw [Module.End.pow_apply]
  congr 1

lemma ad_ne (n k : ℕ) (hn : 2 ≤ n) (hk : k < n) (i : ℕ) (hi : i ≤ 2 * k) :
    (fun M => br (eT n) M)^[i] (fk n k) ≠ 0 := by
  rw [← toEnd_pow]
  exact (prim n k hn hk).pow_toEnd_f_ne_zero_of_eq_nat rfl hi

lemma ad_eq (n k : ℕ) (hn : 2 ≤ n) (hk : k < n) :
    (fun M => br (eT n) M)^[2 * k + 1] (fk n k) = 0 := by
  rw [← toEnd_pow]
  exact (prim n k hn hk).pow_toEnd_f_eq_zero_of_eq_nat rfl

def Supp {n : ℕ} (d : ℤ) (M : Matrix (Fin n) (Fin n) ℚ) : Prop :=
  ∀ r s : Fin n, ((s : ℕ) : ℤ) ≠ (r : ℕ) + d → M r s = 0

lemma supp_br {n : ℕ} (d : ℤ) (M : Matrix (Fin n) (Fin n) ℚ) (h : Supp d M) :
    Supp (d + 1) (br (eT n) M) := by
  intro r s hrs
  simp only [br, Matrix.sub_apply, eT_mul, mul_eT]
  have e1 : ∀ hh, M ⟨r+1, hh⟩ s = 0 := fun hh => h _ _ (by simp; omega)
  have e2 : ∀ (hh : 1 ≤ (s:ℕ)), M r ⟨s-1, by omega⟩ = 0 := fun hh => h _ _ (by simp; omega)
  split_ifs <;> first | simp [e1, e2 ‹1 ≤ (s:ℕ)›] | simp [e1]

lemma supp_fk (n k : ℕ) : Supp (-(k : ℤ)) (fk n k) := by
  intro r s hrs
  simp only [fk, Matrix.of_apply]
  rw [if_neg (by omega)]

lemma supp_iter (n k m : ℕ) : Supp (-(k : ℤ) + m) ((fun M => br (eT n) M)^[m] (fk n k)) := by
  induction m with
  | zero => simpa using supp_fk n k
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have := supp_br _ _ ih
    convert this using 1
    push_cast; ring

def sd (n d : ℕ) (z : ℕ → ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun r s => if (s : ℕ) = r + d then z r else 0

lemma br_sd (n d : ℕ) (z : ℕ → ℚ) :
    br (eT n) (sd n d z) = sd n (d + 1) (fun r => (r + 1) * z (r + 1) - z r * (r + d + 1)) := by
  ext r s
  simp only [br, Matrix.sub_apply, eT_mul, mul_eT]
  simp only [sd, Matrix.of_apply]
  split_ifs <;> first | omega | (simp_all; done) | skip
  have hs : ((s:ℕ):ℚ) = (r:ℕ) + d + 1 := by exact_mod_cast (show (s:ℕ) = r + d + 1 by omega)
  rw [hs]; ring

lemma sd_of_supp (n d : ℕ) (M : Matrix (Fin n) (Fin n) ℚ) (h : Supp (d : ℤ) M) :
    M = sd n d (fun r => if hh : r + d < n then M ⟨r, by omega⟩ ⟨r + d, hh⟩ else 0) := by
  ext r s
  simp only [sd, Matrix.of_apply]
  split_ifs with h1 h2
  · have : s = ⟨r + d, h2⟩ := Fin.ext h1
    subst this; rfl
  · omega
  · exact h r s (by omega)

/-- uniqueness: kernel of ad e on a superdiagonal is detected by the corner entry -/
lemma ker_unique (n d : ℕ) (z : ℕ → ℚ) (hz : br (eT n) (sd n d z) = 0) (h0 : z 0 = 0) :
    ∀ r, r + d < n → z r = 0 := by
  intro r
  induction r with
  | zero => intro _; exact h0
  | succ r ih =>
    intro hr
    have := congrFun (congrFun hz ⟨r, by omega⟩) ⟨r + d + 1, by omega⟩
    rw [br_sd] at this
    simp only [sd, Matrix.of_apply, Matrix.zero_apply] at this
    rw [if_pos (by show r + d + 1 = r + (d + 1); omega), ih (by omega)] at this
    have hr1 : ((r : ℚ) + 1) ≠ 0 := by positivity
    simpa [hr1] using this

def Wd (n d : ℕ) : Matrix (Fin n) (Fin n) ℚ := sd n d (fun r => ((r + d).choose d : ℚ))

def Pd (n d : ℕ) : Matrix (Fin n) (Fin n) ℚ := sd n d (fun r => (r : ℚ) * ((r + d).choose d : ℚ))

lemma idA (r d : ℕ) : ((r + d).choose d : ℚ) * (r + d + 1) = ((r + d + 1).choose d : ℚ) * (r + 1) := by
  have := Nat.choose_mul_succ_eq (r + d) d
  have h2 : r + d + 1 - d = r + 1 := by omega
  rw [h2] at this
  exact_mod_cast this

lemma idB (r d : ℕ) : ((r + d + 1).choose (d + 1) : ℚ) * (d + 1) = ((r + d + 1).choose d : ℚ) * (r + 1) := by
  have := Nat.choose_succ_right_eq (r + d + 1) d
  have h2 : r + d + 1 - d = r + 1 := by omega
  rw [h2] at this
  exact_mod_cast this

lemma br_W (n d : ℕ) : br (eT n) (Wd n d) = 0 := by
  rw [Wd, br_sd]
  have : (fun r : ℕ => ((r : ℚ) + 1) * (((r + 1 + d).choose d : ℕ) : ℚ) - (((r + d).choose d : ℕ) : ℚ) * (r + d + 1)) = fun _ => 0 := by
    funext r
    have := idA r d
    rw [show r + 1 + d = r + d + 1 by omega]
    push_cast at this ⊢
    linear_combination -this
  ext a b
  simp only [sd, Matrix.of_apply, Matrix.zero_apply] at *
  split_ifs
  · exact congrFun this a
  · rfl

lemma br_P (n d : ℕ) : br (eT n) (Pd n d) = ((d : ℚ) + 1) • Wd n (d + 1) := by
  rw [Pd, br_sd]
  ext a b
  simp only [sd, Wd, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs
  · have h1 := idA a d
    have h2 := idB a d
    rw [show (a : ℕ) + 1 + d = a + d + 1 by omega, show (a : ℕ) + (d + 1) = a + d + 1 by omega]
    push_cast at h1 h2 ⊢
    linear_combination (-(a : ℚ)) * h1 - h2
  · simp

lemma tr_br {n : ℕ} (A B C : Matrix (Fin n) (Fin n) ℚ) :
    Matrix.trace (br A B * C) = - Matrix.trace (B * br A C) := by
  simp only [br, sub_mul, mul_sub, Matrix.trace_sub, Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm A (B * C), Matrix.mul_assoc]
  ring

lemma sd_mul (n a b : ℕ) (z w : ℕ → ℚ) :
    sd n a z * sd n b w = sd n (a + b) (fun r => z r * w (r + a)) := by
  ext r s
  rw [Matrix.mul_apply]
  simp only [sd, Matrix.of_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨r + a, by omega⟩]
    · simp; intro; omega
    · intro t _ ht
      have : (t : ℕ) ≠ r + a := fun e => ht (Fin.ext e)
      simp [this]
    · simp
  · apply Finset.sum_eq_zero
    intro t _
    split_ifs <;> first | omega | simp

lemma tr_E (n : ℕ) (hn : 2 ≤ n) (Z : Matrix (Fin n) (Fin n) ℚ) :
    Matrix.trace (fk n (n - 1) * Z) = Z ⟨0, by omega⟩ ⟨n - 1, by omega⟩ := by
  rw [Matrix.trace, Finset.sum_eq_single ⟨n - 1, by omega⟩]
  · rw [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_eq_single ⟨0, by omega⟩]
    · simp [fk]
      rw [show n - (n - 1 + 1) + (n - 1) = n - 1 by omega]
      simp
    · intro t _ ht
      have : (t : ℕ) ≠ 0 := fun e => ht (Fin.ext e)
      simp [fk]; intro; omega
    · simp
  · intro r _ hr
    have : (r : ℕ) ≠ n - 1 := fun e => hr (Fin.ext e)
    rw [Matrix.diag_apply, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro t _
    simp [fk]; intro; omega
  · simp

lemma supp_sd (n d : ℕ) (z : ℕ → ℚ) : Supp (d : ℤ) (sd n d z) := by
  intro r s h
  simp only [sd, Matrix.of_apply]
  rw [if_neg (by omega)]

lemma supp_sub {n : ℕ} (d : ℤ) (M M' : Matrix (Fin n) (Fin n) ℚ) (h : Supp d M) (h' : Supp d M') :
    Supp d (M - M') := by
  intro r s hrs
  simp [h r s hrs, h' r s hrs]

lemma supp_add {n : ℕ} (d : ℤ) (M M' : Matrix (Fin n) (Fin n) ℚ) (h : Supp d M) (h' : Supp d M') :
    Supp d (M + M') := by
  intro r s hrs
  simp [h r s hrs, h' r s hrs]

lemma supp_smul {n : ℕ} (d : ℤ) (c : ℚ) (M : Matrix (Fin n) (Fin n) ℚ) (h : Supp d M) :
    Supp d (c • M) := by
  intro r s hrs
  simp [h r s hrs]

lemma br_sub {n : ℕ} (A M M' : Matrix (Fin n) (Fin n) ℚ) : br A (M - M') = br A M - br A M' := by
  simp only [br, mul_sub, sub_mul]; abel

lemma br_add {n : ℕ} (A M M' : Matrix (Fin n) (Fin n) ℚ) : br A (M + M') = br A M + br A M' := by
  simp only [br, mul_add, add_mul]; abel

lemma br_smul {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℚ) (c : ℚ) : br A (c • M) = c • br A M := by
  simp only [br, Matrix.mul_smul, Matrix.smul_mul, smul_sub]

lemma uniq (n d : ℕ) (hd : d < n) (M M' : Matrix (Fin n) (Fin n) ℚ) (hM : Supp (d : ℤ) M)
    (hM' : Supp (d : ℤ) M') (hb : br (eT n) M = br (eT n) M')
    (h0 : M ⟨0, by omega⟩ ⟨d, hd⟩ = M' ⟨0, by omega⟩ ⟨d, hd⟩) : M = M' := by
  have hN := sd_of_supp n d (M - M') (supp_sub _ _ _ hM hM')
  set z := (fun r => if hh : r + d < n then (M - M') ⟨r, by omega⟩ ⟨r + d, hh⟩ else 0) with hz
  have hk := ker_unique n d z (by rw [← hN, br_sub, hb, sub_self]) (by
    simp only [hz]; rw [dif_pos (by omega)]; simp [h0])
  rw [← sub_eq_zero, hN]
  ext r s
  simp only [sd, Matrix.of_apply, Matrix.zero_apply]
  split_ifs with h
  · exact hk r (by omega)
  · rfl

def it (n k m : ℕ) : Matrix (Fin n) (Fin n) ℚ := (fun M => br (eT n) M)^[m] (fk n k)

lemma it_succ (n k m : ℕ) : it n k (m + 1) = br (eT n) (it n k m) := by
  simp only [it]; rw [Function.iterate_succ_apply']

lemma supp_it (n k m : ℕ) (h : k ≤ m) : Supp ((m - k : ℕ) : ℤ) (it n k m) := by
  have := supp_iter n k m
  convert this using 1
  · push_cast [h]; ring
  · rfl

lemma Yp (n k : ℕ) (hn : 2 ≤ n) (hk : k < n) :
    it n k (2 * k) = (it n k (2 * k) ⟨0, by omega⟩ ⟨k, hk⟩) • Wd n k := by
  apply uniq n k hk
  · have := supp_it n k (2 * k) (by omega)
    rwa [show 2 * k - k = k by omega] at this
  · exact supp_smul _ _ _ (supp_sd _ _ _)
  · rw [← it_succ, br_smul, br_W, smul_zero]
    exact ad_eq n k hn hk
  · simp [Wd, sd]

lemma Ym (n d : ℕ) (hn : 2 ≤ n) (hd : d + 1 < n) :
    it n (d + 1) (2 * d + 1) =
      ((it n (d + 1) (2 * (d + 1)) ⟨0, by omega⟩ ⟨d + 1, hd⟩) / ((d : ℚ) + 1)) • Pd n d +
      (it n (d + 1) (2 * d + 1) ⟨0, by omega⟩ ⟨d, by omega⟩) • Wd n d := by
  apply uniq n d (by omega)
  · have := supp_it n (d + 1) (2 * d + 1) (by omega)
    rwa [show 2 * d + 1 - (d + 1) = d by omega] at this
  · exact supp_add _ _ _ (supp_smul _ _ _ (supp_sd _ _ _)) (supp_smul _ _ _ (supp_sd _ _ _))
  · rw [← it_succ, br_add, br_smul, br_smul, br_W, smul_zero, add_zero, br_P, smul_smul,
      show 2 * d + 1 + 1 = 2 * (d + 1) by ring]
    conv_lhs => rw [Yp n (d + 1) hn hd]
    congr 1
    field_simp
  · simp [Wd, Pd, sd]

lemma tr_fW_pos (n j : ℕ) (hj : j < n) : 0 < Matrix.trace (fk n j * Wd n j) := by
  rw [Matrix.trace]
  have hnn : ∀ r : Fin n, 0 ≤ (fk n j * Wd n j) r r := by
    intro r
    rw [Matrix.mul_apply]
    apply Finset.sum_nonneg
    intro t _
    simp only [fk, Wd, sd, Matrix.of_apply]
    split_ifs <;> positivity
  apply lt_of_lt_of_le _ (Finset.single_le_sum (fun r _ => hnn r) (Finset.mem_univ ⟨j, hj⟩))
  rw [Matrix.mul_apply]
  have hnn2 : ∀ t : Fin n, 0 ≤ fk n j ⟨j, hj⟩ t * Wd n j t ⟨j, hj⟩ := by
    intro t
    simp only [fk, Wd, sd, Matrix.of_apply]
    split_ifs <;> positivity
  apply lt_of_lt_of_le _ (Finset.single_le_sum (fun t _ => hnn2 t) (Finset.mem_univ ⟨0, by omega⟩))
  simp only [fk, Wd, sd, Matrix.of_apply]
  rw [if_pos (by simp), if_pos (by simp)]
  have := Nat.choose_pos (show j ≤ n - (j + 1) + j by omega)
  have h2 := Nat.choose_pos (show j ≤ 0 + j by omega)
  positivity

lemma tr_LHS (n : ℕ) (hn : 2 ≤ n) (Y W : Matrix (Fin n) (Fin n) ℚ) :
    Matrix.trace (br (fk n (n - 1)) Y * W) =
      (Y * W) ⟨0, by omega⟩ ⟨n - 1, by omega⟩ - (W * Y) ⟨0, by omega⟩ ⟨n - 1, by omega⟩ := by
  rw [br, sub_mul, Matrix.trace_sub, Matrix.mul_assoc, Matrix.mul_assoc, tr_E n hn,
    Matrix.trace_mul_comm Y, Matrix.mul_assoc, tr_E n hn]

lemma tr_adW {n : ℕ} (X W : Matrix (Fin n) (Fin n) ℚ) (hW : br (eT n) W = 0) :
    Matrix.trace (br (eT n) X * W) = 0 := by
  rw [tr_br, hW, Matrix.mul_zero, Matrix.trace_zero, neg_zero]

lemma v_eq (n l i : ℕ) (h : i ≤ l) : v n l (-(i : ℤ)) = it n l (l - i) := by
  simp only [v, it]
  congr 1
  omega

lemma coefA (n i : ℕ) (hi1 : 1 ≤ i) (hi : i ≤ n - 1) (a : ℕ → ℚ) (h : Exp1 n i a) :
    a i * Matrix.trace (fk n i * Wd n i) =
      Matrix.trace (br (fk n (n - 1)) (v n (n - i) ((n : ℤ) - 1 - i)) * Wd n i) := by
  rw [h, Finset.sum_mul, Matrix.trace_sum, Finset.sum_eq_single i]
  · rw [v_eq n i i le_rfl, Nat.sub_self, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    rfl
  · intro l hl hne
    have hl' := Finset.mem_Icc.mp hl
    rw [v_eq n l i hl'.1, show l - i = (l - i - 1) + 1 by omega, it_succ, Matrix.smul_mul,
      Matrix.trace_smul, tr_adW _ _ (br_W n i), smul_zero]
  · intro hh; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hi⟩) hh

def Wp (n j : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.trace (fk n j * Wd n j) • Pd n j - Matrix.trace (fk n j * Pd n j) • Wd n j

lemma br_Wp (n j : ℕ) : br (eT n) (Wp n j) =
    (Matrix.trace (fk n j * Wd n j) * ((j : ℚ) + 1)) • Wd n (j + 1) := by
  rw [Wp, br_sub, br_smul, br_smul, br_P, br_W, smul_zero, sub_zero, smul_smul]

lemma tr_f_Wp (n j : ℕ) : Matrix.trace (fk n j * Wp n j) = 0 := by
  rw [Wp, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
    Matrix.trace_smul, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]

lemma coefB (n j : ℕ) (hi : j + 1 ≤ n - 1) (b : ℕ → ℚ) (h : Exp2 n (j + 1) b) :
    b (j + 1) * (-(Matrix.trace (fk n j * Wd n j) * ((j : ℚ) + 1)) *
        Matrix.trace (fk n (j + 1) * Wd n (j + 1))) =
      Matrix.trace (br (fk n (n - 1)) (v n (n - (j + 1)) ((n : ℤ) - (j + 1 : ℕ))) * Wp n j) := by
  rw [h, Finset.sum_mul, Matrix.trace_sum, Finset.sum_eq_single (j + 1)]
  · rw [show -(((j + 1 : ℕ) : ℤ) - 1) = -(j : ℤ) by push_cast; ring, v_eq n (j + 1) j (by omega),
      show j + 1 - j = 0 + 1 by omega, it_succ, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      tr_br, br_Wp, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    simp only [it, Function.iterate_zero, id]
    ring
  · intro l hl hne
    have hl' := Finset.mem_Icc.mp hl
    rw [show -(((j + 1 : ℕ) : ℤ) - 1) = -(j : ℤ) by push_cast; ring, v_eq n l j (by omega)]
    rcases Nat.lt_or_ge l (j + 1) with hlt | hge
    · have : l = j := by omega
      subst this
      rw [Nat.sub_self, Matrix.smul_mul, Matrix.trace_smul]
      simp only [it, Function.iterate_zero, id]
      rw [tr_f_Wp, smul_zero]
    · rw [show l - j = (l - (j + 1) - 1 + 1) + 1 by omega, it_succ, Matrix.smul_mul,
        Matrix.trace_smul, tr_br, br_Wp, Matrix.mul_smul, Matrix.trace_smul, it_succ,
        tr_adW _ _ (br_W n (j + 1)), smul_zero, neg_zero, smul_zero]
  · intro hh; exact absurd (Finset.mem_Icc.mpr ⟨by omega, hi⟩) hh

lemma sd_comb (n d : ℕ) (p q : ℚ) (z w : ℕ → ℚ) :
    p • sd n d z + q • sd n d w = sd n d (fun r => p * z r + q * w r) := by
  ext r s; simp only [sd, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> ring

lemma sd_comb' (n d : ℕ) (p q : ℚ) (z w : ℕ → ℚ) :
    p • sd n d z - q • sd n d w = sd n d (fun r => p * z r - q * w r) := by
  ext r s; simp only [sd, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> ring

lemma sd_at (n d : ℕ) (z : ℕ → ℚ) (h1 : 0 < n) (h2 : n - 1 = d) :
    sd n d z ⟨0, h1⟩ ⟨n - 1, by omega⟩ = z 0 := by
  simp only [sd, Matrix.of_apply]; rw [if_pos (by simp; omega)]

lemma val1 (d j : ℕ) (c y0 : ℚ) :
    let n := d + j + 2
    Matrix.trace (br (fk n (n - 1)) ((c / ((d : ℚ) + 1)) • Pd n d + y0 • Wd n d) * Wd n (j + 1)) =
      -(c / ((d : ℚ) + 1)) * ((j : ℚ) + 1) * ((d + j + 1).choose d : ℚ) := by
  intro n
  rw [tr_LHS n (by omega), Pd, Wd, sd_comb, Wd, sd_mul, sd_mul, sd_at _ _ _ _ (by omega),
    sd_at _ _ _ _ (by omega)]
  simp only [Nat.cast_zero, zero_mul, zero_add, mul_one, Nat.choose_self, Nat.cast_one, one_mul]
  have e1 : (d + (j + 1)).choose (j + 1) = (d + j + 1).choose d := by
    rw [Nat.choose_symm_add.symm]; ring_nf
  rw [e1, show j + 1 + d = d + j + 1 by ring]
  push_cast
  ring

lemma val2 (d j : ℕ) (c : ℚ) :
    let n := d + j + 2
    Matrix.trace (br (fk n (n - 1)) (c • Wd n (d + 1)) * Wp n j) =
      c * (Matrix.trace (fk n j * Wd n j) * ((d : ℚ) + 1) * ((d + j + 1).choose j : ℚ)) := by
  intro n
  rw [Wp]
  generalize Matrix.trace (fk n j * Wd n j) = α
  generalize Matrix.trace (fk n j * Pd n j) = β
  rw [br_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, tr_LHS n (by omega)]
  simp only [Pd, Wd]
  rw [sd_comb', sd_mul, sd_mul, sd_at _ _ _ _ (by omega), sd_at _ _ _ _ (by omega)]
  congr 1
  simp only [Nat.cast_zero, zero_add, mul_one, Nat.choose_self, Nat.cast_one, one_mul, zero_mul]
  have e1 : (j + (d + 1)).choose (d + 1) = (d + j + 1).choose j := by
    rw [Nat.choose_symm_add.symm]; ring_nf
  rw [e1, show d + 1 + j = d + j + 1 by ring]
  push_cast
  ring

lemma pos_part (d j : ℕ) (a b : ℕ → ℚ) (ha : Exp1 (d + j + 2) (j + 1) a)
    (hb : Exp2 (d + j + 2) (j + 1) b) : 0 < a (j + 1) * b (j + 1) := by
  set n := d + j + 2 with hn
  have hA := coefA n (j + 1) (by omega) (by omega) a ha
  have hB := coefB n j (by omega) b hb
  have v1 : v n (n - (j + 1)) ((n : ℤ) - 1 - (j + 1 : ℕ)) = it n (d + 1) (2 * d + 1) := by
    simp only [v, it, hn]; congr 2 <;> omega
  have v2 : v n (n - (j + 1)) ((n : ℤ) - (j + 1 : ℕ)) = it n (d + 1) (2 * (d + 1)) := by
    simp only [v, it, hn]; congr 2 <;> omega
  rw [v1, Ym n d (by omega) (by omega), val1] at hA
  rw [v2, Yp n (d + 1) (by omega) (by omega), val2] at hB
  set c := it n (d + 1) (2 * (d + 1)) ⟨0, by omega⟩ ⟨d + 1, by omega⟩ with hc
  have hc0 : c ≠ 0 := by
    intro h0
    have := Yp n (d + 1) (by omega) (by omega)
    rw [← hc, h0, zero_smul] at this
    exact ad_ne n (d + 1) (by omega) (by omega) (2 * (d + 1)) le_rfl this
  have hT := tr_fW_pos n (j + 1) (by omega)
  have hα := tr_fW_pos n j (by omega)
  set T := Matrix.trace (fk n (j + 1) * Wd n (j + 1))
  set α := Matrix.trace (fk n j * Wd n j)
  have C1 : (0 : ℚ) < ((d + j + 1).choose d : ℚ) := by exact_mod_cast Nat.choose_pos (by omega)
  have C2 : (0 : ℚ) < ((d + j + 1).choose j : ℚ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hd : (0 : ℚ) < (d : ℚ) + 1 := by positivity
  have hj : (0 : ℚ) < (j : ℚ) + 1 := by positivity
  have hcc : 0 < c ^ 2 := by positivity
  have key : a (j + 1) * b (j + 1) * T ^ 2 =
      c ^ 2 * ((d + j + 1).choose d : ℚ) * ((d + j + 1).choose j : ℚ) := by
    have e : a (j + 1) * T * (b (j + 1) * (-(α * ((j : ℚ) + 1)) * T)) =
        (-(c / ((d : ℚ) + 1)) * ((j : ℚ) + 1) * ((d + j + 1).choose d : ℚ)) *
          (c * (α * ((d : ℚ) + 1) * ((d + j + 1).choose j : ℚ))) := by rw [hA, hB]
    field_simp at e
    linear_combination -e
  have hpos : 0 < T ^ 2 := by positivity
  have : 0 < c ^ 2 * ((d + j + 1).choose d : ℚ) * ((d + j + 1).choose j : ℚ) := by
    positivity
  rw [← key] at this
  exact pos_of_mul_pos_left this hpos.le

lemma tr_br0 {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℚ) : Matrix.trace (br A B) = 0 := by
  simp [br, Matrix.trace_sub, Matrix.trace_mul_comm A B]

lemma iter_zero (n p : ℕ) : (fun M => br (eT n) M)^[p] 0 = 0 := by
  induction p with
  | zero => rfl
  | succ p ih => rw [Function.iterate_succ_apply', ih]; simp [br]

lemma it_add (n k a b : ℕ) : (fun M => br (eT n) M)^[a] (it n k b) = it n k (a + b) := by
  simp only [it]; rw [← Function.iterate_add_apply]

lemma it_big (n k : ℕ) (hn : 2 ≤ n) (hk : k < n) (p : ℕ) (hp : 2 * k + 1 ≤ p) : it n k p = 0 := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + (2 * k + 1) := ⟨p - (2 * k + 1), by omega⟩
  rw [← it_add, show it n k (2 * k + 1) = 0 from ad_eq n k hn hk, iter_zero]

lemma tri (n m lo N : ℕ) (hn : 2 ≤ n) (hlo : m ≤ lo) (hN : lo + N ≤ n) (c : Fin N → ℚ)
    (h : ∑ t, c t • it n (lo + t) (lo + t - m) = 0) : ∀ t, c t = 0 := by
  by_contra hne
  push_neg at hne
  set s := Finset.univ.filter (fun t => c t ≠ 0) with hsdef
  have hs : s.Nonempty := let ⟨t, ht⟩ := hne; ⟨t, by simp [s, ht]⟩
  set t0 := s.max' hs with ht0def
  have ht0 : c t0 ≠ 0 := (Finset.mem_filter.mp (s.max'_mem hs)).2
  have hmax : ∀ t, t0 < t → c t = 0 := fun t ht => by
    by_contra hc
    exact absurd (s.le_max' t (by simp [s, hc])) (not_le.mpr ht)
  have := congrArg ((LieModule.toEnd ℚ (Matrix (Fin n) (Fin n) ℚ) (Matrix (Fin n) (Fin n) ℚ) (eT n)) ^ (lo + (t0 : ℕ) + m)) h
  rw [map_sum, map_zero, Finset.sum_eq_single t0] at this
  · rw [map_smul, toEnd_pow, it_add, show lo + (t0 : ℕ) + m + (lo + (t0 : ℕ) - m) = 2 * (lo + t0) by omega] at this
    exact ad_ne n (lo + t0) hn (by omega) _ le_rfl ((smul_eq_zero.mp this).resolve_left ht0)
  · intro t _ htne
    rcases lt_or_gt_of_ne htne with hlt | hgt
    · have hlt' : (t : ℕ) < t0 := hlt
      rw [map_smul, toEnd_pow, it_add, it_big n (lo + t) hn (by omega) _ (by omega), smul_zero]
    · rw [hmax t hgt, zero_smul, map_zero]
  · simp

def pr (n m N : ℕ) (h : m + N ≤ n) : Matrix (Fin n) (Fin n) ℚ →ₗ[ℚ] (Fin N → ℚ) where
  toFun X t := X ⟨t + m, by omega⟩ ⟨t, by omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma pr_inj (n m : ℕ) (hm : m < n) (h : m + (n - max m 1) ≤ n) (X : Matrix (Fin n) (Fin n) ℚ)
    (hX : Supp (-(m : ℤ)) X) (htr : Matrix.trace X = 0) (h0 : pr n m (n - max m 1) h X = 0) :
    X = 0 := by
  have low : ∀ r s : Fin n, (s : ℕ) < n - max m 1 → X r s = 0 := by
    intro r s hs
    by_cases hrs : (r : ℕ) = s + m
    · have := congrFun h0 ⟨s, hs⟩
      simp only [pr, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
      have e : r = ⟨(s : ℕ) + m, by omega⟩ := Fin.ext hrs
      rw [e]; exact this
    · exact hX r s (by omega)
  ext r s
  rw [Matrix.zero_apply]
  by_cases hs : (s : ℕ) < n - max m 1
  · exact low r s hs
  · by_cases hrs : (r : ℕ) = s + m
    · have hm0 : m = 0 := by omega
      subst hm0
      have hr : r = s := Fin.ext (by omega)
      subst hr
      rw [Matrix.trace, Finset.sum_eq_single r] at htr
      · exact htr
      · intro b _ hb
        apply low
        have : (b : ℕ) ≠ r := fun e => hb (Fin.ext e)
        omega
      · simp
    · exact hX r s (by omega)

lemma supp_sum {n : ℕ} (d : ℤ) {ι : Type} (s : Finset ι) (f : ι → Matrix (Fin n) (Fin n) ℚ)
    (h : ∀ i ∈ s, Supp d (f i)) : Supp d (∑ i ∈ s, f i) := by
  intro r s' hrs
  rw [Matrix.sum_apply]
  exact Finset.sum_eq_zero fun i hi => h i hi r s' hrs

lemma trace_of_supp {n : ℕ} (d : ℤ) (hd : d ≠ 0) (X : Matrix (Fin n) (Fin n) ℚ) (hX : Supp d X) :
    Matrix.trace X = 0 := by
  rw [Matrix.trace]
  exact Finset.sum_eq_zero fun i _ => hX i i (by omega)

lemma span_exists (n m : ℕ) (hn : 2 ≤ n) (hm : m ≤ n - 1) (X : Matrix (Fin n) (Fin n) ℚ)
    (hX : Supp (-(m : ℤ)) X) (htr : Matrix.trace X = 0) :
    ∃ a : ℕ → ℚ, X = ∑ l ∈ Finset.Icc (max m 1) (n - 1), a l • v n l (-(m : ℤ)) := by
  have hl1 : m ≤ max m 1 := le_max_left _ _
  have hl2 : 1 ≤ max m 1 := le_max_right _ _
  have hl3 : max m 1 ≤ n - 1 := max_le hm (by omega)
  have hh : m + (n - max m 1) ≤ n := by omega
  let g : Fin (n - max m 1) → Matrix (Fin n) (Fin n) ℚ := fun t => it n (max m 1 + t) (max m 1 + t - m)
  have hg : ∀ t, Supp (-(m : ℤ)) (g t) ∧ Matrix.trace (g t) = 0 := by
    intro t
    have ht := t.isLt
    have hs : Supp (-(m : ℤ)) (g t) := by
      have := supp_iter n (max m 1 + t) (max m 1 + t - m)
      convert this using 1
      · push_cast [show m ≤ max m 1 + (t : ℕ) by omega]
        ring
      · rfl
    refine ⟨hs, ?_⟩
    by_cases hm0 : m = 0
    · subst hm0
      simp only [g]
      rw [show max 0 1 + (t : ℕ) - 0 = (max 0 1 + (t : ℕ) - 1) + 1 by omega, it_succ]
      exact tr_br0 _ _
    · exact trace_of_supp _ (by omega) _ hs
  have hS : ∀ c : Fin (n - max m 1) → ℚ, Supp (-(m : ℤ)) (∑ t, c t • g t) ∧
      Matrix.trace (∑ t, c t • g t) = 0 := by
    intro c
    refine ⟨supp_sum _ _ _ fun t _ => supp_smul _ _ _ (hg t).1, ?_⟩
    rw [Matrix.trace_sum]
    exact Finset.sum_eq_zero fun t _ => by rw [Matrix.trace_smul, (hg t).2, smul_zero]
  have hind : LinearIndependent ℚ (fun t => pr n m (n - max m 1) hh (g t)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : pr n m (n - max m 1) hh (∑ t, c t • g t) = 0 := by
      rw [map_sum]; simpa only [map_smul] using hc
    have hz := pr_inj n m (by omega) hh _ (hS c).1 (hS c).2 hsum
    exact tri n m (max m 1) (n - max m 1) hn hl1 (by omega) c hz
  have hspan := hind.span_eq_top_of_card_eq_finrank' (by simp)
  have hmem : pr n m (n - max m 1) hh X ∈
      Submodule.span ℚ (Set.range fun t => pr n m (n - max m 1) hh (g t)) := by
    rw [hspan]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hmem
  have hX' : X = ∑ t, c t • g t := by
    have := pr_inj n m (by omega) hh (X - ∑ t, c t • g t) (supp_sub _ _ _ hX (hS c).1)
      (by rw [Matrix.trace_sub, htr, (hS c).2, sub_zero])
      (by rw [map_sub, map_sum]; simp only [map_smul]; rw [hc, sub_self])
    exact sub_eq_zero.mp this
  refine ⟨fun l => if h : max m 1 ≤ l ∧ l - max m 1 < n - max m 1 then c ⟨l - max m 1, h.2⟩ else 0, ?_⟩
  rw [hX']
  refine Finset.sum_bij (fun (t : Fin (n - max m 1)) _ => max m 1 + (t : ℕ)) ?_ ?_ ?_ ?_
  · intro t _
    have := t.isLt
    simp only [Finset.mem_Icc]; omega
  · intro t _ t' _ h
    exact Fin.ext (by omega)
  · intro l hl
    simp only [Finset.mem_Icc] at hl
    exact ⟨⟨l - max m 1, by omega⟩, Finset.mem_univ _, by simp; omega⟩
  · intro t _
    have := t.isLt
    simp only [g]
    rw [dif_pos ⟨by omega, by omega⟩, v_eq n _ m (by omega)]
    congr 2
    exact Fin.ext (by simp)

lemma supp_mul {n : ℕ} (a b : ℤ) (A B : Matrix (Fin n) (Fin n) ℚ) (hA : Supp a A) (hB : Supp b B) :
    Supp (a + b) (A * B) := by
  intro r s hrs
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro t _
  by_cases h1 : ((t : ℕ) : ℤ) = (r : ℕ) + a
  · rw [hB t s (by omega), mul_zero]
  · rw [hA r t h1, zero_mul]

lemma supp_brm {n : ℕ} (a b : ℤ) (A B : Matrix (Fin n) (Fin n) ℚ) (hA : Supp a A) (hB : Supp b B) :
    Supp (a + b) (br A B) := by
  have h2 := supp_mul b a B A hB hA
  rw [add_comm b a] at h2
  exact supp_sub _ _ _ (supp_mul a b A B hA hB) h2

lemma supp_v (n k : ℕ) (j : ℤ) (hj : 0 ≤ (k : ℤ) + j) : Supp j (v n k j) := by
  have := supp_iter n k (k + j).toNat
  rw [Int.toNat_of_nonneg hj] at this
  simp only [v]
  convert this using 1
  ring

lemma exists1 (n i : ℕ) (hn : 2 ≤ n) (hi1 : 1 ≤ i) (hi : i ≤ n - 1) : ∃ a, Exp1 n i a := by
  have hX : Supp (-(i : ℤ)) (br (fk n (n - 1)) (v n (n - i) ((n : ℤ) - 1 - i))) := by
    have := supp_brm _ _ _ _ (supp_fk n (n - 1)) (supp_v n (n - i) ((n : ℤ) - 1 - i) (by omega))
    convert this using 1
    push_cast [show 1 ≤ n by omega]
    ring
  obtain ⟨a, ha⟩ := span_exists n i hn hi _ hX (tr_br0 _ _)
  rw [max_eq_left hi1] at ha
  exact ⟨a, ha⟩

lemma exists2 (n i : ℕ) (hn : 2 ≤ n) (hi1 : 1 ≤ i) (hi : i ≤ n - 1) : ∃ b, Exp2 n i b := by
  have hX : Supp (-((i - 1 : ℕ) : ℤ)) (br (fk n (n - 1)) (v n (n - i) ((n : ℤ) - i))) := by
    have := supp_brm _ _ _ _ (supp_fk n (n - 1)) (supp_v n (n - i) ((n : ℤ) - i) (by omega))
    convert this using 1
    push_cast [show 1 ≤ n by omega, hi1]
    ring
  obtain ⟨b, hb⟩ := span_exists n (i - 1) hn (by omega) _ hX (tr_br0 _ _)
  refine ⟨b, ?_⟩
  unfold Exp2
  rw [hb, show -((i : ℤ) - 1) = -((i - 1 : ℕ) : ℤ) by push_cast [hi1]; ring]

end H319891

theorem OMA.solution : type_of% @OMA.S_mo_319891.main := by
  intro n i hn hi1 hi
  refine ⟨⟨H319891.exists1 n i hn hi1 hi, H319891.exists2 n i hn hi1 hi⟩, ?_⟩
  intro a b ha hb
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, n = d + j + 2 := ⟨n - j - 2, by omega⟩
  exact H319891.pos_part d j a b ha hb
