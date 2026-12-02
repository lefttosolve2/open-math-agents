import OMAStatements.S_oeis_a266181

/-!
A266181: complete classification by a 47-digit bound and integer certificates.
The generic proof connects the decimal digits to affine congruences and proves
the bounded certificate checker sound. Packed integers are decoded by total
natural-number/list functions. Every numerical identity is checked in the kernel.
Sources and credit: OEIS A266181/A284814; @JeremyDevs #45885;
@RicoMinovo #161132 (earlier reduction read as context, no code copied).
-/



namespace D7Digit266181
open Finset

theorem farkas_box {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : ι → κ → ℤ) (lower upper : ι → ℤ) (zl zh : κ → ℤ) (y : ι → ℤ)
    (z : κ → ℤ)
    (hrow : ∀ i, lower i ≤ ∑ j, A i j * z j ∧ ∑ j, A i j * z j ≤ upper i)
    (hcol : ∀ j, zl j ≤ z j ∧ z j ≤ zh j)
    (hcert :
      (∑ j, (∑ i, y i * A i j) *
        (if 0 ≤ ∑ i, y i * A i j then zh j else zl j)) <
      ∑ i, y i * (if 0 ≤ y i then lower i else upper i)) : False := by
  classical
  have hleft : (∑ i, y i * (if 0 ≤ y i then lower i else upper i)) ≤
      ∑ i, y i * (∑ j, A i j * z j) := by
    apply sum_le_sum
    intro i _
    by_cases hy : 0 ≤ y i
    · simp only [if_pos hy]
      exact mul_le_mul_of_nonneg_left (hrow i).1 hy
    · simp only [if_neg hy]
      exact mul_le_mul_of_nonpos_left (hrow i).2 (le_of_not_ge hy)
  have hright : (∑ j, (∑ i, y i * A i j) * z j) ≤
      ∑ j, (∑ i, y i * A i j) *
        (if 0 ≤ ∑ i, y i * A i j then zh j else zl j) := by
    apply sum_le_sum
    intro j _
    by_cases hy : 0 ≤ ∑ i, y i * A i j
    · simp only [if_pos hy]
      exact mul_le_mul_of_nonneg_left (hcol j).2 hy
    · simp only [if_neg hy]
      exact mul_le_mul_of_nonpos_left (hcol j).1 (le_of_not_ge hy)
  have hex : (∑ i, y i * (∑ j, A i j * z j)) =
      ∑ j, (∑ i, y i * A i j) * z j := by
    simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  rw [hex] at hleft
  exact (not_lt_of_ge (hleft.trans hright)) hcert


inductive GoalCert (m n : ℕ) where
  | infeasible (y : Fin m → ℤ)
  | empty (i : Fin n)
  | known (v : Fin n → ℤ)
  | split (i : Fin n) (k : ℤ) (left right : GoalCert m n)

def goalCheck {m n : ℕ} (A : Fin m → Fin n → ℤ) (lower upper : Fin m → ℤ)
    (value : (Fin n → ℤ) → ℤ) (allowed : List ℤ) :
    (Fin n → ℤ) → (Fin n → ℤ) → GoalCert m n → Bool
  | zl, zh, .infeasible y =>
    decide ((∑ j, (∑ i, y i * A i j) *
      (if 0 ≤ ∑ i, y i * A i j then zh j else zl j)) <
      ∑ i, y i * (if 0 ≤ y i then lower i else upper i))
  | zl, zh, .empty i => decide (zh i < zl i)
  | zl, zh, .known v => decide ((∀ j, zl j = v j ∧ zh j = v j) ∧ value v ∈ allowed)
  | zl, zh, .split i k left right =>
    goalCheck A lower upper value allowed zl (Function.update zh i (min (zh i) k)) left &&
    goalCheck A lower upper value allowed (Function.update zl i (max (zl i) (k + 1))) zh right

theorem goalCheck_sound {m n : ℕ} (A : Fin m → Fin n → ℤ)
    (lower upper : Fin m → ℤ) (value : (Fin n → ℤ) → ℤ) (allowed : List ℤ)
    (z : Fin n → ℤ)
    (hrow : ∀ i, lower i ≤ ∑ j, A i j * z j ∧ ∑ j, A i j * z j ≤ upper i)
    (cert : GoalCert m n) :
    ∀ zl zh : Fin n → ℤ, (∀ j, zl j ≤ z j ∧ z j ≤ zh j) →
      goalCheck A lower upper value allowed zl zh cert = true → value z ∈ allowed := by
  induction cert with
  | infeasible y =>
    intro zl zh hcol hc
    exact False.elim (farkas_box A lower upper zl zh y z hrow hcol (of_decide_eq_true hc))
  | empty i =>
    intro zl zh hcol hc
    have hh : zh i < zl i := of_decide_eq_true hc
    have := hcol i
    omega
  | known v =>
    intro zl zh hcol hc
    obtain ⟨hv, ha⟩ := of_decide_eq_true hc
    have heq : z = v := by
      ext j
      obtain ⟨hl, hh⟩ := hcol j
      rw [(hv j).1] at hl
      rw [(hv j).2] at hh
      omega
    simpa only [heq] using ha
  | split i k left right ihl ihr =>
    intro zl zh hcol hc
    simp only [goalCheck, Bool.and_eq_true] at hc
    obtain ⟨hl, hr⟩ := hc
    by_cases hk : z i ≤ k
    · apply ihl zl (Function.update zh i (min (zh i) k)) ?_ hl
      intro j
      by_cases hj : j = i
      · subst j
        simp only [Function.update_self]
        exact ⟨(hcol i).1, le_min (hcol i).2 hk⟩
      · simpa only [Function.update_of_ne hj] using hcol j
    · have hk' : k + 1 ≤ z i := by omega
      apply ihr (Function.update zl i (max (zl i) (k + 1))) zh ?_ hr
      intro j
      by_cases hj : j = i
      · subst j
        simp only [Function.update_self]
        exact ⟨max_le (hcol i).1 hk', (hcol i).2⟩
      · simpa only [Function.update_of_ne hj] using hcol j

end D7Digit266181

namespace D7Digit266181
open Finset Matrix

def intLin {ι : Type*} [Fintype ι] (c u : ι → ℤ) : ℤ := ∑ i, c i * u i

lemma intLin_sub_left {ι : Type*} [Fintype ι] (a b u : ι → ℤ) :
    intLin (fun i => a i - b i) u = intLin a u - intLin b u := by
  simp [intLin, sub_mul, sum_sub_distrib]

lemma intLin_sub_right {ι : Type*} [Fintype ι] (a u v : ι → ℤ) :
    intLin a (fun i => u i - v i) = intLin a u - intLin a v := by
  simp [intLin, mul_sub, sum_sub_distrib]

lemma intLin_exchange {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : ι → κ → ℤ) (w : ι → ℤ) (u : κ → ℤ) :
    (∑ j, w j * intLin (A j) u) = intLin (fun k => ∑ j, w j * A j k) u := by
  simp_rw [intLin, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

lemma intLin_combination_identity {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : ι → κ → ℤ) (w b : ι → ℤ) (c u : κ → ℤ) (target : ℤ) :
    intLin c u - target =
      (∑ j, w j * (intLin (A j) u - b j)) +
      intLin (fun k => c k - ∑ j, w j * A j k) u - (target - ∑ j, w j * b j) := by
  simp_rw [mul_sub, sum_sub_distrib]
  rw [intLin_exchange, intLin_sub_left]
  ring

theorem derive_congruence {ι κ : Type*} [Fintype ι] [Fintype κ]
    (D : ℤ) (mods scales weights b : ι → ℤ) (A : ι → κ → ℤ)
    (c u : κ → ℤ) (target : ℤ)
    (hscale : ∀ j, D = mods j * scales j)
    (hcoeff : ∀ k, D ∣ c k - ∑ j, (weights j * scales j) * A j k)
    (hconstant : D ∣ target - ∑ j, (weights j * scales j) * b j)
    (hgiven : ∀ j, mods j ∣ intLin (A j) u - b j) :
    D ∣ intLin c u - target := by
  classical
  have hmain : D ∣ ∑ j, (weights j * scales j) * (intLin (A j) u - b j) := by
    apply Finset.dvd_sum
    intro j _
    obtain ⟨q, hq⟩ := hgiven j
    refine ⟨weights j * q, ?_⟩
    rw [hq, hscale j]
    ring
  have hrest : D ∣ intLin (fun k => c k - ∑ j, (weights j * scales j) * A j k) u := by
    apply Finset.dvd_sum
    intro k _
    exact dvd_mul_of_dvd_left (hcoeff k) (u k)
  rw [intLin_combination_identity A (fun j => weights j * scales j) b c u target]
  exact dvd_sub (dvd_add hmain hrest) hconstant

theorem lattice_parameters {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (D : ℤ) (hD : D ≠ 0) (mods scales b : ι → ℤ) (A : ι → κ → ℤ)
    (C P : Matrix κ κ ℤ) (W : κ → ι → ℤ) (shift u : κ → ℤ)
    (hscale : ∀ j, D = mods j * scales j)
    (hcoeff : ∀ i k, D ∣ C i k - ∑ j, (W i j * scales j) * A j k)
    (hconstant : ∀ i, D ∣ intLin (C i) shift - ∑ j, (W i j * scales j) * b j)
    (hproduct : P.transpose * C = D • (1 : Matrix κ κ ℤ))
    (hgiven : ∀ j, mods j ∣ intLin (A j) u - b j) :
    ∃ z : κ → ℤ, u = shift + P.transpose.mulVec z ∧
      C.mulVec (u - shift) = D • z := by
  classical
  have hdiv : ∀ i, D ∣ intLin (C i) (fun k => u k - shift k) := by
    intro i
    rw [intLin_sub_right]
    exact derive_congruence D mods scales (W i) b A (C i) u (intLin (C i) shift)
      hscale (hcoeff i) (hconstant i) hgiven
  choose z hz using hdiv
  have hvec : C.mulVec (u - shift) = D • z := by
    ext i
    exact hz i
  have heq : D • (u - shift) = D • P.transpose.mulVec z := by
    calc
      D • (u - shift) = (P.transpose * C).mulVec (u - shift) := by
        rw [hproduct, Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = P.transpose.mulVec (C.mulVec (u - shift)) :=
        (Matrix.mulVec_mulVec (u - shift) P.transpose C).symm
      _ = P.transpose.mulVec (D • z) := by rw [hvec]
      _ = D • P.transpose.mulVec z := Matrix.mulVec_smul _ _ _
  have hu : u = shift + P.transpose.mulVec z := by
    ext j
    have hj := congrFun heq j
    change D * (u j - shift j) = D * (P.transpose.mulVec z j) at hj
    have hc := mul_left_cancel₀ hD hj
    change u j = shift j + P.transpose.mulVec z j
    omega
  exact ⟨z, hu, hvec⟩

end D7Digit266181

namespace D7Digit266181
open Finset

def formLower {ι : Type*} [Fintype ι] (c shift bound : ι → ℤ) : ℤ :=
  ∑ j, min (c j * (-shift j)) (c j * (bound j - shift j))
def formUpper {ι : Type*} [Fintype ι] (c shift bound : ι → ℤ) : ℤ :=
  ∑ j, max (c j * (-shift j)) (c j * (bound j - shift j))

theorem form_box_bounds {ι : Type*} [Fintype ι] (c shift bound u : ι → ℤ)
    (hu : ∀ j, 0 ≤ u j ∧ u j ≤ bound j) :
    formLower c shift bound ≤ ∑ j, c j * (u j - shift j) ∧
      (∑ j, c j * (u j - shift j)) ≤ formUpper c shift bound := by
  classical
  constructor
  · apply sum_le_sum
    intro j _
    have hlo : -shift j ≤ u j - shift j := by have := (hu j).1; omega
    have hhi : u j - shift j ≤ bound j - shift j := by have := (hu j).2; omega
    by_cases hc : 0 ≤ c j
    · exact (min_le_left ..).trans (mul_le_mul_of_nonneg_left hlo hc)
    · exact (min_le_right ..).trans (mul_le_mul_of_nonpos_left hhi (le_of_not_ge hc))
  · apply sum_le_sum
    intro j _
    have hlo : -shift j ≤ u j - shift j := by have := (hu j).1; omega
    have hhi : u j - shift j ≤ bound j - shift j := by have := (hu j).2; omega
    by_cases hc : 0 ≤ c j
    · exact (mul_le_mul_of_nonneg_left hhi hc).trans (le_max_right ..)
    · exact (mul_le_mul_of_nonpos_left hlo (le_of_not_ge hc)).trans (le_max_left ..)

theorem coordinate_bounds {ι κ : Type*} [Fintype κ]
    (D : ℤ) (hD : 0 < D) (C : ι → κ → ℤ) (shift bound u : κ → ℤ)
    (z zl zh : ι → ℤ)
    (hu : ∀ j, 0 ≤ u j ∧ u j ≤ bound j)
    (hz : ∀ i, (∑ j, C i j * (u j - shift j)) = D * z i)
    (hlow : ∀ i, D * (zl i - 1) < formLower (C i) shift bound)
    (hhigh : ∀ i, formUpper (C i) shift bound < D * (zh i + 1)) :
    ∀ i, zl i ≤ z i ∧ z i ≤ zh i := by
  intro i
  obtain ⟨hlo, hhi⟩ := form_box_bounds (C i) shift bound u hu
  have ha : D * (zl i - 1) < D * z i := by rw [← hz i]; exact (hlow i).trans_le hlo
  have hb : D * z i < D * (zh i + 1) := by rw [← hz i]; exact hhi.trans_lt (hhigh i)
  have ha' := lt_of_mul_lt_mul_left ha hD.le
  have hb' := lt_of_mul_lt_mul_left hb hD.le
  omega

end D7Digit266181
namespace D7Digit266181
open Finset Matrix

def allowed266181 : List ℤ := [1,11311,1032327,1210565,11121217,101033565,111214177,
  113411719,121254557,123254387,10333633323,12105652565,11121314781937]

theorem model_allowed {m n : ℕ} (D : ℤ) (hD : 0 < D)
    (mods scales b : Fin m → ℤ) (A : Matrix (Fin m) (Fin n) ℤ)
    (C P : Matrix (Fin n) (Fin n) ℤ) (W : Matrix (Fin n) (Fin m) ℤ)
    (shift bound zl zh : Fin n → ℤ) (numconst : ℤ) (numcoef : Fin n → ℤ)
    (cert : GoalCert n n)
    (hscale : ∀ j, D = mods j * scales j)
    (hcoeff : ∀ i k, D ∣ C i k - ∑ j, (W i j * scales j) * A j k)
    (hconstant : ∀ i, D ∣ intLin (C i) shift - ∑ j, (W i j * scales j) * b j)
    (hproduct : ∀ i j, (∑ k, P k i * C k j) = if i = j then D else 0)
    (hlow : ∀ i, D * (zl i - 1) < formLower (C i) shift bound)
    (hhigh : ∀ i, formUpper (C i) shift bound < D * (zh i + 1))
    (hc : goalCheck P.transpose (fun i => -shift i) (fun i => bound i - shift i)
      (fun z => numconst + intLin numcoef (shift + P.transpose.mulVec z)) allowed266181 zl zh cert = true)
    (u : Fin n → ℤ) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ bound i)
    (hm : ∀ j, mods j ∣ intLin (A j) u - b j) :
    numconst + intLin numcoef u ∈ allowed266181 := by
  have hp : P.transpose * C = D • (1 : Matrix (Fin n) (Fin n) ℤ) := by
    ext i j
    change (∑ k, P k i * C k j) = D * (if i = j then 1 else 0)
    by_cases hij : i = j
    · simpa only [if_pos hij, mul_one] using hproduct i j
    · simpa only [if_neg hij, mul_zero] using hproduct i j
  obtain ⟨z, heq, hvec⟩ := lattice_parameters D (ne_of_gt hD) mods scales b A C P W shift u
    hscale hcoeff hconstant hp hm
  have hz : ∀ i, (∑ j, C i j * (u j - shift j)) = D * z i := by
    intro i
    exact congrFun hvec i
  have hbounds := coordinate_bounds D hD C shift bound u z zl zh hu hz hlow hhigh
  have hrow : ∀ i, -shift i ≤ ∑ j, P j i * z j ∧
      (∑ j, P j i * z j) ≤ bound i - shift i := by
    intro i
    have he := congrFun heq i
    change u i = shift i + ∑ j, P j i * z j at he
    have hb := hu i
    omega
  have hg := goalCheck_sound P.transpose (fun i => -shift i) (fun i => bound i - shift i)
    (fun z => numconst + intLin numcoef (shift + P.transpose.mulVec z)) allowed266181 z hrow cert
    zl zh hbounds hc
  simpa only [← heq] using hg

end D7Digit266181

namespace D7Digit266181
open Finset

lemma source_mod (n m : ℕ) : (m : ℤ) ∣ (n : ℤ) - (n % m : ℕ) := by
  simpa only [Int.natCast_mod] using (Int.mod_modEq (n : ℤ) (m : ℤ)).dvd

lemma gather_sum {l g : ℕ} (gm : Fin l → Fin g) (c : Fin l → ℤ) (x : Fin g → ℤ) :
    (∑ i, c i * x (gm i)) = ∑ j, (∑ i, if gm i = j then c i else 0) * x j := by
  classical
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [ite_mul, zero_mul]
  simp

lemma parameter_value {g n : ℕ} (co base : Fin g → ℤ)
    (sel : Fin g → Fin n → ℤ) (u : Fin n → ℤ) :
    intLin co (fun j => base j + intLin (sel j) u) =
      intLin co base + intLin (fun k => ∑ j, co j * sel j k) u := by
  simp only [intLin, mul_add, Finset.sum_add_distrib]
  congr 1
  exact intLin_exchange sel co u

lemma source_to_model {m n : ℕ} (number : ℤ) (rem base : Fin m → ℤ)
    (sel A : Fin m → Fin n → ℤ) (numconst : ℤ) (numcoef u : Fin n → ℤ)
    (mods rhs : Fin m → ℤ)
    (hnumber : number = numconst + intLin numcoef u)
    (hrem : ∀ j, rem j = base j + intLin (sel j) u)
    (hmod : ∀ j, mods j ∣ number - rem j)
    (hc : ∀ j k, mods j ∣ (numcoef k - sel j k) - A j k)
    (hb : ∀ j, mods j ∣ (base j - numconst) - rhs j) :
    ∀ j, mods j ∣ intLin (A j) u - rhs j := by
  intro j
  have hraw : mods j ∣ intLin (fun k => numcoef k - sel j k) u - (base j - numconst) := by
    have hh := hmod j
    rw [hnumber, hrem j] at hh
    convert hh using 1
    rw [intLin_sub_left]
    ring
  have hdiff : mods j ∣ intLin (fun k => (numcoef k - sel j k) - A j k) u := by
    apply Finset.dvd_sum
    intro k hk
    exact dvd_mul_of_dvd_left (hc j k) (u k)
  rw [intLin_sub_left] at hdiff
  have he : intLin (A j) u - rhs j =
      (intLin (fun k => numcoef k - sel j k) u - (base j - numconst) -
       (intLin (fun k => numcoef k - sel j k) u - intLin (A j) u)) +
       ((base j - numconst) - rhs j) := by ring
  rw [he]
  exact dvd_add (dvd_sub hraw hdiff) (hb j)

end D7Digit266181


namespace D7Digit266181

def Pattern (n : ℕ) : Prop :=
  0 < n ∧ ∀ i : ℕ, i < (Nat.digits 10 n).length →
    n % (i + 2) = (Nat.digits 10 n).reverse.getD i 0

def ArithPattern (n L : ℕ) : Prop :=
  ∀ i : ℕ, i < L → n % (i + 2) = n / 10 ^ (L - 1 - i) % 10

lemma pattern_arith {n : ℕ} (h : Pattern n) :
    ArithPattern n (Nat.digits 10 n).length := by
  intro i hi
  rw [h.2 i hi, List.getD_reverse i hi, Nat.getD_digits _ _ (by decide)]

lemma pattern_odd {n : ℕ} (h : Pattern n) : n % 2 = 1 := by
  let L := (Nat.digits 10 n).length
  have hne : n ≠ 0 := Nat.ne_of_gt h.1
  have hLp : 0 < L := List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr hne)
  have hL : L - 1 + 1 = L := by omega
  have hp : 10 ^ L = 10 * 10 ^ (L - 1) := by
    calc
      10 ^ L = 10 ^ (L - 1 + 1) := congrArg (fun k : ℕ => 10 ^ k) hL.symm
      _ = 10 ^ (L - 1) * 10 := pow_succ _ _
      _ = 10 * 10 ^ (L - 1) := Nat.mul_comm _ _
  have hb := Nat.base_pow_length_digits_le 10 n (by decide) hne
  change 10 ^ L ≤ 10 * n at hb
  have hb' : 10 ^ (L - 1) ≤ n := by
    rw [hp] at hb
    omega
  have hq : 0 < n / 10 ^ (L - 1) := Nat.div_pos hb' (by positivity)
  have hu : n / 10 ^ (L - 1) < 10 := by
    apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    have hh := Nat.lt_base_pow_length_digits (b := 10) (m := n) (by decide)
    change n < 10 ^ L at hh
    rw [hp] at hh
    exact hh
  have hp := pattern_arith h 0 hLp
  change n % 2 = n / 10 ^ (L - 1) % 10 at hp
  have hm := Nat.mod_lt n (by decide : 0 < 2)
  omega

lemma mod_even_mod_two (n m : ℕ) (hn : n % 2 = 1) (hm : m % 2 = 0) :
    (n % m) % 2 = 1 := by
  rw [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero hm)]
  exact hn

lemma even_length_small {n L : ℕ} (h : ArithPattern n L)
    (hn : n % 2 = 1) (he : L % 2 = 0) : L < 19 := by
  by_contra! hL
  have h20 := h 18 (by omega)
  have hsmall : n % 20 < 10 := by
    have ht := Nat.mod_lt (n / 10 ^ (L - 1 - 18)) (by decide : 0 < 10)
    simpa using h20.trans_lt ht
  have hten := h (L - 2) (by omega)
  have hm : L - 2 + 2 = L := by omega
  have heq : L - 1 - (L - 2) = 1 := by omega
  simp only [hm, heq, pow_one] at hten
  have ho := mod_even_mod_two n L hn he
  have hz : (n / 10 % 10) % 2 = 0 := by omega
  omega

lemma odd_length_small {n L : ℕ} (h : ArithPattern n L)
    (hn : n % 2 = 1) (he : L % 2 = 1) : L < 49 := by
  by_contra! hL
  have h40 := h 38 (by omega)
  have h50 := h 48 (by omega)
  have hs40 : n % 40 < 10 := by
    have ht := Nat.mod_lt (n / 10 ^ (L - 1 - 38)) (by decide : 0 < 10)
    simpa using h40.trans_lt ht
  have hs50 : n % 50 < 10 := by
    have ht := Nat.mod_lt (n / 10 ^ (L - 1 - 48)) (by decide : 0 < 10)
    simpa using h50.trans_lt ht
  have hsmall : n % 200 < 10 := by omega
  have hhund := h (L - 3) (by omega)
  have hm : L - 3 + 2 = L - 1 := by omega
  have heq : L - 1 - (L - 3) = 2 := by omega
  norm_num only [hm, heq, Nat.reducePow] at hhund
  have he' : (L - 1) % 2 = 0 := by omega
  have ho := mod_even_mod_two n (L - 1) hn he'
  have hz : (n / 100 % 10) % 2 = 0 := by omega
  omega

lemma pattern_length_le {n : ℕ} (h : Pattern n) : (Nat.digits 10 n).length ≤ 47 := by
  have ha := pattern_arith h
  have hn := pattern_odd h
  by_cases he : (Nat.digits 10 n).length % 2 = 0
  · have hh := even_length_small ha hn he
    omega
  · have he' : (Nat.digits 10 n).length % 2 = 1 := by omega
    have hh := odd_length_small ha hn he'
    omega

end D7Digit266181

namespace D7Digit266181
open Finset

lemma decimal_sum (n L : ℕ) (hn : n < 10^L) :
    n = ∑ j ∈ range L, (n / 10^j % 10) * 10^j := by
  induction L generalizing n with
  | zero =>
    simp only [pow_zero] at hn
    have hn0 : n = 0 := by omega
    simp [hn0]
  | succ L ih =>
    have hq : n / 10 < 10^L := by
      apply (Nat.div_lt_iff_lt_mul (by decide)).mpr
      simpa [pow_succ, Nat.mul_comm] using hn
    have hh := ih (n / 10) hq
    rw [sum_range_succ']
    simp only [pow_zero, Nat.div_one, Nat.mul_one]
    have hs : (∑ j ∈ range L, n / 10^(j+1) % 10 * 10^(j+1)) =
        (∑ j ∈ range L, (n / 10 / 10^j % 10) * 10^j) * 10 := by
      rw [sum_mul]
      apply sum_congr rfl
      intro j hj
      rw [Nat.div_div_eq_div_mul, pow_succ]
      simp only [Nat.mul_comm 10 (10^j), Nat.mul_assoc]
    rw [hs, ← hh]
    omega

lemma remainder_reconstruction (n L : ℕ)
    (hn : n < 10^L)
    (hp : ∀ i < L, n % (i+2) = n / 10^(L-1-i) % 10) :
    n = ∑ i ∈ range L, n % (i+2) * 10^(L-1-i) := by
  calc
    n = ∑ j ∈ range L, (n / 10^j % 10) * 10^j := decimal_sum n L hn
    _ = ∑ i ∈ range L, (n / 10^(L-1-i) % 10) * 10^(L-1-i) :=
      (sum_range_reflect (fun j => (n / 10^j % 10) * 10^j) L).symm
    _ = ∑ i ∈ range L, n % (i+2) * 10^(L-1-i) := by
      apply sum_congr rfl
      intro i hi
      rw [hp i (mem_range.mp hi)]

lemma rem_lcm_eq (n a b : ℕ) (ha : 0 < a) (hb : 0 < b) (he : n % a = n % b) :
    n % (Nat.lcm a b) = n % a := by
  have hp : 0 < Nat.lcm a b := Nat.lcm_pos ha hb
  have hl : a ≤ Nat.lcm a b := Nat.le_of_dvd hp (Nat.dvd_lcm_left a b)
  have hm := Nat.mod_lcm (Nat.mod_modEq n a).symm
    ((Nat.mod_modEq n b).symm.trans (congrArg (fun x => x % b) he.symm))
  change n % Nat.lcm a b = (n % a) % Nat.lcm a b at hm
  rwa [Nat.mod_eq_of_lt ((Nat.mod_lt n ha).trans_le hl)] at hm

lemma rem_merge (n a b g : ℕ) (hg : 10 ≤ g)
    (hga : g ∣ a) (hgb : g ∣ b) (ha : n % a < 10) (hb : n % b < 10)
    (ha0 : 0 < a) (hb0 : 0 < b) :
    n % (Nat.lcm a b) = n % a ∧ n % b = n % a := by
  have hh : n % a = n % b := by
    have hea := Nat.mod_mod_of_dvd n hga
    have heb := Nat.mod_mod_of_dvd n hgb
    rw [Nat.mod_eq_of_lt (ha.trans_le hg)] at hea
    rw [Nat.mod_eq_of_lt (hb.trans_le hg)] at heb
    omega
  exact ⟨rem_lcm_eq n a b ha0 hb0 hh, hh.symm⟩

end D7Digit266181
namespace D7Digit266181
open Finset

structure RemData (n L : ℕ) : Prop where
  small : ∀ m, 2 ≤ m → m ≤ L+1 → n % m < 10
  odd : n % 2 = 1
  last : 9 ≤ L → n % 10 = n % (L+1)
  tens : 19 ≤ L → (n % L) % 2 = 0
  reconstruction : n = ∑ i : Fin L, n % (i.val+2) * 10^(L-1-i.val)

lemma rem_data {n : ℕ} (h : Pattern n) : RemData n (Nat.digits 10 n).length := by
  let L := (Nat.digits 10 n).length
  have hp : ArithPattern n L := pattern_arith h
  have hs : ∀ m, 2 ≤ m → m ≤ L+1 → n % m < 10 := by
    intro m hm hM
    have hi : m-2 < L := by omega
    have he := hp (m-2) hi
    have hh : m-2+2=m := by omega
    rw [hh] at he
    rw [he]
    exact Nat.mod_lt _ (by decide)
  refine ⟨hs, pattern_odd h, ?_, ?_, ?_⟩
  · intro hL
    have hh := hp (L-1) (by omega)
    have hi : L-1+2=L+1 := by omega
    have hj : L-1-(L-1)=0 := by omega
    simp only [hi, hj, pow_zero, Nat.div_one] at hh
    exact hh.symm
  · intro hL
    have h20 := hs 20 (by decide) (by omega)
    have hh := hp (L-2) (by omega)
    have hi : L-2+2=L := by omega
    have hj : L-1-(L-2)=1 := by omega
    simp only [hi, hj, pow_one] at hh
    rw [hh]
    omega
  · change n = ∑ i : Fin L, n % (i.val+2) * 10^(L-1-i.val)
    have hh := remainder_reconstruction n L (Nat.lt_base_pow_length_digits (by decide)) hp
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => n % (i+2) * 10^(L-1-i)) L]
    exact hh

lemma rem_compat (n a b g : ℕ) (ha : g ∣ a) (hb : g ∣ b) :
    (n%a)%g=(n%b)%g := by
  rw [Nat.mod_mod_of_dvd n ha, Nat.mod_mod_of_dvd n hb]

end D7Digit266181
namespace D7Digit266181
open Finset

lemma grouped_number {n L G : ℕ} (h : RemData n L) (groups : Fin G → ℕ)
    (gm : Fin L → Fin G) (co : Fin G → ℤ)
    (hmap : ∀ i, n % (i.val+2) = n % groups (gm i))
    (hco : ∀ g, co g = ∑ i : Fin L,
      if gm i = g then ((10^(L-1-i.val) : ℕ) : ℤ) else 0) :
    (n : ℤ) = intLin co (fun g => ((n % groups g : ℕ) : ℤ)) := by
  have hn : (n : ℤ) = ∑ i : Fin L,
      ((n % (i.val+2) : ℕ) : ℤ) * ((10^(L-1-i.val) : ℕ) : ℤ) := by
    exact_mod_cast h.reconstruction
  calc
    (n : ℤ) = ∑ i : Fin L, ((10^(L-1-i.val) : ℕ) : ℤ) *
        ((n % groups (gm i) : ℕ) : ℤ) := by
      rw [hn]
      apply Finset.sum_congr rfl
      intro i hi
      rw [hmap i, mul_comm]
    _ = intLin co (fun g => ((n % groups g : ℕ) : ℤ)) := by
      rw [gather_sum gm (fun i : Fin L => ((10^(L-1-i.val) : ℕ) : ℤ))
        (fun g => ((n % groups g : ℕ) : ℤ))]
      simp only [intLin, hco]

lemma parameter_number {G N : ℕ} (number : ℤ) (x co base : Fin G → ℤ)
    (sel : Fin G → Fin N → ℤ) (u numcoef : Fin N → ℤ) (numconst : ℤ)
    (hn : number = intLin co x)
    (hx : ∀ g, x g = base g + intLin (sel g) u)
    (hc : numconst = intLin co base)
    (hk : ∀ k, numcoef k = ∑ g, co g * sel g k) :
    number = numconst + intLin numcoef u := by
  rw [hn, funext hx, parameter_value, ← hc]
  congr 2
  funext k
  exact (hk k).symm

end D7Digit266181

namespace D7Digit266181
open Finset
lemma gap_box {N : ℕ} (D : ℤ) (hD : 0 < D) (c shift bound u : Fin N → ℤ)
    (k : ℤ) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ bound i)
    (hl : D * (k-1) < formLower c shift bound)
    (hh : formUpper c shift bound < D*k)
    (hd : D ∣ intLin c u - intLin c shift) : False := by
  obtain ⟨q, hq⟩ := hd
  have he : (∑ j, c j * (u j - shift j)) = D*q := by
    change intLin c (fun j => u j - shift j) = D*q
    rw [intLin_sub_right]
    exact hq
  obtain ⟨hlo,hhi⟩ := form_box_bounds c shift bound u hu
  have ha : D*(k-1) < D*q := by rw [← he]; exact hl.trans_le hlo
  have hb : D*q < D*k := by rw [← he]; exact hhi.trans_lt hh
  have ha' := lt_of_mul_lt_mul_left ha hD.le
  have hb' := lt_of_mul_lt_mul_left hb hD.le
  omega
end D7Digit266181

namespace D7Digit266181
open Finset
lemma select_parameters {G N : ℕ} (x base step boundG : Fin G → ℤ)
    (var : Fin N → Fin G) (sel : Fin G → Fin N → ℤ) (bound : Fin N → ℤ)
    (hinj : Function.Injective var)
    (hsel : ∀ g i, (var i = g → sel g i = step g) ∧ (var i ≠ g → sel g i = 0))
    (hbound : ∀ i, bound i = boundG (var i))
    (hcover : ∀ g, 0 < boundG g → ∃ i, var i = g)
    (hd : ∀ g, x g = base g + step g * ((x g - base g) / step g) ∧
      0 ≤ (x g - base g) / step g ∧ (x g - base g) / step g ≤ boundG g) :
    ∃ u : Fin N → ℤ, (∀ g, x g = base g + intLin (sel g) u) ∧
      (∀ i, 0 ≤ u i ∧ u i ≤ bound i) := by
  classical
  let q := fun g => (x g - base g) / step g
  let u := fun i => q (var i)
  refine ⟨u, ?_, ?_⟩
  · intro g
    have he : intLin (sel g) u = step g * q g := by
      by_cases hm : ∃ i, var i = g
      · obtain ⟨i, hi⟩ := hm
        rw [intLin, Finset.sum_eq_single i]
        · rw [(hsel g i).1 hi]
          change step g * q (var i) = step g * q g
          rw [hi]
        · intro j hj hji
          rw [(hsel g j).2 (fun hh => hji (hinj (hh.trans hi.symm))), zero_mul]
        · simp
      · have hq : q g = 0 := by
          have hng : boundG g ≤ 0 := le_of_not_gt (fun hh => hm (hcover g hh))
          have hqd := (hd g).2
          change 0 ≤ q g ∧ q g ≤ boundG g at hqd
          omega
        rw [hq, mul_zero]
        apply Finset.sum_eq_zero
        intro i hi
        rw [(hsel g i).2 (fun hh => hm ⟨i, hh⟩), zero_mul]
    rw [he]
    exact (hd g).1
  · intro i
    rw [hbound i]
    exact (hd (var i)).2
end D7Digit266181

namespace D7Digit266181
open Finset

inductive RemTree where
  | atom (m : ℕ)
  | last
  | join (a b : RemTree)

def treeMod : RemTree → ℕ
  | .atom m => m
  | .last => 10
  | .join a b => Nat.lcm (treeMod a) (treeMod b)

-- The special last node depends on the length, so the actual modulus is separate.
def treeModAt (L : ℕ) : RemTree → ℕ
  | .atom m => m
  | .last => Nat.lcm 10 (L+1)
  | .join a b => Nat.lcm (treeModAt L a) (treeModAt L b)

def treeLeaves (L : ℕ) : RemTree → List ℕ
  | .atom m => [m]
  | .last => [10,L+1]
  | .join a b => treeLeaves L a ++ treeLeaves L b

def treeValid (L : ℕ) : RemTree → Bool
  | .atom m => decide (2 ≤ m ∧ m ≤ L+1)
  | .last => decide (9 ≤ L)
  | .join a b => treeValid L a && treeValid L b &&
      decide (10 ≤ Nat.gcd (treeModAt L a) (treeModAt L b))

lemma tree_sound {n L : ℕ} (h : RemData n L) (t : RemTree) (ht : treeValid L t = true) :
    0 < treeModAt L t ∧ n % treeModAt L t < 10 ∧
      ∀ m ∈ treeLeaves L t, n % m = n % treeModAt L t := by
  induction t with
  | atom m =>
    have hc : 2 ≤ m ∧ m ≤ L+1 := of_decide_eq_true ht
    refine ⟨by change 0 < m; omega, h.small m hc.1 hc.2, ?_⟩
    intro k hk
    have he : k = m := by simpa only [treeLeaves, List.mem_singleton] using hk
    subst k
    rfl
  | last =>
    have hc : 9 ≤ L := of_decide_eq_true ht
    have he := rem_lcm_eq n 10 (L+1) (by decide) (by omega) (h.last hc)
    refine ⟨Nat.lcm_pos (by decide) (by omega), ?_, ?_⟩
    · change n % Nat.lcm 10 (L+1) < 10
      rw [he]
      exact h.small 10 (by decide) (by omega)
    · intro k hk
      simp only [treeLeaves, List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl
      · exact he.symm
      · exact (h.last hc).symm.trans he.symm
  | join a b iha ihb =>
    simp only [treeValid, Bool.and_eq_true] at ht
    obtain ⟨⟨ha,hb⟩,hg⟩ := ht
    obtain ⟨hpa,hsa,hla⟩ := iha ha
    obtain ⟨hpb,hsb,hlb⟩ := ihb hb
    have hm := rem_merge n (treeModAt L a) (treeModAt L b)
      (Nat.gcd (treeModAt L a) (treeModAt L b)) (of_decide_eq_true hg)
      (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..) hsa hsb hpa hpb
    refine ⟨Nat.lcm_pos hpa hpb, hm.1.trans_lt hsa, ?_⟩
    intro k hk
    simp only [treeLeaves, List.mem_append] at hk
    rcases hk with hk | hk
    · exact (hla k hk).trans hm.1.symm
    · exact (hlb k hk).trans (hm.2.trans hm.1.symm)

structure GroupTable (L G : ℕ) where
  trees : Fin G → RemTree
  mapping : Fin L → Fin G
  reps : Fin G → ℕ
  main : Fin G
  tens : Fin G
  coefficients : Fin G → ℤ

def GroupTable.mods {L G : ℕ} (t : GroupTable L G) (g : Fin G) : ℕ := treeModAt L (t.trees g)
def GroupTable.caps {L G : ℕ} (t : GroupTable L G) (g : Fin G) : ℕ := min 9 (t.reps g-1)
def GroupTable.co {L G : ℕ} (t : GroupTable L G) (g : Fin G) : ℤ :=
  t.coefficients g
def GroupTable.flags {L G : ℕ} (t : GroupTable L G) (g : Fin G) : Bool := decide (19 ≤ L ∧ g = t.tens)

def GroupTable.Valid {L G : ℕ} (t : GroupTable L G) : Prop :=
  (∀ g, treeValid L (t.trees g) = true) ∧
  (∀ g, 2 ≤ t.reps g ∧ t.reps g ∈ treeLeaves L (t.trees g)) ∧
  (∀ i, i.val+2 ∈ treeLeaves L (t.trees (t.mapping i))) ∧
  2 ∣ t.mods t.main ∧
  (∀ i : Fin L, 19 ≤ L → i.val = L-2 → t.mapping i = t.tens) ∧
  (∀ g, t.co g = ∑ i : Fin L, if t.mapping i = g then ((10^(L-1-i.val) : ℕ) : ℤ) else 0)

instance {L G : ℕ} (t : GroupTable L G) : Decidable t.Valid := by
  unfold GroupTable.Valid
  infer_instance

lemma GroupTable.data {L G n : ℕ} (t : GroupTable L G) (hv : t.Valid) (h : RemData n L) :
    (∀ g, n % t.mods g ≤ t.caps g) ∧
    (∀ i, n % (i.val+2) = n % t.mods (t.mapping i)) := by
  constructor
  · intro g
    obtain ⟨hp,hs,he⟩ := tree_sound h (t.trees g) (hv.1 g)
    have hr := he (t.reps g) (hv.2.1 g).2
    have hb := Nat.mod_lt n (by have := (hv.2.1 g).1; omega : 0 < t.reps g)
    change n % treeModAt L (t.trees g) ≤ min 9 (t.reps g-1)
    omega
  · intro i
    exact (tree_sound h (t.trees (t.mapping i)) (hv.1 _)).2.2 _ (hv.2.2.1 i)

lemma GroupTable.even_data {L G n : ℕ} (t : GroupTable L G) (hv : t.Valid) (h : RemData n L)
    (hm : ∀ i, n % (i.val+2) = n % t.mods (t.mapping i)) :
    ∀ g, t.flags g = true → (n % t.mods g) % 2 = 0 := by
  intro g hg
  have he : 19 ≤ L ∧ g = t.tens := of_decide_eq_true hg
  let i : Fin L := ⟨L-2, by omega⟩
  have hi : t.mapping i = t.tens := hv.2.2.2.2.1 i he.1 rfl
  have hm' : n % L = n % t.mods t.tens := by
    have hh := hm i
    have hh' : i.val+2=L := by dsimp [i]; omega
    rwa [hh', hi] at hh
  rw [he.2, ← hm']
  exact h.tens he.1

end D7Digit266181

namespace D7Digit266181
open Finset Matrix

structure CaseInput (G N : ℕ) where
  base : Fin G → ℤ
  step : Fin G → ℤ
  boundG : Fin G → ℤ
  var : Fin N → Fin G
  numConst : ℤ
  numCoef : Fin N → ℤ
  rows : ℕ → Fin N → ℤ
  right : ℕ → ℤ

def CaseInput.sel {G N : ℕ} (c : CaseInput G N) (g : Fin G) (i : Fin N) : ℤ :=
  if c.var i = g then c.step g else 0

def CaseInput.bound {G N : ℕ} (c : CaseInput G N) (i : Fin N) : ℤ := c.boundG (c.var i)
def CaseInput.nc {L G N : ℕ} (c : CaseInput G N) (_t : GroupTable L G) : ℤ := c.numConst
def CaseInput.nk {L G N : ℕ} (c : CaseInput G N) (_t : GroupTable L G) (k : Fin N) : ℤ := c.numCoef k

def sourceMods (L : ℕ) (j : Fin L) : ℤ := ((j.val+2 : ℕ) : ℤ)
def CaseInput.rowBase {L G N : ℕ} (c : CaseInput G N) (t : GroupTable L G) (j : Fin L) : ℤ := c.base (t.mapping j)
def CaseInput.rowSel {L G N : ℕ} (c : CaseInput G N) (t : GroupTable L G) (j : Fin L) : Fin N → ℤ := c.sel (t.mapping j)
def CaseInput.A {L G N : ℕ} (c : CaseInput G N) (t : GroupTable L G) : Matrix (Fin L) (Fin N) ℤ :=
  fun j k => c.rows j.val k
def CaseInput.rhs {L G N : ℕ} (c : CaseInput G N) (t : GroupTable L G) (j : Fin L) : ℤ :=
  c.right j.val

def caseScales (L : ℕ) (D : ℤ) (j : Fin L) : ℤ := D / sourceMods L j

inductive ArithCert (L N : ℕ) where
  | full (D : ℤ) (C P : Matrix (Fin N) (Fin N) ℤ) (W : Matrix (Fin N) (Fin L) ℤ)
      (shift zl zh : Fin N → ℤ) (cert : GoalCert N N)
  | gap (D : ℤ) (c shift : Fin N → ℤ) (w : Fin L → ℤ) (k : ℤ)
  | constant (D : ℤ) (w : Fin L → ℤ) (target : ℤ)

def ArithCert.Valid {L N : ℕ} (a : ArithCert L N) (A : Matrix (Fin L) (Fin N) ℤ)
    (rhs : Fin L → ℤ) (bound nk : Fin N → ℤ) (nc : ℤ) : Prop :=
  match a with
  | .full D C P W shift zl zh cert =>
    0 < D ∧ (∀ j, D = sourceMods L j * caseScales L D j) ∧
    (∀ i k, D ∣ C i k - ∑ j, (W i j * caseScales L D j) * A j k) ∧
    (∀ i, D ∣ intLin (C i) shift - ∑ j, (W i j * caseScales L D j) * rhs j) ∧
    (∀ i j, (∑ k, P k i * C k j) = if i = j then D else 0) ∧
    (∀ i, D * (zl i-1) < formLower (C i) shift bound) ∧
    (∀ i, formUpper (C i) shift bound < D * (zh i+1)) ∧
    goalCheck P.transpose (fun i => -shift i) (fun i => bound i-shift i)
      (fun z => nc + intLin nk (shift + P.transpose.mulVec z)) allowed266181 zl zh cert = true
  | .gap D c shift w k =>
    0 < D ∧ (∀ j, D = sourceMods L j * caseScales L D j) ∧
    (∀ i, D ∣ c i - ∑ j, (w j * caseScales L D j) * A j i) ∧
    D ∣ intLin c shift - ∑ j, (w j * caseScales L D j) * rhs j ∧
    D * (k-1) < formLower c shift bound ∧ formUpper c shift bound < D*k
  | .constant D w target =>
    (∀ j, D = sourceMods L j * caseScales L D j) ∧
    (∀ k : Fin N, D ∣ 0 - ∑ j, (w j * caseScales L D j) * A j k) ∧
    D ∣ target - ∑ j, (w j * caseScales L D j) * rhs j ∧ ¬D ∣ -target

instance {L N : ℕ} (a : ArithCert L N) (A : Matrix (Fin L) (Fin N) ℤ)
    (rhs : Fin L → ℤ) (bound nk : Fin N → ℤ) (nc : ℤ) : Decidable (a.Valid A rhs bound nk nc) := by
  cases a <;> unfold ArithCert.Valid <;> infer_instance

lemma ArithCert.sound {L N : ℕ} (a : ArithCert L N) (A : Matrix (Fin L) (Fin N) ℤ)
    (rhs : Fin L → ℤ) (bound nk : Fin N → ℤ) (nc : ℤ) (ha : a.Valid A rhs bound nk nc)
    (u : Fin N → ℤ) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ bound i)
    (hm : ∀ j, sourceMods L j ∣ intLin (A j) u - rhs j) :
    nc + intLin nk u ∈ allowed266181 := by
  cases a with
  | full D C P W shift zl zh cert =>
    obtain ⟨hD,hs,hc,hb,hp,hl,hh,hcert⟩ := ha
    exact model_allowed D hD (sourceMods L) (caseScales L D) rhs A C P W shift bound zl zh
      nc nk cert hs hc hb hp hl hh hcert u hu hm
  | gap D c shift w k =>
    obtain ⟨hD,hs,hc,hb,hl,hh⟩ := ha
    have hd := derive_congruence D (sourceMods L) (caseScales L D) w rhs A c u (intLin c shift) hs hc hb hm
    exact (gap_box D hD c shift bound u k hu hl hh hd).elim
  | constant D w target =>
    obtain ⟨hs,hc,hb,hn⟩ := ha
    have hd := derive_congruence D (sourceMods L) (caseScales L D) w rhs A
      (fun _ : Fin N => 0) u target hs hc hb hm
    have he : intLin (fun _ : Fin N => (0 : ℤ)) u = 0 := by simp [intLin]
    rw [he, zero_sub] at hd
    exact (hn hd).elim

def CaseInput.Valid {L G N : ℕ} (c : CaseInput G N) (t : GroupTable L G) (r : ℕ) : Prop :=
  Function.Injective c.var ∧
  (∀ g, 0 < c.boundG g → ∃ i, c.var i = g) ∧
  (∀ g, ∀ w : Fin 10, w.val ≤ t.caps g →
    w.val % Nat.gcd (t.mods g) (t.mods t.main) = r % Nat.gcd (t.mods g) (t.mods t.main) →
    (t.flags g = true → w.val % 2 = 0) →
    ((w.val : ℤ) = c.base g + c.step g * (((w.val : ℤ)-c.base g)/c.step g)) ∧
    0 ≤ (((w.val : ℤ)-c.base g)/c.step g) ∧
    (((w.val : ℤ)-c.base g)/c.step g) ≤ c.boundG g) ∧
  c.nc t = intLin t.co c.base ∧
  (∀ k, c.nk t k = ∑ g, t.co g * c.sel g k) ∧
  (∀ j k, sourceMods L j ∣ (c.nk t k - c.rowSel t j k) - c.A t j k) ∧
  (∀ j, sourceMods L j ∣ (c.rowBase t j - c.nc t) - c.rhs t j)

instance {L G N : ℕ} (c : CaseInput G N) (t : GroupTable L G) (r : ℕ) : Decidable (c.Valid t r) := by
  unfold CaseInput.Valid
  infer_instance

lemma CaseInput.parameters {L G N n r : ℕ} (c : CaseInput G N) (t : GroupTable L G)
    (hv : t.Valid) (hc : c.Valid t r) (h : RemData n L)
    (hcap : ∀ g, n % t.mods g ≤ t.caps g)
    (hmap : ∀ i, n % (i.val+2) = n % t.mods (t.mapping i))
    (hr : n % t.mods t.main = r) :
    ∃ u : Fin N → ℤ, (∀ g, ((n % t.mods g : ℕ) : ℤ) = c.base g + intLin (c.sel g) u) ∧
      (∀ i, 0 ≤ u i ∧ u i ≤ c.bound i) := by
  have hd : ∀ g, let v : ℤ := ((n % t.mods g : ℕ) : ℤ)
      v = c.base g + c.step g * ((v-c.base g)/c.step g) ∧
      0 ≤ (v-c.base g)/c.step g ∧ (v-c.base g)/c.step g ≤ c.boundG g := by
    intro g
    have hs : t.caps g < 10 := by unfold GroupTable.caps; omega
    apply hc.2.2.1 g ⟨n % t.mods g, (hcap g).trans_lt hs⟩ (hcap g)
    · have hh := rem_compat n (t.mods g) (t.mods t.main) (Nat.gcd (t.mods g) (t.mods t.main))
        (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)
      simpa only [hr] using hh
    · exact t.even_data hv h hmap g
  apply select_parameters (fun g => ((n % t.mods g : ℕ) : ℤ)) c.base c.step c.boundG c.var c.sel c.bound
    hc.1 ?_ (fun _ => rfl) hc.2.1 hd
  intro g i
  constructor
  · intro hh
    simp only [CaseInput.sel, if_pos hh]
  · intro hh
    simp only [CaseInput.sel, if_neg hh]

lemma CaseInput.sound {L G N n r : ℕ} (c : CaseInput G N) (t : GroupTable L G) (a : ArithCert L N)
    (hv : t.Valid) (hc : c.Valid t r) (ha : a.Valid (c.A t) (c.rhs t) c.bound (c.nk t) (c.nc t))
    (h : RemData n L) (hcap : ∀ g, n % t.mods g ≤ t.caps g)
    (hmap : ∀ i, n % (i.val+2) = n % t.mods (t.mapping i))
    (hr : n % t.mods t.main = r) : (n : ℤ) ∈ allowed266181 := by
  obtain ⟨u,hg,hu⟩ := c.parameters t hv hc h hcap hmap hr
  have hn := grouped_number h t.mods t.mapping t.co hmap hv.2.2.2.2.2
  have hnum := parameter_number (n : ℤ) (fun g => ((n % t.mods g : ℕ) : ℤ)) t.co c.base c.sel
    u (c.nk t) (c.nc t) hn hg hc.2.2.2.1 hc.2.2.2.2.1
  have hrm : ∀ j : Fin L, ((n % (j.val+2) : ℕ) : ℤ) = c.rowBase t j + intLin (c.rowSel t j) u := by
    intro j
    rw [hmap j]
    exact hg (t.mapping j)
  have hmod : ∀ j : Fin L, sourceMods L j ∣ (n : ℤ) - ((n % (j.val+2) : ℕ) : ℤ) := by
    intro j
    exact source_mod n (j.val+2)
  have hco := hc.2.2.2.2.2.1
  have hb := hc.2.2.2.2.2.2
  have hm := source_to_model (n : ℤ) (fun j : Fin L => ((n % (j.val+2) : ℕ) : ℤ))
    (c.rowBase t) (c.rowSel t) (c.A t) (c.nc t) (c.nk t) u (sourceMods L) (c.rhs t) hnum hrm hmod hco hb
  rw [hnum]
  exact a.sound (c.A t) (c.rhs t) c.bound (c.nk t) (c.nc t) ha u hu hm

inductive LengthCase (L G : ℕ) where
  | normal (N : ℕ) (c : CaseInput G N) (a : ArithCert L N)
  | empty (g : Fin G)

def LengthCase.Valid {L G : ℕ} (b : LengthCase L G) (t : GroupTable L G) (r : ℕ) : Prop :=
  match b with
  | .normal _ c a => c.Valid t r ∧ a.Valid (c.A t) (c.rhs t) c.bound (c.nk t) (c.nc t)
  | .empty g => ∀ w : Fin 10, w.val ≤ t.caps g →
      w.val % Nat.gcd (t.mods g) (t.mods t.main) = r % Nat.gcd (t.mods g) (t.mods t.main) →
      (t.flags g = true → w.val % 2 = 0) → False

instance {L G : ℕ} (b : LengthCase L G) (t : GroupTable L G) (r : ℕ) : Decidable (b.Valid t r) := by
  cases b <;> unfold LengthCase.Valid <;> infer_instance

lemma LengthCase.sound {L G n r : ℕ} (b : LengthCase L G) (t : GroupTable L G) (hv : t.Valid)
    (hb : b.Valid t r) (h : RemData n L) (hcap : ∀ g, n % t.mods g ≤ t.caps g)
    (hmap : ∀ i, n % (i.val+2) = n % t.mods (t.mapping i))
    (hr : n % t.mods t.main = r) : (n : ℤ) ∈ allowed266181 := by
  cases b with
  | normal N c a => exact c.sound t a hv hb.1 hb.2 h hcap hmap hr
  | empty g =>
    have hs : t.caps g < 10 := by unfold GroupTable.caps; omega
    have hc := rem_compat n (t.mods g) (t.mods t.main) (Nat.gcd (t.mods g) (t.mods t.main))
      (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)
    rw [hr] at hc
    exact (hb ⟨n % t.mods g, (hcap g).trans_lt hs⟩ (hcap g) hc (t.even_data hv h hmap g)).elim

lemma classify_table {L G : ℕ} (t : GroupTable L G) (hv : t.Valid) (cs : Fin 5 → LengthCase L G)
    (hc : ∀ i : Fin 5, (cs i).Valid t (2*i.val+1)) (n : ℕ) (h : RemData n L) :
    (n : ℤ) ∈ allowed266181 := by
  obtain ⟨hcap,hm⟩ := t.data hv h
  have hb : n % t.mods t.main ≤ 9 := by have hh := hcap t.main; unfold GroupTable.caps at hh; omega
  have ho : (n % t.mods t.main) % 2 = 1 := by
    rw [Nat.mod_mod_of_dvd n hv.2.2.2.1]
    exact h.odd
  have hr : n % t.mods t.main = 1 ∨ n % t.mods t.main = 3 ∨ n % t.mods t.main = 5 ∨
      n % t.mods t.main = 7 ∨ n % t.mods t.main = 9 := by omega
  rcases hr with hr | hr | hr | hr | hr
  · exact (cs ⟨0,by decide⟩).sound t hv (hc _) h hcap hm hr
  · exact (cs ⟨1,by decide⟩).sound t hv (hc _) h hcap hm hr
  · exact (cs ⟨2,by decide⟩).sound t hv (hc _) h hcap hm hr
  · exact (cs ⟨3,by decide⟩).sound t hv (hc _) h hcap hm hr
  · exact (cs ⟨4,by decide⟩).sound t hv (hc _) h hcap hm hr

end D7Digit266181

namespace D7Digit266181

def unzig (n : ℕ) : ℤ := if n % 2 = 0 then (n/2 : ℕ) else -((n/2+1 : ℕ) : ℤ)

def denseAt (B code i : ℕ) : ℤ := unzig (code / B^i % B)

def denseVec (N B code : ℕ) : Fin N → ℤ := fun i => denseAt B code i.val

def denseMat (M N B code : ℕ) : Fin M → Fin N → ℤ :=
  fun i j => denseAt B code (i.val*N+j.val)

def sparseList (B : ℕ) : ℕ → ℕ → List ℤ × ℕ
  | 0, code => ([],code)
  | k+1, code =>
    let nonzero := code % 2
    let value := if nonzero = 0 then 0 else unzig (code/2%B)
    let rest := if nonzero = 0 then code/2 else code/(2*B)
    let tail := sparseList B k rest
    (value :: tail.1,tail.2)

def sparseVec (N B code : ℕ) : Fin N → ℤ := fun i => (sparseList B N code).1.getD i.val 0

def sparseMat (M N B code : ℕ) : Fin M → Fin N → ℤ :=
  fun i j => (sparseList B (M*N) code).1.getD (i.val*N+j.val) 0

end D7Digit266181
namespace D7Digit266181
abbrev dv := denseVec
abbrev dm := denseMat
abbrev sv := sparseVec
abbrev sm := sparseMat
end D7Digit266181

namespace D7Digit266181
abbrev dr (N B code : ℕ) (j : ℕ) (k : Fin N) : ℤ := denseAt B code (j*N+k.val)
abbrev sr (M N B code : ℕ) (j : ℕ) (k : Fin N) : ℤ := (sparseList B (M*N) code).1.getD (j*N+k.val) 0
end D7Digit266181

namespace D7Digit266181
def t9 : GroupTable 9 9 := {
 trees := ![(.atom 2),(.atom 3),(.atom 4),(.atom 5),(.atom 6),(.atom 7),(.atom 8),(.atom 9),(.atom 10)]
 mapping := ![0,1,2,3,4,5,6,7,8]
 reps := ![2,3,4,5,6,7,8,9,10]
 main := 8
 tens := 0
 coefficients := ![(10^8),(10^7),(10^6),100000,10000,1000,100,10,1]
}
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem t9ok : t9.Valid := by decide +kernel
def b9r1 : LengthCase 9 9 := .normal 6
 {base := ![1,0,1,1,1,0,1,0,1], step := ![1,1,2,1,2,1,2,1,1], boundG := ![0,2,1,0,2,6,3,8,0], var := ![1,2,4,5,6,7],
  numConst := 101110101, numCoef := ![(10^7),2000000,20000,1000,200,10],
  rows := (sr 9 6 (2^4) 0x24a94953906c6a54b6298931012122a4a9480), right := (denseAt (2^4) 0x68c80000) }
 (.full 2520 (sm 6 6 (2^11) 0x1670c73210a137127f1691675a13c159f1df0791b96df1410514ff2d1a511df59f1e13bf9d99d701699891418215516e1) (dm 6 6 (2^4) 0x1162a7224453005605442301610020220422) (sm 6 9 (2^12) 0x78f5eeb8b61f298da78c0b49b344b270f2bdcb4e40062063975f786bb29f19f718985191e4b2974d804700580e405e00880348daa614a2afa922f5cf6) ![3,(-3),1,2,1,3] (dv 6 (2^1) 0x12) ![1,1,1,0,0,1]
 (.split 5 0 (.infeasible (dv 6 (2^3) 0x80b7)) (.infeasible (dv 6 (2^3) 0x5c))))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b9r1ok : b9r1.Valid t9 1 := by decide +kernel
def b9r3 : LengthCase 9 9 := .normal 6
 {base := ![1,0,1,3,1,0,1,0,3], step := ![1,1,2,1,2,1,2,1,1], boundG := ![0,2,1,0,2,6,3,8,0], var := ![1,2,4,5,6,7],
  numConst := 101310103, numCoef := ![(10^7),2000000,20000,1000,200,10],
  rows := (sr 9 6 (2^4) 0x24a94953906c6a54b6298931012122a4a9480), right := (denseAt (2^5) 0x8104001080) }
 (.full 2520 (sm 6 6 (2^11) 0x1670c73210a137127f1691675a13c159f1df0791b96df1410514ff2d1a511df59f1e13bf9d99d701699891418215516e1) (dm 6 6 (2^4) 0x1162a7224453005605442301610020220422) (sm 6 9 (2^12) 0x78f5eeb8b61f298da78c0b49b344b270f2bdcb4e40062063975f786bb29f19f718985191e4b2974d804700580e405e00880348daa614a2afa922f5cf6) ![0,(-3),1,1,1,6] (dv 6 (2^2) 0x15c) ![1,0,1,0,0,0]
 (.split 1 (-1) (.infeasible (dv 6 (2^3) 0x10b7)) (.split 2 0 (.infeasible ![(-3),4,0,3,0,0]) (.infeasible ![0,0,1,0,(-2),0]))))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b9r3ok : b9r3.Valid t9 3 := by decide +kernel
def b9r5 : LengthCase 9 9 := .normal 6
 {base := ![1,0,1,0,1,0,1,0,5], step := ![1,1,2,1,2,1,2,1,1], boundG := ![0,2,1,0,2,6,3,8,0], var := ![1,2,4,5,6,7],
  numConst := 101010105, numCoef := ![(10^7),2000000,20000,1000,200,10],
  rows := (sr 9 6 (2^4) 0x24a94953906c6a54b6298931012122a4a9480), right := (denseAt (2^4) 0x80000) }
 (.full 2520 (sm 6 6 (2^11) 0x1670c73210a137127f1691675a13c159f1df0791b96df1410514ff2d1a511df59f1e13bf9d99d701699891418215516e1) (dm 6 6 (2^4) 0x1162a7224453005605442301610020220422) (sm 6 9 (2^12) 0x78f5eeb8b61f298da78c0b49b344b270f2bdcb4e40062063975f786bb29f19f718985191e4b2974d804700580e405e00880348daa614a2afa922f5cf6) ![0,0,1,3,2,6] (dv 6 (2^1) 0x17) ![1,1,0,0,0,0]
 (.split 0 (-1) (.infeasible ![0,1,1,0,1,0]) (.split 4 (-1) (.infeasible (dv 6 (2^1) 0x2)) (.split 2 (-1) (.infeasible (dv 6 (2^1) 0x4)) (.split 0 0 (.split 1 (-1) (.infeasible ![0,1,0,0,0,0]) (.split 1 0 (.known ![0,0,0,0,0,0]) (.infeasible ![0,0,0,0,0,(-1)]))) (.infeasible (dv 6 (2^1) 0x4)))))))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b9r5ok : b9r5.Valid t9 5 := by decide +kernel
def b9r7 : LengthCase 9 9 := .normal 6
 {base := ![1,0,1,2,1,0,1,0,7], step := ![1,1,2,1,2,1,2,1,1], boundG := ![0,2,1,0,2,6,3,8,0], var := ![1,2,4,5,6,7],
  numConst := 101210107, numCoef := ![(10^7),2000000,20000,1000,200,10],
  rows := (sr 9 6 (2^4) 0x24a94953906c6a54b6298931012122a4a9480), right := (denseAt (2^4) 0xac400440) }
 (.full 2520 (sm 6 6 (2^11) 0x1670c73210a137127f1691675a13c159f1df0791b96df1410514ff2d1a511df59f1e13bf9d99d701699891418215516e1) (dm 6 6 (2^4) 0x1162a7224453005605442301610020220422) (sm 6 9 (2^12) 0x78f5eeb8b61f298da78c0b49b344b270f2bdcb4e40062063975f786bb29f19f718985191e4b2974d804700580e405e00880348daa614a2afa922f5cf6) ![1,(-1),0,4,1,4] (dv 6 (2^1) 0x12) ![1,1,1,1,0,0]
 (.split 3 0 (.split 0 0 (.split 1 0 (.infeasible ![0,2,3,0,0,0]) (.split 2 0 (.split 4 (-1) (.infeasible ![0,0,1,0,0,0]) (.known ![0,1,0,0,0,0])) (.infeasible ![0,0,1,0,0,0]))) (.split 1 (-1) (.infeasible (dv 6 (2^2) 0x10b)) (.split 1 0 (.split 2 0 (.split 4 (-1) (.infeasible (dv 6 (2^1) 0x2)) (.known ![1,0,0,0,0,0])) (.infeasible ![0,0,1,0,(-2),0])) (.split 2 0 (.split 4 (-1) (.infeasible (dv 6 (2^1) 0x2)) (.known ![1,1,0,0,0,0])) (.infeasible (sv 6 (2^3) 0xb06)))))) (.infeasible (dv 6 (2^4) 0x4138))))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b9r7ok : b9r7.Valid t9 7 := by decide +kernel
def b9r9 : LengthCase 9 9 := .normal 6
 {base := ![1,0,1,4,1,0,1,0,9], step := ![1,1,2,1,2,1,2,1,1], boundG := ![0,2,1,0,2,6,3,8,0], var := ![1,2,4,5,6,7],
  numConst := 101410109, numCoef := ![(10^7),2000000,20000,1000,200,10],
  rows := (sr 9 6 (2^4) 0x24a94953906c6a54b6298931012122a4a9480), right := (denseAt (2^4) 0x28840020) }
 (.full 2520 (sm 6 6 (2^11) 0x1670c73210a137127f1691675a13c159f1df0791b96df1410514ff2d1a511df59f1e13bf9d99d701699891418215516e1) (dm 6 6 (2^4) 0x1162a7224453005605442301610020220422) (sm 6 9 (2^12) 0x78f5eeb8b61f298da78c0b49b344b270f2bdcb4e40062063975f786bb29f19f718985191e4b2974d804700580e405e00880348daa614a2afa922f5cf6) ![(-1),(-1),2,3,3,5] (dv 6 (2^1) 0x1f) ![0,1,0,0,0,0]
 (.split 1 (-1) (.split 2 (-1) (.infeasible ![0,1,0,0,0,3]) (.split 0 (-1) (.infeasible ![0,2,3,0,0,0]) (.split 3 (-1) (.infeasible ![0,2,3,0,0,0]) (.split 4 (-1) (.known (dv 6 (2^1) 0x12)) (.infeasible ![0,1,0,0,0,0]))))) (.split 0 (-1) (.split 4 (-1) (.infeasible ![0,0,1,0,1,0]) (.infeasible ![0,1,0,0,0,0])) (.split 4 (-1) (.infeasible (dv 6 (2^1) 0x2)) (.split 3 (-1) (.infeasible ![(-2),0,1,0,0,0]) (.infeasible ![2,0,(-1),0,0,0]))))))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b9r9ok : b9r9.Valid t9 9 := by decide +kernel
def cs9 : Fin 5 → LengthCase 9 9 := ![b9r1,b9r3,b9r5,b9r7,b9r9]
theorem classify9 (n : ℕ) (h : RemData n 9) : (n : ℤ) ∈ allowed266181 := by
 apply classify_table t9 t9ok cs9 ?_ n h
 intro i
 fin_cases i
 · exact b9r1ok
 · exact b9r3ok
 · exact b9r5ok
 · exact b9r7ok
 · exact b9r9ok
end D7Digit266181

namespace D7Digit266181
def t10 : GroupTable 10 9 := {
 trees := ![(.atom 2),(.atom 3),(.atom 4),(.atom 5),(.atom 6),(.atom 7),(.atom 8),(.atom 9),(.last)]
 mapping := ![0,1,2,3,4,5,6,7,8,8]
 reps := ![2,3,4,5,6,7,8,9,10]
 main := 8
 tens := 0
 coefficients := ![(10^9),(10^8),(10^7),(10^6),100000,10000,1000,100,11]
}
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem t10ok : t10.Valid := by decide +kernel
def b10r1 : LengthCase 10 9 := .normal 6
 {base := ![1,0,1,1,1,0,1,0,1], step := ![1,1,2,1,2,1,2,1,1], boundG := ![0,2,1,0,2,6,3,8,0], var := ![1,2,4,5,6,7],
  numConst := 1011101011, numCoef := ![(10^8),20000000,200000,10000,2000,100],
  rows := (sr 10 6 (2^5) 0x59459651401229248a8b204aa69ac92892889440024292292480), right := (denseAt (2^4) 0x804c600440) }
 (.full 27720 (dm 6 6 (2^14) 0x8c9c0b42d001df1c1c0f05f9c2e358bc04f1360bdf1c1c2432f809ff65dd30f095d34c103d35f2e40e5f1dfde78473cf003fbc77f437cca738421c049210df) (dm 6 6 (2^4) 0x94610837b103232179084585081630004645) (sm 6 10 (2^15) 0x16154256a637b62a650327d45829d22f6a3f0751d418a61dd46ca79362a91764a6bd9592fccecbabe96a995727aa837ae0bd5a31c8b4624d62a837dcb942a42e9382774214779e3d215085b1c24dd46e5a584ad2a5d7a) ![2,3,2,2,3,5] ![0,0,0,1,0,0] ![0,0,0,1,0,1]
 (.infeasible ![0,1,0,0,0,0]))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b10r1ok : b10r1.Valid t10 1 := by decide +kernel
def b10r3 : LengthCase 10 9 := .normal 6
 {base := ![1,0,1,3,1,0,1,0,3], step := ![1,1,2,1,2,1,2,1,1], boundG := ![0,2,1,0,2,6,3,8,0], var := ![1,2,4,5,6,7],
  numConst := 1013101033, numCoef := ![(10^8),20000000,200000,10000,2000,100],
  rows := (sr 10 6 (2^5) 0x59459651401229248a8b204aa69ac92892889440024292292480), right := (denseAt (2^4) 0x80a0000040) }
 (.gap 27720 (dv 6 (2^13) 0x4af34c207cd7d720e5f) ![3,(-2),1,4,0,6] (sv 10 (2^15) 0x5c9eaa0deb82f568c722d189358aa) 1)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b10r3ok : b10r3.Valid t10 3 := by decide +kernel
def b10r5 : LengthCase 10 9 := .normal 6
 {base := ![1,0,1,0,1,0,1,0,5], step := ![1,1,2,1,2,1,2,1,1], boundG := ![0,2,1,0,2,6,3,8,0], var := ![1,2,4,5,6,7],
  numConst := 1010101055, numCoef := ![(10^8),20000000,200000,10000,2000,100],
  rows := (sr 10 6 (2^5) 0x59459651401229248a8b204aa69ac92892889440024292292480), right := (denseAt (2^5) 0x2404108401040) }
 (.full 27720 (dm 6 6 (2^14) 0x8c9c0b42d001df1c1c0f05f9c2e358bc04f1360bdf1c1c2432f809ff65dd30f095d34c103d35f2e40e5f1dfde78473cf003fbc77f437cca738421c049210df) (dm 6 6 (2^4) 0x94610837b103232179084585081630004645) (sm 6 10 (2^15) 0x16154256a637b62a650327d45829d22f6a3f0751d418a61dd46ca79362a91764a6bd9592fccecbabe96a995727aa837ae0bd5a31c8b4624d62a837dcb942a42e9382774214779e3d215085b1c24dd46e5a584ad2a5d7a) ![4,1,3,4,3,4] ![0,0,0,0,0,0] ![0,0,0,0,1,0]
 (.infeasible ![(-3),0,0,1,0,0]))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b10r5ok : b10r5.Valid t10 5 := by decide +kernel
def b10r7 : LengthCase 10 9 := .normal 6
 {base := ![1,0,1,2,1,0,1,0,7], step := ![1,1,2,1,2,1,2,1,1], boundG := ![0,2,1,0,2,6,3,8,0], var := ![1,2,4,5,6,7],
  numConst := 1012101077, numCoef := ![(10^8),20000000,200000,10000,2000,100],
  rows := (sr 10 6 (2^5) 0x59459651401229248a8b204aa69ac92892889440024292292480), right := (denseAt (2^5) 0x2407218400040) }
 (.full 27720 (dm 6 6 (2^14) 0x8c9c0b42d001df1c1c0f05f9c2e358bc04f1360bdf1c1c2432f809ff65dd30f095d34c103d35f2e40e5f1dfde78473cf003fbc77f437cca738421c049210df) (dm 6 6 (2^4) 0x94610837b103232179084585081630004645) (sm 6 10 (2^15) 0x16154256a637b62a650327d45829d22f6a3f0751d418a61dd46ca79362a91764a6bd9592fccecbabe96a995727aa837ae0bd5a31c8b4624d62a837dcb942a42e9382774214779e3d215085b1c24dd46e5a584ad2a5d7a) ![0,0,(-2),2,0,3] ![0,0,0,0,(-1),0] ![1,0,0,0,0,0]
 (.infeasible ![16,0,22,(-9),0,0]))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b10r7ok : b10r7.Valid t10 7 := by decide +kernel
def b10r9 : LengthCase 10 9 := .normal 6
 {base := ![1,0,1,4,1,0,1,0,9], step := ![1,1,2,1,2,1,2,1,1], boundG := ![0,2,1,0,2,6,3,8,0], var := ![1,2,4,5,6,7],
  numConst := 1014101099, numCoef := ![(10^8),20000000,200000,10000,2000,100],
  rows := (sr 10 6 (2^5) 0x59459651401229248a8b204aa69ac92892889440024292292480), right := (denseAt (2^5) 0x240130c401040) }
 (.full 27720 (dm 6 6 (2^14) 0x8c9c0b42d001df1c1c0f05f9c2e358bc04f1360bdf1c1c2432f809ff65dd30f095d34c103d35f2e40e5f1dfde78473cf003fbc77f437cca738421c049210df) (dm 6 6 (2^4) 0x94610837b103232179084585081630004645) (sm 6 10 (2^15) 0x16154256a637b62a650327d45829d22f6a3f0751d418a61dd46ca79362a91764a6bd9592fccecbabe96a995727aa837ae0bd5a31c8b4624d62a837dcb942a42e9382774214779e3d215085b1c24dd46e5a584ad2a5d7a) ![3,1,1,5,(-1),3] (dv 6 (2^1) 0x21) ![0,1,0,0,0,0]
 (.infeasible ![(-16),9,(-22),0,21,0]))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b10r9ok : b10r9.Valid t10 9 := by decide +kernel
def cs10 : Fin 5 → LengthCase 10 9 := ![b10r1,b10r3,b10r5,b10r7,b10r9]
theorem classify10 (n : ℕ) (h : RemData n 10) : (n : ℤ) ∈ allowed266181 := by
 apply classify_table t10 t10ok cs10 ?_ n h
 intro i
 fin_cases i
 · exact b10r1ok
 · exact b10r3ok
 · exact b10r5ok
 · exact b10r7ok
 · exact b10r9ok
end D7Digit266181

namespace D7Digit266181
def t11 : GroupTable 11 10 := {
 trees := ![(.atom 2),(.atom 3),(.atom 4),(.atom 5),(.atom 6),(.atom 7),(.atom 8),(.atom 9),(.atom 11),(.last)]
 mapping := ![0,1,2,3,4,5,6,7,9,8,9]
 reps := ![2,3,4,5,6,7,8,9,11,10]
 main := 9
 tens := 0
 coefficients := ![(10^10),(10^9),(10^8),(10^7),(10^6),100000,10000,1000,10,101]
}
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem t11ok : t11.Valid := by decide +kernel
def b11r1 : LengthCase 11 10 := .normal 4
 {base := (dv 10 (2^2) 0x8a2aa), step := ![1,1,1,1,1,1,4,3,1,1], boundG := ![0,0,0,0,0,6,1,2,9,0], var := ![5,6,7,8],
  numConst := 11111011101, numCoef := ![100000,40000,3000,10],
  rows := (sr 11 4 (2^5) 0x5245196146901488a4911a8928a24510240a1450), right := (denseAt (2^5) 0x22001218800040) }
 (.full 27720 (dm 4 4 (2^14) 0x4bece101c2059f07d0b3f19a17c0342c2cf65dc5f020d2760419cd20) (dm 4 4 (2^5) 0x79902184d038d6222024) (sm 4 11 (2^15) 0x8f901a6a094bac415e1d2f10130542636916c9be2e2fbc4f8026243fb996b193705c5ee9a402a14b23dc9691b88661796de) ![5,2,(-2),6] ![0,0,0,0] ![1,0,0,0]
 (.infeasible ![(-1),(-2),0,0]))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b11r1ok : b11r1.Valid t11 1 := by decide +kernel
def b11r3 : LengthCase 11 10 := .normal 4
 {base := ![1,0,3,3,3,0,3,0,0,3], step := ![1,1,1,1,1,1,4,3,1,1], boundG := ![0,0,0,0,0,6,1,2,9,0], var := ![5,6,7,8],
  numConst := 10333030303, numCoef := ![100000,40000,3000,10],
  rows := (sr 11 4 (2^5) 0x5245196146901488a4911a8928a24510240a1450), right := (denseAt (2^5) 0x42408218400080) }
 (.full 27720 (dm 4 4 (2^14) 0x4bece101c2059f07d0b3f19a17c0342c2cf65dc5f020d2760419cd20) (dm 4 4 (2^5) 0x79902184d038d6222024) (sm 4 11 (2^15) 0x8f901a6a094bac415e1d2f10130542636916c9be2e2fbc4f8026243fb996b193705c5ee9a402a14b23dc9691b88661796de) ![6,0,1,2] ![0,0,0,0] ![0,0,0,0]
 (.known ![0,0,0,0]))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b11r3ok : b11r3.Valid t11 3 := by decide +kernel
def b11r5 : LengthCase 11 10 := .normal 4
 {base := ![1,2,1,0,5,0,1,2,0,5], step := ![1,1,1,1,1,1,4,3,1,1], boundG := ![0,0,0,0,0,6,1,2,9,0], var := ![5,6,7,8],
  numConst := 12105012505, numCoef := ![100000,40000,3000,10],
  rows := (sr 11 4 (2^5) 0x5245196146901488a4911a8928a24510240a1450), right := (denseAt (2^5) 0x22007008800040) }
 (.full 27720 (dm 4 4 (2^14) 0x4bece101c2059f07d0b3f19a17c0342c2cf65dc5f020d2760419cd20) (dm 4 4 (2^5) 0x79902184d038d6222024) (sm 4 11 (2^15) 0x8f901a6a094bac415e1d2f10130542636916c9be2e2fbc4f8026243fb996b193705c5ee9a402a14b23dc9691b88661796de) ![6,1,0,6] ![0,0,0,0] ![0,0,0,0]
 (.known ![0,0,0,0]))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b11r5ok : b11r5.Valid t11 5 := by decide +kernel
def b11r7 : LengthCase 11 10 := .normal 4
 {base := ![1,1,3,2,1,0,3,1,0,7], step := ![1,1,1,1,1,1,4,3,1,1], boundG := ![0,0,0,0,0,6,1,2,9,0], var := ![5,6,7,8],
  numConst := 11321031707, numCoef := ![100000,40000,3000,10],
  rows := (sr 11 4 (2^5) 0x5245196146901488a4911a8928a24510240a1450), right := (denseAt (2^5) 0x41002004400080) }
 (.full 27720 (dm 4 4 (2^14) 0x4bece101c2059f07d0b3f19a17c0342c2cf65dc5f020d2760419cd20) (dm 4 4 (2^5) 0x79902184d038d6222024) (sm 4 11 (2^15) 0x8f901a6a094bac415e1d2f10130542636916c9be2e2fbc4f8026243fb996b193705c5ee9a402a14b23dc9691b88661796de) ![1,1,3,6] ![0,0,0,0] ![0,0,0,0]
 (.infeasible ![0,0,(-1),0]))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b11r7ok : b11r7.Valid t11 7 := by decide +kernel
def b11r9 : LengthCase 11 10 := .normal 4
 {base := ![1,0,1,4,3,0,1,0,0,9], step := ![1,1,1,1,1,1,4,3,1,1], boundG := ![0,0,0,0,0,6,1,2,9,0], var := ![5,6,7,8],
  numConst := 10143010909, numCoef := ![100000,40000,3000,10],
  rows := (sr 11 4 (2^5) 0x5245196146901488a4911a8928a24510240a1450), right := (denseAt (2^5) 0x40808210400080) }
 (.full 27720 (dm 4 4 (2^14) 0x4bece101c2059f07d0b3f19a17c0342c2cf65dc5f020d2760419cd20) (dm 4 4 (2^5) 0x79902184d038d6222024) (sm 4 11 (2^15) 0x8f901a6a094bac415e1d2f10130542636916c9be2e2fbc4f8026243fb996b193705c5ee9a402a14b23dc9691b88661796de) ![(-1),(-1),3,4] ![0,0,1,0] ![0,0,1,0]
 (.infeasible ![(-1),0,0,0]))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b11r9ok : b11r9.Valid t11 9 := by decide +kernel
def cs11 : Fin 5 → LengthCase 11 10 := ![b11r1,b11r3,b11r5,b11r7,b11r9]
theorem classify11 (n : ℕ) (h : RemData n 11) : (n : ℤ) ∈ allowed266181 := by
 apply classify_table t11 t11ok cs11 ?_ n h
 intro i
 fin_cases i
 · exact b11r1ok
 · exact b11r3ok
 · exact b11r5ok
 · exact b11r7ok
 · exact b11r9ok
end D7Digit266181

namespace D7Digit266181
def t12 : GroupTable 12 11 := {
 trees := ![(.atom 2),(.atom 3),(.atom 4),(.atom 5),(.atom 6),(.atom 7),(.atom 8),(.atom 9),(.atom 11),(.atom 12),(.last)]
 mapping := ![0,1,2,3,4,5,6,7,10,8,9,10]
 reps := ![2,3,4,5,6,7,8,9,11,12,10]
 main := 10
 tens := 0
 coefficients := ![(10^11),(10^10),(10^9),(10^8),(10^7),(10^6),100000,10000,100,10,1001]
}
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem t12ok : t12.Valid := by decide +kernel
def b12r1 : LengthCase 12 11 := .normal 8
 {base := (dv 11 (2^2) 0x2822a2), step := ![1,1,2,1,2,1,2,1,1,2,1], boundG := ![0,2,1,0,2,6,3,8,9,4,0], var := ![1,2,4,5,6,7,8,9],
  numConst := 101110101011, numCoef := ![(10^10),(2*10^9),20000000,(10^6),200000,10000,100,20],
  rows := (sr 12 8 (2^5) 0x3b29b08aeda6b28a30a30c28ca165165945002451229248a8a2641925134caa8928a24a2251000091228a48a49200), right := (denseAt (2^4) 0x84802c840420) }
 (.full 360360 (dm 8 8 (2^17) 0x36604d57c6cbe950f1d881b300a5f0365f2a2fc979c54608bec62701517c10e02a3021c00b99c437e1cd44ebf90e02408e21bf3c00149fc77fecfa810681e0021b103bff8ee39aa3c8160c6e80577addc05870f81f374f8a4fc6ea0a7d0b7bf9ba7d8d803750733c157c3606072ff5667bbafc6e50c16f4703ae68263400ca844e7d1cc0fd1f31a0) (sm 8 8 (2^4) 0x4d73b523db16aced89c71596e3c9592b5278a25339c699d294a20c71a34d) (sm 8 12 (2^19) 0x64b45058c10a99508ffaaa17fa3de797737872e3484a442a30a634671cdf657b059a605297315f8810fed4aad088a91e58c6f4b6dc501d5e1e7a6989b6cf1668e61d483fb3c5fbc05a3992478edd558d11dd363d6da1d1ba4a5910251f8f313fdaa6854a53c95d74c1dffc3878a379d588b15256deeb682e078e5979d9a731895b9acd2718678ab84aa1ed1c491ade8aa4ad07f13b3e7420b348c60b08b6e07937dba9180285b6b92254db8ae5217364f04cafa02b077e) ![0,3,(-2),0,(-1),6,8,1] (dv 8 (2^2) 0x1d) ![1,0,0,0,0,0,1,1]
 (.split 1 (-2) (.infeasible ![0,0,0,0,0,0,0,1]) (.split 6 0 (.infeasible (dv 8 (2^2) 0x320c)) (.infeasible (dv 8 (2^6) 0x26ca7c031)))))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b12r1ok : b12r1.Valid t12 1 := by decide +kernel
def b12r3 : LengthCase 12 11 := .normal 8
 {base := ![1,0,1,3,1,0,1,0,0,1,3], step := ![1,1,2,1,2,1,2,1,1,2,1], boundG := ![0,2,1,0,2,6,3,8,9,4,0], var := ![1,2,4,5,6,7,8,9],
  numConst := 101310103013, numCoef := ![(10^10),(2*10^9),20000000,(10^6),200000,10000,100,20],
  rows := (sr 12 8 (2^5) 0x3b29b08aeda6b28a30a30c28ca165165945002451229248a8a2641925134caa8928a24a2251000091228a48a49200), right := (denseAt (2^5) 0x140804200400040) }
 (.full 360360 (dm 8 8 (2^17) 0x36604d57c6cbe950f1d881b300a5f0365f2a2fc979c54608bec62701517c10e02a3021c00b99c437e1cd44ebf90e02408e21bf3c00149fc77fecfa810681e0021b103bff8ee39aa3c8160c6e80577addc05870f81f374f8a4fc6ea0a7d0b7bf9ba7d8d803750733c157c3606072ff5667bbafc6e50c16f4703ae68263400ca844e7d1cc0fd1f31a0) (sm 8 8 (2^4) 0x4d73b523db16aced89c71596e3c9592b5278a25339c699d294a20c71a34d) (sm 8 12 (2^19) 0x64b45058c10a99508ffaaa17fa3de797737872e3484a442a30a634671cdf657b059a605297315f8810fed4aad088a91e58c6f4b6dc501d5e1e7a6989b6cf1668e61d483fb3c5fbc05a3992478edd558d11dd363d6da1d1ba4a5910251f8f313fdaa6854a53c95d74c1dffc3878a379d588b15256deeb682e078e5979d9a731895b9acd2718678ab84aa1ed1c491ade8aa4ad07f13b3e7420b348c60b08b6e07937dba9180285b6b92254db8ae5217364f04cafa02b077e) (dv 8 (2^4) 0x48ac6431) (dv 8 (2^1) 0x4b) ![1,1,0,0,0,0,0,1]
 (.split 3 (-1) (.infeasible (sv 8 (2^3) 0x16503)) (.infeasible ![5,9,(-6),0,0,1,0,0])))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b12r3ok : b12r3.Valid t12 3 := by decide +kernel
def b12r5 : LengthCase 12 11 := .normal 8
 {base := ![1,0,1,0,1,0,1,0,0,1,5], step := ![1,1,2,1,2,1,2,1,1,2,1], boundG := ![0,2,1,0,2,6,3,8,9,4,0], var := ![1,2,4,5,6,7,8,9],
  numConst := 101010105015, numCoef := ![(10^10),(2*10^9),20000000,(10^6),200000,10000,100,20],
  rows := (sr 12 8 (2^5) 0x3b29b08aeda6b28a30a30c28ca165165945002451229248a8a2641925134caa8928a24a2251000091228a48a49200), right := (denseAt (2^5) 0x451403118801000) }
 (.full 360360 (dm 8 8 (2^17) 0x36604d57c6cbe950f1d881b300a5f0365f2a2fc979c54608bec62701517c10e02a3021c00b99c437e1cd44ebf90e02408e21bf3c00149fc77fecfa810681e0021b103bff8ee39aa3c8160c6e80577addc05870f81f374f8a4fc6ea0a7d0b7bf9ba7d8d803750733c157c3606072ff5667bbafc6e50c16f4703ae68263400ca844e7d1cc0fd1f31a0) (sm 8 8 (2^4) 0x4d73b523db16aced89c71596e3c9592b5278a25339c699d294a20c71a34d) (sm 8 12 (2^19) 0x64b45058c10a99508ffaaa17fa3de797737872e3484a442a30a634671cdf657b059a605297315f8810fed4aad088a91e58c6f4b6dc501d5e1e7a6989b6cf1668e61d483fb3c5fbc05a3992478edd558d11dd363d6da1d1ba4a5910251f8f313fdaa6854a53c95d74c1dffc3878a379d588b15256deeb682e078e5979d9a731895b9acd2718678ab84aa1ed1c491ade8aa4ad07f13b3e7420b348c60b08b6e07937dba9180285b6b92254db8ae5217364f04cafa02b077e) (dv 8 (2^4) 0x1aa6616a) (dv 8 (2^1) 0x47) ![0,1,0,0,0,0,0,1]
 (.infeasible (dv 8 (2^9) 0xe00718c3ca27)))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b12r5ok : b12r5.Valid t12 5 := by decide +kernel
def b12r7 : LengthCase 12 11 := .normal 8
 {base := ![1,0,1,2,1,0,1,0,0,1,7], step := ![1,1,2,1,2,1,2,1,1,2,1], boundG := ![0,2,1,0,2,6,3,8,9,4,0], var := ![1,2,4,5,6,7,8,9],
  numConst := 101210107017, numCoef := ![(10^10),(2*10^9),20000000,(10^6),200000,10000,100,20],
  rows := (sr 12 8 (2^5) 0x3b29b08aeda6b28a30a30c28ca165165945002451229248a8a2641925134caa8928a24a2251000091228a48a49200), right := (denseAt (2^4) 0x2860c0480000) }
 (.full 360360 (dm 8 8 (2^17) 0x36604d57c6cbe950f1d881b300a5f0365f2a2fc979c54608bec62701517c10e02a3021c00b99c437e1cd44ebf90e02408e21bf3c00149fc77fecfa810681e0021b103bff8ee39aa3c8160c6e80577addc05870f81f374f8a4fc6ea0a7d0b7bf9ba7d8d803750733c157c3606072ff5667bbafc6e50c16f4703ae68263400ca844e7d1cc0fd1f31a0) (sm 8 8 (2^4) 0x4d73b523db16aced89c71596e3c9592b5278a25339c699d294a20c71a34d) (sm 8 12 (2^19) 0x64b45058c10a99508ffaaa17fa3de797737872e3484a442a30a634671cdf657b059a605297315f8810fed4aad088a91e58c6f4b6dc501d5e1e7a6989b6cf1668e61d483fb3c5fbc05a3992478edd558d11dd363d6da1d1ba4a5910251f8f313fdaa6854a53c95d74c1dffc3878a379d588b15256deeb682e078e5979d9a731895b9acd2718678ab84aa1ed1c491ade8aa4ad07f13b3e7420b348c60b08b6e07937dba9180285b6b92254db8ae5217364f04cafa02b077e) ![4,(-2),0,2,0,4,4,0] (dv 8 (2^1) 0x3) ![0,1,0,0,1,0,0,0]
 (.infeasible (sv 8 (2^3) 0x19a)))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b12r7ok : b12r7.Valid t12 7 := by decide +kernel
def b12r9 : LengthCase 12 11 := .normal 8
 {base := ![1,0,1,4,1,0,1,0,0,1,9], step := ![1,1,2,1,2,1,2,1,1,2,1], boundG := ![0,2,1,0,2,6,3,8,9,4,0], var := ![1,2,4,5,6,7,8,9],
  numConst := 101410109019, numCoef := ![(10^10),(2*10^9),20000000,(10^6),200000,10000,100,20],
  rows := (sr 12 8 (2^5) 0x3b29b08aeda6b28a30a30c28ca165165945002451229248a8a2641925134caa8928a24a2251000091228a48a49200), right := (denseAt (2^5) 0xb50400314801000) }
 (.full 360360 (dm 8 8 (2^17) 0x36604d57c6cbe950f1d881b300a5f0365f2a2fc979c54608bec62701517c10e02a3021c00b99c437e1cd44ebf90e02408e21bf3c00149fc77fecfa810681e0021b103bff8ee39aa3c8160c6e80577addc05870f81f374f8a4fc6ea0a7d0b7bf9ba7d8d803750733c157c3606072ff5667bbafc6e50c16f4703ae68263400ca844e7d1cc0fd1f31a0) (sm 8 8 (2^4) 0x4d73b523db16aced89c71596e3c9592b5278a25339c699d294a20c71a34d) (sm 8 12 (2^19) 0x64b45058c10a99508ffaaa17fa3de797737872e3484a442a30a634671cdf657b059a605297315f8810fed4aad088a91e58c6f4b6dc501d5e1e7a6989b6cf1668e61d483fb3c5fbc05a3992478edd558d11dd363d6da1d1ba4a5910251f8f313fdaa6854a53c95d74c1dffc3878a379d588b15256deeb682e078e5979d9a731895b9acd2718678ab84aa1ed1c491ade8aa4ad07f13b3e7420b348c60b08b6e07937dba9180285b6b92254db8ae5217364f04cafa02b077e) ![1,1,0,5,(-1),1,6,3] (dv 8 (2^1) 0x2) ![1,1,1,1,0,0,1,0]
 (.split 1 (-1) (.infeasible (sv 8 (2^3) 0x1a907)) (.split 6 0 (.infeasible (sv 8 (2^2) 0x50)) (.infeasible (sv 8 (2^5) 0x149347493)))))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b12r9ok : b12r9.Valid t12 9 := by decide +kernel
def cs12 : Fin 5 → LengthCase 12 11 := ![b12r1,b12r3,b12r5,b12r7,b12r9]
theorem classify12 (n : ℕ) (h : RemData n 12) : (n : ℤ) ∈ allowed266181 := by
 apply classify_table t12 t12ok cs12 ?_ n h
 intro i
 fin_cases i
 · exact b12r1ok
 · exact b12r3ok
 · exact b12r5ok
 · exact b12r7ok
 · exact b12r9ok
end D7Digit266181

namespace D7Digit266181
def t13 : GroupTable 13 12 := {
 trees := ![(.atom 2),(.atom 3),(.atom 4),(.atom 5),(.atom 6),(.atom 7),(.atom 8),(.atom 9),(.atom 11),(.atom 12),(.atom 13),(.last)]
 mapping := ![0,1,2,3,4,5,6,7,11,8,9,10,11]
 reps := ![2,3,4,5,6,7,8,9,11,12,13,10]
 main := 11
 tens := 0
 coefficients := ![(10^12),(10^11),(10^10),(10^9),(10^8),(10^7),(10^6),100000,1000,100,10,10001]
}
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem t13ok : t13.Valid := by decide +kernel
def b13r1 : LengthCase 13 12 := .normal 8
 {base := (dv 12 (2^2) 0x882aa2), step := (dv 12 (2^3) 0x4a2514512), boundG := ![0,2,1,0,2,0,3,8,9,4,9,0], var := ![1,2,4,6,7,8,9,10],
  numConst := 1011111010101, numCoef := ![(10^11),(2*10^10),(2*10^8),2000000,100000,1000,200,10],
  rows := (sr 13 8 (2^5) 0x14a2ce24a30e32ab8a24aaca34b28a30c30a34932d24924d2002922892491490c8351655251155449451244a20048090a48a29249200), right := (denseAt (2^5) 0x18321800214800000) }
 (.full 360360 (dm 8 8 (2^17) 0x697787f7c16800ff04b3b87f7cc2100ff02db40c2fd6da0186009240c2fd6d9e18609bdc069005be00d1f833f869022dd00d1f003c45d7e3f9e8bb00ac7c5d7dfb2e8bb005bdc4e801a4089cf57c5c4e80f2ce89cf09ebb619c1f3e1e000ccfbf340711f1acf261fbce60d0bfa9a06f7c3867c4ffec7ff18058366077fee3d0315678b40608ee3d0) (sm 8 8 (2^5) 0x1b0d145b0c51450e544b0d31510d3c4850cf14b0cb1488e19e29e18f0a24989220c383468d) (sm 8 13 (2^19) 0x1b683c7dd4b7334a98c2524b242c9351f7542ddaa7bd0e04cfb8c1a0bb6e18594ed790e696414306848dbe2dbb9a3476ba2c0bb541aa2d166127bd595a48b02cfc69a8dc2e16ca8c9e97b8ce692d5bdacdbd4314d27a5c7e206b862257b6bb8cb4b08589f72dd5808d7be35dca6c802ba53dce5104a8e415919d48a2ce613084400243905d07ceecf79613203a6f4ab482e83dc34f171d069e62400d2dd52f4e7a3f655b3959a4b6ea72e252071678ce4ce56cd36aa8220e) (dv 8 (2^4) 0x62e65216) (dv 8 (2^1) 0x10) ![0,2,0,0,1,0,0,0]
 (.infeasible (sv 8 (2^4) 0x1688)))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b13r1ok : b13r1.Valid t13 1 := by decide +kernel
def b13r3 : LengthCase 13 12 := .normal 8
 {base := (dv 12 (2^3) 0xc100b2c82), step := (dv 12 (2^3) 0x4a2514512), boundG := ![0,2,1,0,2,0,3,8,9,4,9,0], var := ![1,2,4,6,7,8,9,10],
  numConst := 1013131030103, numCoef := ![(10^11),(2*10^10),(2*10^8),2000000,100000,1000,200,10],
  rows := (sr 13 8 (2^5) 0x14a2ce24a30e32ab8a24aaca34b28a30c30a34932d24924d2002922892491490c8351655251155449451244a20048090a48a29249200), right := (denseAt (2^4) 0x64c024040420) }
 (.full 360360 (dm 8 8 (2^17) 0x697787f7c16800ff04b3b87f7cc2100ff02db40c2fd6da0186009240c2fd6d9e18609bdc069005be00d1f833f869022dd00d1f003c45d7e3f9e8bb00ac7c5d7dfb2e8bb005bdc4e801a4089cf57c5c4e80f2ce89cf09ebb619c1f3e1e000ccfbf340711f1acf261fbce60d0bfa9a06f7c3867c4ffec7ff18058366077fee3d0315678b40608ee3d0) (sm 8 8 (2^5) 0x1b0d145b0c51450e544b0d31510d3c4850cf14b0cb1488e19e29e18f0a24989220c383468d) (sm 8 13 (2^19) 0x1b683c7dd4b7334a98c2524b242c9351f7542ddaa7bd0e04cfb8c1a0bb6e18594ed790e696414306848dbe2dbb9a3476ba2c0bb541aa2d166127bd595a48b02cfc69a8dc2e16ca8c9e97b8ce692d5bdacdbd4314d27a5c7e206b862257b6bb8cb4b08589f72dd5808d7be35dca6c802ba53dce5104a8e415919d48a2ce613084400243905d07ceecf79613203a6f4ab482e83dc34f171d069e62400d2dd52f4e7a3f655b3959a4b6ea72e252071678ce4ce56cd36aa8220e) ![(-2),1,3,3,4,2,3,8] (dv 8 (2^1) 0x22) ![0,1,0,0,1,0,0,0]
 (.infeasible (dv 8 (2^2) 0x3a)))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b13r3ok : b13r3.Valid t13 3 := by decide +kernel
def b13r5 : LengthCase 13 12 := .normal 8
 {base := ![1,0,1,0,1,5,1,0,0,1,0,5], step := (dv 12 (2^3) 0x4a2514512), boundG := ![0,2,1,0,2,0,3,8,9,4,9,0], var := ![1,2,4,6,7,8,9,10],
  numConst := 1010151050105, numCoef := ![(10^11),(2*10^10),(2*10^8),2000000,100000,1000,200,10],
  rows := (sr 13 8 (2^5) 0x14a2ce24a30e32ab8a24aaca34b28a30c30a34932d24924d2002922892491490c8351655251155449451244a20048090a48a29249200), right := (denseAt (2^5) 0x8b40407010400040) }
 (.full 360360 (dm 8 8 (2^17) 0x697787f7c16800ff04b3b87f7cc2100ff02db40c2fd6da0186009240c2fd6d9e18609bdc069005be00d1f833f869022dd00d1f003c45d7e3f9e8bb00ac7c5d7dfb2e8bb005bdc4e801a4089cf57c5c4e80f2ce89cf09ebb619c1f3e1e000ccfbf340711f1acf261fbce60d0bfa9a06f7c3867c4ffec7ff18058366077fee3d0315678b40608ee3d0) (sm 8 8 (2^5) 0x1b0d145b0c51450e544b0d31510d3c4850cf14b0cb1488e19e29e18f0a24989220c383468d) (sm 8 13 (2^19) 0x1b683c7dd4b7334a98c2524b242c9351f7542ddaa7bd0e04cfb8c1a0bb6e18594ed790e696414306848dbe2dbb9a3476ba2c0bb541aa2d166127bd595a48b02cfc69a8dc2e16ca8c9e97b8ce692d5bdacdbd4314d27a5c7e206b862257b6bb8cb4b08589f72dd5808d7be35dca6c802ba53dce5104a8e415919d48a2ce613084400243905d07ceecf79613203a6f4ab482e83dc34f171d069e62400d2dd52f4e7a3f655b3959a4b6ea72e252071678ce4ce56cd36aa8220e) ![1,4,0,0,7,3,0,4] (dv 8 (2^1) 0x32) (dv 8 (2^2) 0x88)
 (.split 3 0 (.infeasible (sv 8 (2^2) 0xa0e)) (.split 1 (-1) (.infeasible (sv 8 (2^5) 0xb192)) (.infeasible ![9,2,0,1,0,0,0,0]))))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b13r5ok : b13r5.Valid t13 5 := by decide +kernel
def b13r7 : LengthCase 13 12 := .normal 8
 {base := ![1,0,1,2,1,0,1,0,0,1,0,7], step := (dv 12 (2^3) 0x4a2514512), boundG := ![0,2,1,0,2,0,3,8,9,4,9,0], var := ![1,2,4,6,7,8,9,10],
  numConst := 1012101070107, numCoef := ![(10^11),(2*10^10),(2*10^8),2000000,100000,1000,200,10],
  rows := (sr 13 8 (2^5) 0x14a2ce24a30e32ab8a24aaca34b28a30c30a34932d24924d2002922892491490c8351655251155449451244a20048090a48a29249200), right := (denseAt (2^5) 0xc351406318801000) }
 (.full 360360 (dm 8 8 (2^17) 0x697787f7c16800ff04b3b87f7cc2100ff02db40c2fd6da0186009240c2fd6d9e18609bdc069005be00d1f833f869022dd00d1f003c45d7e3f9e8bb00ac7c5d7dfb2e8bb005bdc4e801a4089cf57c5c4e80f2ce89cf09ebb619c1f3e1e000ccfbf340711f1acf261fbce60d0bfa9a06f7c3867c4ffec7ff18058366077fee3d0315678b40608ee3d0) (sm 8 8 (2^5) 0x1b0d145b0c51450e544b0d31510d3c4850cf14b0cb1488e19e29e18f0a24989220c383468d) (sm 8 13 (2^19) 0x1b683c7dd4b7334a98c2524b242c9351f7542ddaa7bd0e04cfb8c1a0bb6e18594ed790e696414306848dbe2dbb9a3476ba2c0bb541aa2d166127bd595a48b02cfc69a8dc2e16ca8c9e97b8ce692d5bdacdbd4314d27a5c7e206b862257b6bb8cb4b08589f72dd5808d7be35dca6c802ba53dce5104a8e415919d48a2ce613084400243905d07ceecf79613203a6f4ab482e83dc34f171d069e62400d2dd52f4e7a3f655b3959a4b6ea72e252071678ce4ce56cd36aa8220e) ![2,3,2,1,5,8,(-1),4] (dv 8 (2^1) 0x21) ![0,1,0,1,1,0,0,0]
 (.split 0 (-1) (.infeasible (dv 8 (2^2) 0x22)) (.split 3 0 (.split 1 0 (.infeasible (sv 8 (2^5) 0x25030e)) (.split 5 (-1) (.infeasible (dv 8 (2^2) 0x48)) (.infeasible (sv 8 (2^3) 0x586)))) (.infeasible ![0,2,0,1,0,0,0,0]))))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b13r7ok : b13r7.Valid t13 7 := by decide +kernel
def b13r9 : LengthCase 13 12 := .normal 8
 {base := ![1,0,1,4,1,2,1,0,0,1,0,9], step := (dv 12 (2^3) 0x4a2514512), boundG := ![0,2,1,0,2,0,3,8,9,4,9,0], var := ![1,2,4,6,7,8,9,10],
  numConst := 1014121090109, numCoef := ![(10^11),(2*10^10),(2*10^8),2000000,100000,1000,200,10],
  rows := (sr 13 8 (2^5) 0x14a2ce24a30e32ab8a24aaca34b28a30c30a34932d24924d2002922892491490c8351655251155449451244a20048090a48a29249200), right := (denseAt (2^5) 0x10341407204400040) }
 (.full 360360 (dm 8 8 (2^17) 0x697787f7c16800ff04b3b87f7cc2100ff02db40c2fd6da0186009240c2fd6d9e18609bdc069005be00d1f833f869022dd00d1f003c45d7e3f9e8bb00ac7c5d7dfb2e8bb005bdc4e801a4089cf57c5c4e80f2ce89cf09ebb619c1f3e1e000ccfbf340711f1acf261fbce60d0bfa9a06f7c3867c4ffec7ff18058366077fee3d0315678b40608ee3d0) (sm 8 8 (2^5) 0x1b0d145b0c51450e544b0d31510d3c4850cf14b0cb1488e19e29e18f0a24989220c383468d) (sm 8 13 (2^19) 0x1b683c7dd4b7334a98c2524b242c9351f7542ddaa7bd0e04cfb8c1a0bb6e18594ed790e696414306848dbe2dbb9a3476ba2c0bb541aa2d166127bd595a48b02cfc69a8dc2e16ca8c9e97b8ce692d5bdacdbd4314d27a5c7e206b862257b6bb8cb4b08589f72dd5808d7be35dca6c802ba53dce5104a8e415919d48a2ce613084400243905d07ceecf79613203a6f4ab482e83dc34f171d069e62400d2dd52f4e7a3f655b3959a4b6ea72e252071678ce4ce56cd36aa8220e) ![2,6,(-1),0,2,7,2,2] (dv 8 (2^1) 0x20) ![1,1,0,0,1,0,0,0]
 (.infeasible (dv 8 (2^3) 0x19d)))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b13r9ok : b13r9.Valid t13 9 := by decide +kernel
def cs13 : Fin 5 → LengthCase 13 12 := ![b13r1,b13r3,b13r5,b13r7,b13r9]
theorem classify13 (n : ℕ) (h : RemData n 13) : (n : ℤ) ∈ allowed266181 := by
 apply classify_table t13 t13ok cs13 ?_ n h
 intro i
 fin_cases i
 · exact b13r1ok
 · exact b13r3ok
 · exact b13r5ok
 · exact b13r7ok
 · exact b13r9ok
end D7Digit266181

namespace D7Digit266181
def t14 : GroupTable 14 13 := {
 trees := ![(.atom 2),(.atom 3),(.atom 4),(.atom 5),(.atom 6),(.atom 7),(.atom 8),(.atom 9),(.atom 11),(.atom 12),(.atom 13),(.atom 14),(.last)]
 mapping := ![0,1,2,3,4,5,6,7,12,8,9,10,11,12]
 reps := ![2,3,4,5,6,7,8,9,11,12,13,14,10]
 main := 12
 tens := 0
 coefficients := ![(10^13),(10^12),(10^11),(10^10),(10^9),(10^8),(10^7),(10^6),10000,1000,100,10,100001]
}
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem t14ok : t14.Valid := by decide +kernel
def b14r1 : LengthCase 14 13 := .normal 8
 {base := (dv 13 (2^2) 0x288a2aa), step := ![1,1,2,1,1,1,2,3,1,6,1,2,1], boundG := ![0,0,1,0,0,6,3,2,9,1,9,4,0], var := ![2,5,6,7,8,9,10,11],
  numConst := 11111011101011, numCoef := ![(2*10^11),(10^8),20000000,3000000,10000,6000,100,20],
  rows := (sr 14 8 (2^5) 0x2b4a92b4aa8930a34b24d2ec2e9a6bb2c30a2ca28518651551b28b280122b22891494510c8c922a26b229a4a2444a2480002491428914900), right := (denseAt (2^5) 0x158a10c08310401080) }
 (.full 360360 (dm 8 8 (2^17) 0x3ecfc3440ec40905f1d8792de1c3deb7c012e7a787e372e036f2e67a8d217a1e44bf4ca3bc1dd0dfe1ef021c03f74d463f1507174783ac0ba8e1b7f8ca026a21d19f260f1413a2e216caf053f47b78f193250015b8611bc29a12b0edc009ab01adb044c0b108e7a3a5b1eeb30112f17e83c230d0bed7c7238c7039d79cf657fa48839a2d34c11030) (dm 8 8 (2^4) 0x360713741572583472301b136405841734351063523640245340042003034004) (sm 8 14 (2^19) 0x3820e82843cb360d2652944c050095d9c28d43004d1a6e9010e1b569b556acad42b9233a1926546125a836c269b4ad9f2bcfda2f3e79bb0e9b4f0ae2cc8e27164c66c5f36cb6dbceb52b5a5860741f89b69cda8ea9a51814145b35e50a3fdcaffc95e827df3251762a679aad57ac3822933014ab4cd16064e58fc63506a30f60335b8d517bf6ee9991093a80cba6ad454bdebc44dbb4aa01de17ab5906ebc22c198f968726ad25fada0bd49c8e400df7238b615e3ab89069ad01c6204a7d03ebf58e5534d07e6c37f62988ce) ![1,1,(-1),1,5,1,5,0] (dv 8 (2^1) 0xa7) (dv 8 (2^2) 0xa2)
 (.split 5 (-1) (.infeasible (sv 8 (2^5) 0x3ca9583)) (.split 7 (-1) (.infeasible (dv 8 (2^2) 0x42)) (.infeasible (dv 8 (2^2) 0x20)))))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b14r1ok : b14r1.Valid t14 1 := by decide +kernel
def b14r3 : LengthCase 14 13 := .normal 8
 {base := (dv 13 (2^3) 0x6430086c82), step := ![1,1,2,1,1,1,2,3,1,6,1,2,1], boundG := ![0,0,1,0,0,6,3,2,9,1,9,4,0], var := ![2,5,6,7,8,9,10,11],
  numConst := 10133010303013, numCoef := ![(2*10^11),(10^8),20000000,3000000,10000,6000,100,20],
  rows := (sr 14 8 (2^5) 0x2b4a92b4aa8930a34b24d2ec2e9a6bb2c30a2ca28518651551b28b280122b22891494510c8c922a26b229a4a2444a2480002491428914900), right := (denseAt (2^5) 0x158011c08210400080) }
 (.full 360360 (dm 8 8 (2^17) 0x3ecfc3440ec40905f1d8792de1c3deb7c012e7a787e372e036f2e67a8d217a1e44bf4ca3bc1dd0dfe1ef021c03f74d463f1507174783ac0ba8e1b7f8ca026a21d19f260f1413a2e216caf053f47b78f193250015b8611bc29a12b0edc009ab01adb044c0b108e7a3a5b1eeb30112f17e83c230d0bed7c7238c7039d79cf657fa48839a2d34c11030) (dm 8 8 (2^4) 0x360713741572583472301b136405841734351063523640245340042003034004) (sm 8 14 (2^19) 0x3820e82843cb360d2652944c050095d9c28d43004d1a6e9010e1b569b556acad42b9233a1926546125a836c269b4ad9f2bcfda2f3e79bb0e9b4f0ae2cc8e27164c66c5f36cb6dbceb52b5a5860741f89b69cda8ea9a51814145b35e50a3fdcaffc95e827df3251762a679aad57ac3822933014ab4cd16064e58fc63506a30f60335b8d517bf6ee9991093a80cba6ad454bdebc44dbb4aa01de17ab5906ebc22c198f968726ad25fada0bd49c8e400df7238b615e3ab89069ad01c6204a7d03ebf58e5534d07e6c37f62988ce) ![(-2),1,2,3,3,3,4,0] (dv 8 (2^1) 0xb7) (dv 8 (2^2) 0x1a6)
 (.split 3 0 (.split 0 0 (.infeasible (sv 8 (2^6) 0x3a7b223)) (.infeasible (sv 8 (2^5) 0x5278ca3))) (.split 2 (-1) (.infeasible (sv 8 (2^3) 0x3a45)) (.infeasible (sv 8 (2^5) 0x1d425df)))))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b14r3ok : b14r3.Valid t14 3 := by decide +kernel
def b14r5 : LengthCase 14 13 := .normal 7
 {base := ![1,2,1,0,5,0,1,2,0,5,0,1,5], step := (dv 13 (2^3) 0x2892d12512), boundG := ![0,0,1,0,0,6,3,2,9,0,9,4,0], var := ![2,5,6,7,8,10,11],
  numConst := 12105012505015, numCoef := ![(2*10^11),(10^8),20000000,3000000,10000,100,20],
  rows := (sr 14 7 (2^5) 0x2b4d2569551251a5926976134d765861451428c328a3651650048a289149451191925135914d251444a24800092451448a480), right := (denseAt (2^5) 0x298c52801110801040) }
 (.constant 360360 (sv 14 (2^20) 0x14afea880000da) 180180)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b14r5ok : b14r5.Valid t14 5 := by decide +kernel
def b14r7 : LengthCase 14 13 := .normal 8
 {base := ![1,1,1,2,1,0,1,1,0,1,0,1,7], step := ![1,1,2,1,1,1,2,3,1,6,1,2,1], boundG := ![0,0,1,0,0,6,3,2,9,1,9,4,0], var := ![2,5,6,7,8,9,10,11],
  numConst := 11121011701017, numCoef := ![(2*10^11),(10^8),20000000,3000000,10000,6000,100,20],
  rows := (sr 14 8 (2^5) 0x2b4a92b4aa8930a34b24d2ec2e9a6bb2c30a2ca28518651551b28b280122b22891494510c8c922a26b229a4a2444a2480002491428914900), right := (denseAt (2^5) 0x280320804018800040) }
 (.full 360360 (dm 8 8 (2^17) 0x3ecfc3440ec40905f1d8792de1c3deb7c012e7a787e372e036f2e67a8d217a1e44bf4ca3bc1dd0dfe1ef021c03f74d463f1507174783ac0ba8e1b7f8ca026a21d19f260f1413a2e216caf053f47b78f193250015b8611bc29a12b0edc009ab01adb044c0b108e7a3a5b1eeb30112f17e83c230d0bed7c7238c7039d79cf657fa48839a2d34c11030) (dm 8 8 (2^4) 0x360713741572583472301b136405841734351063523640245340042003034004) (sm 8 14 (2^19) 0x3820e82843cb360d2652944c050095d9c28d43004d1a6e9010e1b569b556acad42b9233a1926546125a836c269b4ad9f2bcfda2f3e79bb0e9b4f0ae2cc8e27164c66c5f36cb6dbceb52b5a5860741f89b69cda8ea9a51814145b35e50a3fdcaffc95e827df3251762a679aad57ac3822933014ab4cd16064e58fc63506a30f60335b8d517bf6ee9991093a80cba6ad454bdebc44dbb4aa01de17ab5906ebc22c198f968726ad25fada0bd49c8e400df7238b615e3ab89069ad01c6204a7d03ebf58e5534d07e6c37f62988ce) ![0,2,0,1,3,2,6,4] (dv 8 (2^1) 0x89) ![1,1,1,1,0,1,0,0]
 (.split 7 (-1) (.infeasible (sv 8 (2^6) 0x9879e49)) (.split 3 (-1) (.infeasible (sv 8 (2^5) 0x3b5ce97)) (.split 2 0 (.split 3 0 (.infeasible (sv 8 (2^3) 0xb14)) (.infeasible ![1,0,0,0,1,0,0,0])) (.split 0 (-1) (.split 1 0 (.split 3 0 (.split 5 0 (.known (dv 8 (2^2) 0x21)) (.infeasible ![0,0,0,0,0,0,0,1])) (.infeasible (dv 8 (2^2) 0x2))) (.infeasible ![0,0,0,0,0,0,0,1])) (.infeasible (sv 8 (2^5) 0x123538)))))))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b14r7ok : b14r7.Valid t14 7 := by decide +kernel
def b14r9 : LengthCase 14 13 := .normal 8
 {base := ![1,0,1,4,3,0,1,0,0,3,0,1,9], step := ![1,1,2,1,1,1,2,3,1,6,1,2,1], boundG := ![0,0,1,0,0,6,3,2,9,1,9,4,0], var := ![2,5,6,7,8,9,10,11],
  numConst := 10143010903019, numCoef := ![(2*10^11),(10^8),20000000,3000000,10000,6000,100,20],
  rows := (sr 14 8 (2^5) 0x2b4a92b4aa8930a34b24d2ec2e9a6bb2c30a2ca28518651551b28b280122b22891494510c8c922a26b229a4a2444a2480002491428914900), right := (denseAt (2^5) 0x280621804318801040) }
 (.full 360360 (dm 8 8 (2^17) 0x3ecfc3440ec40905f1d8792de1c3deb7c012e7a787e372e036f2e67a8d217a1e44bf4ca3bc1dd0dfe1ef021c03f74d463f1507174783ac0ba8e1b7f8ca026a21d19f260f1413a2e216caf053f47b78f193250015b8611bc29a12b0edc009ab01adb044c0b108e7a3a5b1eeb30112f17e83c230d0bed7c7238c7039d79cf657fa48839a2d34c11030) (dm 8 8 (2^4) 0x360713741572583472301b136405841734351063523640245340042003034004) (sm 8 14 (2^19) 0x3820e82843cb360d2652944c050095d9c28d43004d1a6e9010e1b569b556acad42b9233a1926546125a836c269b4ad9f2bcfda2f3e79bb0e9b4f0ae2cc8e27164c66c5f36cb6dbceb52b5a5860741f89b69cda8ea9a51814145b35e50a3fdcaffc95e827df3251762a679aad57ac3822933014ab4cd16064e58fc63506a30f60335b8d517bf6ee9991093a80cba6ad454bdebc44dbb4aa01de17ab5906ebc22c198f968726ad25fada0bd49c8e400df7238b615e3ab89069ad01c6204a7d03ebf58e5534d07e6c37f62988ce) (dv 8 (2^4) 0x8a481142) (dv 8 (2^1) 0x89) (dv 8 (2^2) 0xaa)
 (.split 2 0 (.split 3 0 (.infeasible (sv 8 (2^5) 0x5d1910f)) (.infeasible (dv 8 (2^5) 0xc62a60))) (.split 7 (-1) (.infeasible (sv 8 (2^5) 0x157c9df)) (.infeasible (sv 8 (2^5) 0x246a927)))))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b14r9ok : b14r9.Valid t14 9 := by decide +kernel
def cs14 : Fin 5 → LengthCase 14 13 := ![b14r1,b14r3,b14r5,b14r7,b14r9]
theorem classify14 (n : ℕ) (h : RemData n 14) : (n : ℤ) ∈ allowed266181 := by
 apply classify_table t14 t14ok cs14 ?_ n h
 intro i
 fin_cases i
 · exact b14r1ok
 · exact b14r3ok
 · exact b14r5ok
 · exact b14r7ok
 · exact b14r9ok
end D7Digit266181

namespace D7Digit266181
def t15 : GroupTable 15 14 := {
 trees := ![(.atom 2),(.atom 3),(.atom 4),(.atom 5),(.atom 6),(.atom 7),(.atom 8),(.atom 9),(.atom 11),(.atom 12),(.atom 13),(.atom 14),(.atom 15),(.last)]
 mapping := ![0,1,2,3,4,5,6,7,13,8,9,10,11,12,13]
 reps := ![2,3,4,5,6,7,8,9,11,12,13,14,15,10]
 main := 13
 tens := 0
 coefficients := ![(10^14),(10^13),(10^12),(10^11),(10^10),(10^9),(10^8),(10^7),100000,10000,1000,100,10,1000001]
}
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem t15ok : t15.Valid := by decide +kernel
def b15r1 : LengthCase 15 14 := .normal 9
 {base := (dv 14 (2^2) 0xa8822a2), step := ![1,1,1,1,2,1,1,1,1,4,1,2,5,1], boundG := ![0,2,0,0,2,6,0,8,9,2,9,4,1,0], var := ![1,4,5,7,8,9,10,11,12],
  numConst := 101110101010111, numCoef := ![(10^13),(2*10^10),(10^9),(10^7),100000,40000,1000,200,50],
  rows := (sr 15 9 (2^5) 0x2618402b4d34d34ab4c24b24e34b30d36ab6e28d38b34930a2451461459269465a69269002a48a88a1491490015164954d5453492514514512200240092451451452400), right := (denseAt (2^5) 0x100823140810c001080) }
 (.full 720720 (dm 9 9 (2^18) 0x1b0301e00012bf65400b5df194fccc5f32a00653f18a5c8de0548802e3f478fd446017bfc171f4b4fd4384376413b4f310fc955f5a78062bf1887d07bf325ed0daf03340dfc03688100e02377c6fe05c2fc91770b67d0ae0022fc94c04ec0240400117d369f7c561a7bf68880167f1c98005a07f7fc0b3f01680ff774fb00c89f3318100df688800effd10fda2203eb20c6c02d77cc89f12bfe07602f583462081d81c278f96015ae003c02256000efe831f01e0003bf) (sm 9 9 (2^5) 0x88a84b0c91433c95476c52c91d1267890e79e3968a289e48e88d24d25d1c344f3431490c7241a3459a03469a3451a0c) (sm 9 15 (2^20) 0x4140fc0fd22c97234b5ce9bdd5de41ea10c0ea5825c7a0dec37e901656a791c0d2b54dd9772b7e131597ad585041bde320281d161c62896638548517083810e2991fbdd23be29b3d99cee99c0e64248522a6baa969c52f7881992a981a5ab592b1eb4c28c86123e3528d5dbd412253919a14286e11b1c9ffe701035fb630202cd11c74e66d6a3ef494e20c9c24b1d4190da94a66dcc8d3d0d5d257312fb73f279ba81cbe675a2cd0c8346e2d10e2ac90c9c189927b2a9b56556f074edf3542868ff37a75aa97f53e80f18c1544a905ea3091b7323ea85b9b60126aa40611c3925bc26b51bcb084049103d906909c1caba8b8cd00bbcce98cdd38b6148c2c1985d25aea2efd31f09da) ![3,4,2,3,3,(-1),10,4,1] (dv 9 (2^2) 0x4047) (dv 9 (2^2) 0x2a20)
 (.split 0 (-2) (.split 7 (-1) (.infeasible (sv 9 (2^9) 0x21d2a51732f22c8d)) (.infeasible (sv 9 (2^7) 0x5aa2ff45e8d))) (.split 1 (-1) (.split 3 (-1) (.infeasible (sv 9 (2^4) 0xd0e8b31)) (.split 5 0 (.split 2 0 (.infeasible (sv 9 (2^3) 0x1920)) (.infeasible (dv 9 (2^2) 0x8))) (.infeasible (dv 9 (2^2) 0x402)))) (.split 6 0 (.infeasible (sv 9 (2^8) 0x230bc9e0be3ecf)) (.split 5 0 (.infeasible (sv 9 (2^8) 0xa35f8c6020)) (.infeasible (sv 9 (2^6) 0x8cc4fefe)))))))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b15r1ok : b15r1.Valid t15 1 := by decide +kernel
def b15r3 : LengthCase 15 14 := .normal 9
 {base := (dv 14 (2^3) 0x36430182d82), step := ![1,1,1,1,2,1,1,1,1,4,1,2,5,1], boundG := ![0,2,0,0,2,6,0,8,9,1,9,4,1,0], var := ![1,4,5,7,8,9,10,11,12],
  numConst := 103310303030133, numCoef := ![(10^13),(2*10^10),(10^9),(10^7),100000,40000,1000,200,50],
  rows := (sr 15 9 (2^5) 0x2618402b4d34d34ab4c24b24e34b30d36ab6e28d38b34930a2451461459269465a69269002a48a88a1491490015164954d5453492514514512200240092451451452400), right := (denseAt (2^5) 0x7018932803310801000) }
 (.full 720720 (dm 9 9 (2^18) 0x1b0301e00012bf65400b5df194fccc5f32a00653f18a5c8de0548802e3f478fd446017bfc171f4b4fd4384376413b4f310fc955f5a78062bf1887d07bf325ed0daf03340dfc03688100e02377c6fe05c2fc91770b67d0ae0022fc94c04ec0240400117d369f7c561a7bf68880167f1c98005a07f7fc0b3f01680ff774fb00c89f3318100df688800effd10fda2203eb20c6c02d77cc89f12bfe07602f583462081d81c278f96015ae003c02256000efe831f01e0003bf) (sm 9 9 (2^5) 0x88a84b0c91433c95476c52c91d1267890e79e3968a289e48e88d24d25d1c344f3431490c7241a3459a03469a3451a0c) (sm 9 15 (2^20) 0x4140fc0fd22c97234b5ce9bdd5de41ea10c0ea5825c7a0dec37e901656a791c0d2b54dd9772b7e131597ad585041bde320281d161c62896638548517083810e2991fbdd23be29b3d99cee99c0e64248522a6baa969c52f7881992a981a5ab592b1eb4c28c86123e3528d5dbd412253919a14286e11b1c9ffe701035fb630202cd11c74e66d6a3ef494e20c9c24b1d4190da94a66dcc8d3d0d5d257312fb73f279ba81cbe675a2cd0c8346e2d10e2ac90c9c189927b2a9b56556f074edf3542868ff37a75aa97f53e80f18c1544a905ea3091b7323ea85b9b60126aa40611c3925bc26b51bcb084049103d906909c1caba8b8cd00bbcce98cdd38b6148c2c1985d25aea2efd31f09da) ![0,1,1,6,6,3,3,0,3] (dv 9 (2^1) 0x6b) (dv 9 (2^2) 0x22a)
 (.infeasible (dv 9 (2^1) 0x120)))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b15r3ok : b15r3.Valid t15 3 := by decide +kernel
def b15r5 : LengthCase 15 14 := .normal 9
 {base := (sv 14 (2^4) 0x2a28a545145), step := ![1,1,1,1,2,1,1,1,1,4,1,2,5,1], boundG := ![0,2,0,0,2,6,0,8,9,2,9,4,1,0], var := ![1,4,5,7,8,9,10,11,12],
  numConst := 101010505010105, numCoef := ![(10^13),(2*10^10),(10^9),(10^7),100000,40000,1000,200,50],
  rows := (sr 15 9 (2^5) 0x2618402b4d34d34ab4c24b24e34b30d36ab6e28d38b34930a2451461459269465a69269002a48a88a1491490015164954d5453492514514512200240092451451452400), right := (denseAt (2^5) 0x6294b40807208400040) }
 (.full 720720 (dm 9 9 (2^18) 0x1b0301e00012bf65400b5df194fccc5f32a00653f18a5c8de0548802e3f478fd446017bfc171f4b4fd4384376413b4f310fc955f5a78062bf1887d07bf325ed0daf03340dfc03688100e02377c6fe05c2fc91770b67d0ae0022fc94c04ec0240400117d369f7c561a7bf68880167f1c98005a07f7fc0b3f01680ff774fb00c89f3318100df688800effd10fda2203eb20c6c02d77cc89f12bfe07602f583462081d81c278f96015ae003c02256000efe831f01e0003bf) (sm 9 9 (2^5) 0x88a84b0c91433c95476c52c91d1267890e79e3968a289e48e88d24d25d1c344f3431490c7241a3459a03469a3451a0c) (sm 9 15 (2^20) 0x4140fc0fd22c97234b5ce9bdd5de41ea10c0ea5825c7a0dec37e901656a791c0d2b54dd9772b7e131597ad585041bde320281d161c62896638548517083810e2991fbdd23be29b3d99cee99c0e64248522a6baa969c52f7881992a981a5ab592b1eb4c28c86123e3528d5dbd412253919a14286e11b1c9ffe701035fb630202cd11c74e66d6a3ef494e20c9c24b1d4190da94a66dcc8d3d0d5d257312fb73f279ba81cbe675a2cd0c8346e2d10e2ac90c9c189927b2a9b56556f074edf3542868ff37a75aa97f53e80f18c1544a905ea3091b7323ea85b9b60126aa40611c3925bc26b51bcb084049103d906909c1caba8b8cd00bbcce98cdd38b6148c2c1985d25aea2efd31f09da) ![4,0,3,1,5,(-3),4,1,2] (dv 9 (2^1) 0xb) (dv 9 (2^2) 0xaa2a)
 (.split 3 (-1) (.split 1 0 (.infeasible (sv 9 (2^6) 0x1c57b93a573a)) (.infeasible (sv 9 (2^9) 0x9351f544e10df0786f))) (.split 5 0 (.infeasible (sv 9 (2^8) 0x8311f82191c2df)) (.split 6 0 (.split 7 0 (.infeasible (sv 9 (2^4) 0xd88f0)) (.infeasible (sv 9 (2^4) 0xd0791))) (.infeasible (sv 9 (2^5) 0xb96166465))))))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b15r5ok : b15r5.Valid t15 5 := by decide +kernel
def b15r7 : LengthCase 15 14 := .normal 9
 {base := (sv 14 (2^4) 0x3a929a7454b45), step := ![1,1,1,1,2,1,1,1,1,4,1,2,5,1], boundG := ![0,2,0,0,2,6,0,8,9,1,9,4,1,0], var := ![1,4,5,7,8,9,10,11,12],
  numConst := 103210707030127, numCoef := ![(10^13),(2*10^10),(10^9),(10^7),100000,40000,1000,200,50],
  rows := (sr 15 9 (2^5) 0x2618402b4d34d34ab4c24b24e34b30d36ab6e28d38b34930a2451461459269465a69269002a48a88a1491490015164954d5453492514514512200240092451451452400), right := (denseAt (2^5) 0x4288541c0200c000080) }
 (.full 720720 (dm 9 9 (2^18) 0x1b0301e00012bf65400b5df194fccc5f32a00653f18a5c8de0548802e3f478fd446017bfc171f4b4fd4384376413b4f310fc955f5a78062bf1887d07bf325ed0daf03340dfc03688100e02377c6fe05c2fc91770b67d0ae0022fc94c04ec0240400117d369f7c561a7bf68880167f1c98005a07f7fc0b3f01680ff774fb00c89f3318100df688800effd10fda2203eb20c6c02d77cc89f12bfe07602f583462081d81c278f96015ae003c02256000efe831f01e0003bf) (sm 9 9 (2^5) 0x88a84b0c91433c95476c52c91d1267890e79e3968a289e48e88d24d25d1c344f3431490c7241a3459a03469a3451a0c) (sm 9 15 (2^20) 0x4140fc0fd22c97234b5ce9bdd5de41ea10c0ea5825c7a0dec37e901656a791c0d2b54dd9772b7e131597ad585041bde320281d161c62896638548517083810e2991fbdd23be29b3d99cee99c0e64248522a6baa969c52f7881992a981a5ab592b1eb4c28c86123e3528d5dbd412253919a14286e11b1c9ffe701035fb630202cd11c74e66d6a3ef494e20c9c24b1d4190da94a66dcc8d3d0d5d257312fb73f279ba81cbe675a2cd0c8346e2d10e2ac90c9c189927b2a9b56556f074edf3542868ff37a75aa97f53e80f18c1544a905ea3091b7323ea85b9b60126aa40611c3925bc26b51bcb084049103d906909c1caba8b8cd00bbcce98cdd38b6148c2c1985d25aea2efd31f09da) (dv 9 (2^4) 0x84c3eea63) (dv 9 (2^1) 0xdb) (dv 9 (2^2) 0x22)
 (.split 0 (-1) (.split 2 0 (.infeasible (sv 9 (2^9) 0x780862bf89fe81)) (.split 3 (-1) (.infeasible (sv 9 (2^7) 0x7a317f081)) (.infeasible (sv 9 (2^2) 0x280)))) (.split 6 (-1) (.infeasible (sv 9 (2^2) 0x14e0)) (.split 0 0 (.split 7 (-1) (.infeasible (sv 9 (2^4) 0xb440)) (.split 1 (-1) (.infeasible (sv 9 (2^3) 0x4859)) (.split 3 (-1) (.infeasible (dv 9 (2^1) 0x80)) (.infeasible (dv 9 (2^2) 0x840))))) (.infeasible (sv 9 (2^4) 0x1bf844))))))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b15r7ok : b15r7.Valid t15 7 := by decide +kernel
def b15r9 : LengthCase 15 14 := .normal 9
 {base := ![1,0,1,4,1,0,1,0,0,1,0,1,4,9], step := ![1,1,1,1,2,1,1,1,1,4,1,2,5,1], boundG := ![0,2,0,0,2,6,0,8,9,2,9,4,1,0], var := ![1,4,5,7,8,9,10,11,12],
  numConst := 101410109010149, numCoef := ![(10^13),(2*10^10),(10^9),(10^7),100000,40000,1000,200,50],
  rows := (sr 15 9 (2^5) 0x2618402b4d34d34ab4c24b24e34b30d36ab6e28d38b34930a2451461459269465a69269002a48a88a1491490015164954d5453492514514512200240092451451452400), right := (denseAt (2^5) 0x214c941804214400040) }
 (.full 720720 (dm 9 9 (2^18) 0x1b0301e00012bf65400b5df194fccc5f32a00653f18a5c8de0548802e3f478fd446017bfc171f4b4fd4384376413b4f310fc955f5a78062bf1887d07bf325ed0daf03340dfc03688100e02377c6fe05c2fc91770b67d0ae0022fc94c04ec0240400117d369f7c561a7bf68880167f1c98005a07f7fc0b3f01680ff774fb00c89f3318100df688800effd10fda2203eb20c6c02d77cc89f12bfe07602f583462081d81c278f96015ae003c02256000efe831f01e0003bf) (sm 9 9 (2^5) 0x88a84b0c91433c95476c52c91d1267890e79e3968a289e48e88d24d25d1c344f3431490c7241a3459a03469a3451a0c) (sm 9 15 (2^20) 0x4140fc0fd22c97234b5ce9bdd5de41ea10c0ea5825c7a0dec37e901656a791c0d2b54dd9772b7e131597ad585041bde320281d161c62896638548517083810e2991fbdd23be29b3d99cee99c0e64248522a6baa969c52f7881992a981a5ab592b1eb4c28c86123e3528d5dbd412253919a14286e11b1c9ffe701035fb630202cd11c74e66d6a3ef494e20c9c24b1d4190da94a66dcc8d3d0d5d257312fb73f279ba81cbe675a2cd0c8346e2d10e2ac90c9c189927b2a9b56556f074edf3542868ff37a75aa97f53e80f18c1544a905ea3091b7323ea85b9b60126aa40611c3925bc26b51bcb084049103d906909c1caba8b8cd00bbcce98cdd38b6148c2c1985d25aea2efd31f09da) (dv 9 (2^4) 0x462384014) (dv 9 (2^1) 0x45) (dv 9 (2^2) 0x8a0a)
 (.split 2 (-1) (.infeasible (sv 9 (2^2) 0xc0e)) (.split 5 0 (.split 6 (-1) (.infeasible (sv 9 (2^6) 0x2326346f)) (.infeasible (sv 9 (2^3) 0x1920))) (.infeasible (sv 9 (2^2) 0x14e0)))))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b15r9ok : b15r9.Valid t15 9 := by decide +kernel
def cs15 : Fin 5 → LengthCase 15 14 := ![b15r1,b15r3,b15r5,b15r7,b15r9]
theorem classify15 (n : ℕ) (h : RemData n 15) : (n : ℤ) ∈ allowed266181 := by
 apply classify_table t15 t15ok cs15 ?_ n h
 intro i
 fin_cases i
 · exact b15r1ok
 · exact b15r3ok
 · exact b15r5ok
 · exact b15r7ok
 · exact b15r9ok
end D7Digit266181

namespace D7Digit266181
def t16 : GroupTable 16 15 := {
 trees := ![(.atom 2),(.atom 3),(.atom 4),(.atom 5),(.atom 6),(.atom 7),(.atom 8),(.atom 9),(.atom 11),(.atom 12),(.atom 13),(.atom 14),(.atom 15),(.atom 16),(.last)]
 mapping := ![0,1,2,3,4,5,6,7,14,8,9,10,11,12,13,14]
 reps := ![2,3,4,5,6,7,8,9,11,12,13,14,15,16,10]
 main := 14
 tens := 0
 coefficients := ![(10^15),(10^14),(10^13),(10^12),(10^11),(10^10),(10^9),(10^8),(10^6),100000,10000,1000,100,10,10000001]
}
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem t16ok : t16.Valid := by decide +kernel
def b16r1 : LengthCase 16 15 := .normal 12
 {base := (dv 15 (2^2) 0x2a8822a2), step := (dv 15 (2^4) 0x24a424224242422), boundG := ![0,2,1,0,2,6,3,8,9,4,9,4,1,4,0], var := ![1,2,4,5,6,7,8,9,10,11,12,13],
  numConst := 1011101010101111, numCoef := ![(10^14),(2*10^13),(2*10^11),(10^10),(2*10^9),(10^8),(10^6),200000,10000,2000,500,20],
  rows := (sr 16 12 (2^6) 0x69d5a458a582e44992a84491000a8aa92aa54955254aa932a549152844b122a4c893a6568942152ad1a84ea5428509132448a122850914a552854a0a942a54a140004951214485090a2448522440640c8d2a44685125468d322448912444912224884910000004848912144850a2428912000), right := (denseAt (2^5) 0x65144611407104401040) }
 (.full 12252240 (dm 12 12 (2^22) 0x46a9ad4fed77a43fcb86003b02416c6004beffcefe70149d7c3c1400651807e5e006bb704a9978b10006f67f123680b39bf218b7c8d7e8109f00be28011bac2827ff0e1c82470bf8129013573f1911808aca05f9ffd5201f04d080644600e1c811a3a02f97c0e22bf3ab6004ae1f429b40d0d3f63497c21c002a3002655bf805d3da7fc0556bd13c1f86676024477f2d4c3d106c03038fd28ba802ff7cefd7f0d8dfd0f17f9eab0d4fe38330181ebf3f3eea3c4febf31307c353404281029639f67ae7c4f73fa23a02d7def0fa9fc0f6e0007300ac4df6bc0fddd69761a300771a00dbafd129bf7de73d73d600fbb817c64029ff4182b803ba600d592f358682428e0061080794a01ca4cd78298140f01c579f17ee3cceadfa66f7c144ff1963fc2511f4655024b89f57f2ac46437482d8080b602ebcfc98f8067b5fc0c3505b927f0579f8eef3c84940523a02ef26f6e2a7ca3660a50c808f83f625201154671b5080befa0263cc0e857faf09b0c28f75a52822d5800ccd7c4ac3f4fb78067bd7896701931ff8e0bc09659f) (dm 12 12 (2^4) 0x3532065c60403584050c26353565020310864622c554403684054e20013373153040a3014132723364730824881742310810817733810026060795350013c4673505002402004580) (sm 12 16 (2^24) 0x3933daa3992edbb6f725217bd9f4b5c9df07f537b4de5fe41ed425c25898296ab3aa3297477de86edeabad85c15c17693cb9a435e05b50b6ac55cfa618b01a2a482dacbe9b4d9cd9b4d8437356f6aea67d5283441682f057df9f02e2ee1d791d932c11f7a61b1a3627adc1a09637d4ed53f6625bd390335dba41ee693bf5b0f4c3c6865729796b58de36dd75416e467b4646a64bb927f7d8231d345b77753337b40184fa0dda908282955a8ae831bf561af1be0a30434d5c131a76f1b0b0aad4c79ba0a6294d926ac1de603af2b5ed30ad6a635a24d12f916671ea282d491f347accbe57bf64c96e53d94b8865425eb01bfbe5b6a6aa54c34c9dc6d3dd79d5b74d6df248277c37fcbe9ea0a61804ded2d094dcb5e66b6874b1fbc9a65144364ffcfdafd65459e7b3a6731bd2817eb9d6452d3b0782904eea8a2aadd7c29ba99551b4a70025b6d38203d2a1c6d8cf44808c23e90f195c9549ad2e56058b0e5aecbbb01703d33b5d695b8b1522a69e7982422bdb9c8d62915160e3e3215bf29bdb4d82341d8bccbaac8f4593384a46515d2f727ff07566ae41feaa54df18ac25ec632006681fb0197ec65b28a0e48b138a5642a8d0b4e94633a5609544d4c429b674321e4d00abadb51cca5e4fa0e51813ed9bd815861d6cdb2e0787ec8c0b07563268ae25b994ba8c347a4ab2) ![2,1,2,5,5,5,8,5,4,2,2,1] (dv 12 (2^1) 0x8d3) (dv 12 (2^2) 0xaa8aa)
 (.split 7 (-1) (.split 6 (-1) (.infeasible (sv 12 (2^12) 0x424adf519872484cdc1e926)) (.split 0 0 (.split 3 0 (.infeasible (sv 12 (2^12) 0xc1e8d442a213b9f842050b3d952)) (.infeasible (sv 12 (2^16) 0xad229f4a2833f10dbbbe852182c5f505b3c93ee))) (.infeasible (sv 12 (2^11) 0x4299354a3a9aea63646)))) (.split 0 0 (.split 5 0 (.split 2 0 (.split 0 (-1) (.infeasible (sv 12 (2^9) 0x1574b24f895832a7862)) (.split 11 (-1) (.infeasible (sv 12 (2^8) 0x65c20b3e530857ecf)) (.infeasible (sv 12 (2^9) 0xf24385bb5e98c59ca1)))) (.split 1 (-1) (.infeasible (sv 12 (2^17) 0x84d2d9f8e1b305aba1287fc720b891820c8fdb8bf)) (.infeasible (sv 12 (2^10) 0x36af112d9df18ce51752)))) (.split 3 0 (.infeasible (sv 12 (2^11) 0xcb9b907dc17c3c259f8b910f)) (.split 0 (-1) (.infeasible (sv 12 (2^8) 0x346e2f13d36141dda)) (.infeasible (sv 12 (2^10) 0x141c848b688c817bb992e))))) (.split 11 (-1) (.infeasible (sv 12 (2^10) 0xe5715c7222716bfd06cf91f)) (.infeasible (sv 12 (2^14) 0x9e56272f6ecf51e35dbfacc69878e7f))))))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b16r1ok : b16r1.Valid t16 1 := by decide +kernel
def b16r3 : LengthCase 16 15 := .normal 12
 {base := (dv 15 (2^3) 0x196410082c82), step := (dv 15 (2^4) 0x24a424224242422), boundG := ![0,2,1,0,2,6,3,8,9,4,9,4,1,4,0], var := ![1,2,4,5,6,7,8,9,10,11,12,13],
  numConst := 1013101030101313, numCoef := ![(10^14),(2*10^13),(2*10^11),(10^10),(2*10^9),(10^8),(10^6),200000,10000,2000,500,20],
  rows := (sr 16 12 (2^6) 0x69d5a458a582e44992a84491000a8aa92aa54955254aa932a549152844b122a4c893a6568942152ad1a84ea5428509132448a122850914a552854a0a942a54a140004951214485090a2448522440640c8d2a44685125468d322448912444912224884910000004848912144850a2428912000), right := (denseAt (2^5) 0x80144300408004000080) }
 (.full 12252240 (dm 12 12 (2^22) 0x46a9ad4fed77a43fcb86003b02416c6004beffcefe70149d7c3c1400651807e5e006bb704a9978b10006f67f123680b39bf218b7c8d7e8109f00be28011bac2827ff0e1c82470bf8129013573f1911808aca05f9ffd5201f04d080644600e1c811a3a02f97c0e22bf3ab6004ae1f429b40d0d3f63497c21c002a3002655bf805d3da7fc0556bd13c1f86676024477f2d4c3d106c03038fd28ba802ff7cefd7f0d8dfd0f17f9eab0d4fe38330181ebf3f3eea3c4febf31307c353404281029639f67ae7c4f73fa23a02d7def0fa9fc0f6e0007300ac4df6bc0fddd69761a300771a00dbafd129bf7de73d73d600fbb817c64029ff4182b803ba600d592f358682428e0061080794a01ca4cd78298140f01c579f17ee3cceadfa66f7c144ff1963fc2511f4655024b89f57f2ac46437482d8080b602ebcfc98f8067b5fc0c3505b927f0579f8eef3c84940523a02ef26f6e2a7ca3660a50c808f83f625201154671b5080befa0263cc0e857faf09b0c28f75a52822d5800ccd7c4ac3f4fb78067bd7896701931ff8e0bc09659f) (dm 12 12 (2^4) 0x3532065c60403584050c26353565020310864622c554403684054e20013373153040a3014132723364730824881742310810817733810026060795350013c4673505002402004580) (sm 12 16 (2^24) 0x3933daa3992edbb6f725217bd9f4b5c9df07f537b4de5fe41ed425c25898296ab3aa3297477de86edeabad85c15c17693cb9a435e05b50b6ac55cfa618b01a2a482dacbe9b4d9cd9b4d8437356f6aea67d5283441682f057df9f02e2ee1d791d932c11f7a61b1a3627adc1a09637d4ed53f6625bd390335dba41ee693bf5b0f4c3c6865729796b58de36dd75416e467b4646a64bb927f7d8231d345b77753337b40184fa0dda908282955a8ae831bf561af1be0a30434d5c131a76f1b0b0aad4c79ba0a6294d926ac1de603af2b5ed30ad6a635a24d12f916671ea282d491f347accbe57bf64c96e53d94b8865425eb01bfbe5b6a6aa54c34c9dc6d3dd79d5b74d6df248277c37fcbe9ea0a61804ded2d094dcb5e66b6874b1fbc9a65144364ffcfdafd65459e7b3a6731bd2817eb9d6452d3b0782904eea8a2aadd7c29ba99551b4a70025b6d38203d2a1c6d8cf44808c23e90f195c9549ad2e56058b0e5aecbbb01703d33b5d695b8b1522a69e7982422bdb9c8d62915160e3e3215bf29bdb4d82341d8bccbaac8f4593384a46515d2f727ff07566ae41feaa54df18ac25ec632006681fb0197ec65b28a0e48b138a5642a8d0b4e94633a5609544d4c429b674321e4d00abadb51cca5e4fa0e51813ed9bd815861d6cdb2e0787ec8c0b07563268ae25b994ba8c347a4ab2) ![4,0,0,4,4,4,4,0,5,5,2,4] (dv 12 (2^1) 0x3dd) (dv 12 (2^2) 0x802a8a)
 (.split 2 (-1) (.split 9 (-1) (.infeasible (sv 12 (2^15) 0x3057d0f849f421ce27bce959e491e92fe72d6)) (.split 8 (-1) (.infeasible (sv 12 (2^13) 0xd8829a36dc2f50b9e35f67ad521)) (.infeasible (sv 12 (2^9) 0x256238c100cafe3fb7f)))) (.split 9 (-1) (.infeasible (sv 12 (2^16) 0x1eadc722f18389a704822b01c897904c7234071)) (.split 4 0 (.split 8 (-1) (.infeasible (sv 12 (2^6) 0x64721891d1)) (.split 6 (-1) (.infeasible (sv 12 (2^6) 0x29911726420f6f)) (.split 3 0 (.infeasible (sv 12 (2^7) 0xb208816e1a9af)) (.split 5 0 (.infeasible (sv 12 (2^6) 0x1b5c05d857bf)) (.infeasible (sv 12 (2^9) 0x781a95308974c0a)))))) (.split 11 0 (.infeasible (sv 12 (2^9) 0x19a73ebe28460430a42)) (.split 0 (-1) (.infeasible (sv 12 (2^9) 0x3da5394237cff14f842)) (.infeasible (sv 12 (2^14) 0x1c4a8b7759ff283ef77c15bcaaf8))))))))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b16r3ok : b16r3.Valid t16 3 := by decide +kernel
def b16r5 : LengthCase 16 15 := .normal 12
 {base := (sv 15 (2^4) 0x54a28a145145), step := (dv 15 (2^4) 0x24a424224242422), boundG := ![0,2,1,0,2,6,3,8,9,4,9,4,1,4,0], var := ![1,2,4,5,6,7,8,9,10,11,12,13],
  numConst := 1010101050101015, numCoef := ![(10^14),(2*10^13),(2*10^11),(10^10),(2*10^9),(10^8),(10^6),200000,10000,2000,500,20],
  rows := (sr 16 12 (2^6) 0x69d5a458a582e44992a84491000a8aa92aa54955254aa932a549152844b122a4c893a6568942152ad1a84ea5428509132448a122850914a552854a0a942a54a140004951214485090a2448522440640c8d2a44685125468d322448912444912224884910000004848912144850a2428912000), right := (denseAt (2^5) 0xe5294b11c01108401040) }
 (.full 12252240 (dm 12 12 (2^22) 0x46a9ad4fed77a43fcb86003b02416c6004beffcefe70149d7c3c1400651807e5e006bb704a9978b10006f67f123680b39bf218b7c8d7e8109f00be28011bac2827ff0e1c82470bf8129013573f1911808aca05f9ffd5201f04d080644600e1c811a3a02f97c0e22bf3ab6004ae1f429b40d0d3f63497c21c002a3002655bf805d3da7fc0556bd13c1f86676024477f2d4c3d106c03038fd28ba802ff7cefd7f0d8dfd0f17f9eab0d4fe38330181ebf3f3eea3c4febf31307c353404281029639f67ae7c4f73fa23a02d7def0fa9fc0f6e0007300ac4df6bc0fddd69761a300771a00dbafd129bf7de73d73d600fbb817c64029ff4182b803ba600d592f358682428e0061080794a01ca4cd78298140f01c579f17ee3cceadfa66f7c144ff1963fc2511f4655024b89f57f2ac46437482d8080b602ebcfc98f8067b5fc0c3505b927f0579f8eef3c84940523a02ef26f6e2a7ca3660a50c808f83f625201154671b5080befa0263cc0e857faf09b0c28f75a52822d5800ccd7c4ac3f4fb78067bd7896701931ff8e0bc09659f) (dm 12 12 (2^4) 0x3532065c60403584050c26353565020310864622c554403684054e20013373153040a3014132723364730824881742310810817733810026060795350013c4673505002402004580) (sm 12 16 (2^24) 0x3933daa3992edbb6f725217bd9f4b5c9df07f537b4de5fe41ed425c25898296ab3aa3297477de86edeabad85c15c17693cb9a435e05b50b6ac55cfa618b01a2a482dacbe9b4d9cd9b4d8437356f6aea67d5283441682f057df9f02e2ee1d791d932c11f7a61b1a3627adc1a09637d4ed53f6625bd390335dba41ee693bf5b0f4c3c6865729796b58de36dd75416e467b4646a64bb927f7d8231d345b77753337b40184fa0dda908282955a8ae831bf561af1be0a30434d5c131a76f1b0b0aad4c79ba0a6294d926ac1de603af2b5ed30ad6a635a24d12f916671ea282d491f347accbe57bf64c96e53d94b8865425eb01bfbe5b6a6aa54c34c9dc6d3dd79d5b74d6df248277c37fcbe9ea0a61804ded2d094dcb5e66b6874b1fbc9a65144364ffcfdafd65459e7b3a6731bd2817eb9d6452d3b0782904eea8a2aadd7c29ba99551b4a70025b6d38203d2a1c6d8cf44808c23e90f195c9549ad2e56058b0e5aecbbb01703d33b5d695b8b1522a69e7982422bdb9c8d62915160e3e3215bf29bdb4d82341d8bccbaac8f4593384a46515d2f727ff07566ae41feaa54df18ac25ec632006681fb0197ec65b28a0e48b138a5642a8d0b4e94633a5609544d4c429b674321e4d00abadb51cca5e4fa0e51813ed9bd815861d6cdb2e0787ec8c0b07563268ae25b994ba8c347a4ab2) (dv 12 (2^4) 0x620aa4412411) (dv 12 (2^1) 0x93f) (dv 12 (2^2) 0x88a222)
 (.split 1 (-1) (.split 11 (-1) (.infeasible (sv 12 (2^18) 0x1b111f08b7a3d91b20226c48402b540df89267119052)) (.split 3 (-1) (.infeasible (sv 12 (2^17) 0x215caa30706abcc25d11d3c5e9b86d9e2ba3943c2)) (.split 2 0 (.split 8 (-1) (.infeasible (sv 12 (2^11) 0x16492017c0c26df50f961)) (.split 6 0 (.infeasible (sv 12 (2^6) 0x771c42177fbe)) (.split 5 (-1) (.infeasible (sv 12 (2^6) 0x2ef74111c3e)) (.infeasible (sv 12 (2^8) 0x494610f589d52))))) (.infeasible (sv 12 (2^12) 0x5ca98a4077d7425d17e0a7857a1))))) (.split 3 (-1) (.split 11 (-1) (.infeasible (sv 12 (2^5) 0x243f34b9a)) (.infeasible (sv 12 (2^7) 0x1e25782f2f0b89))) (.split 4 (-1) (.infeasible (sv 12 (2^14) 0xe177dfe4c60535c49cbcea0ce513421)) (.infeasible (sv 12 (2^9) 0x153bca131f905ca753c39))))))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b16r5ok : b16r5.Valid t16 5 := by decide +kernel
def b16r7 : LengthCase 16 15 := .normal 12
 {base := (sv 15 (2^4) 0x74a928a1454945), step := (dv 15 (2^4) 0x24a424224242422), boundG := ![0,2,1,0,2,6,3,8,9,4,9,4,1,4,0], var := ![1,2,4,5,6,7,8,9,10,11,12,13],
  numConst := 1012101070101217, numCoef := ![(10^14),(2*10^13),(2*10^11),(10^10),(2*10^9),(10^8),(10^6),200000,10000,2000,500,20],
  rows := (sr 16 12 (2^6) 0x69d5a458a582e44992a84491000a8aa92aa54955254aa932a549152844b122a4c893a6568942152ad1a84ea5428509132448a122850914a552854a0a942a54a140004951214485090a2448522440640c8d2a44685125468d322448912444912224884910000004848912144850a2428912000), right := (denseAt (2^6) 0x800514400180100100000100) }
 (.full 12252240 (dm 12 12 (2^22) 0x46a9ad4fed77a43fcb86003b02416c6004beffcefe70149d7c3c1400651807e5e006bb704a9978b10006f67f123680b39bf218b7c8d7e8109f00be28011bac2827ff0e1c82470bf8129013573f1911808aca05f9ffd5201f04d080644600e1c811a3a02f97c0e22bf3ab6004ae1f429b40d0d3f63497c21c002a3002655bf805d3da7fc0556bd13c1f86676024477f2d4c3d106c03038fd28ba802ff7cefd7f0d8dfd0f17f9eab0d4fe38330181ebf3f3eea3c4febf31307c353404281029639f67ae7c4f73fa23a02d7def0fa9fc0f6e0007300ac4df6bc0fddd69761a300771a00dbafd129bf7de73d73d600fbb817c64029ff4182b803ba600d592f358682428e0061080794a01ca4cd78298140f01c579f17ee3cceadfa66f7c144ff1963fc2511f4655024b89f57f2ac46437482d8080b602ebcfc98f8067b5fc0c3505b927f0579f8eef3c84940523a02ef26f6e2a7ca3660a50c808f83f625201154671b5080befa0263cc0e857faf09b0c28f75a52822d5800ccd7c4ac3f4fb78067bd7896701931ff8e0bc09659f) (dm 12 12 (2^4) 0x3532065c60403584050c26353565020310864622c554403684054e20013373153040a3014132723364730824881742310810817733810026060795350013c4673505002402004580) (sm 12 16 (2^24) 0x3933daa3992edbb6f725217bd9f4b5c9df07f537b4de5fe41ed425c25898296ab3aa3297477de86edeabad85c15c17693cb9a435e05b50b6ac55cfa618b01a2a482dacbe9b4d9cd9b4d8437356f6aea67d5283441682f057df9f02e2ee1d791d932c11f7a61b1a3627adc1a09637d4ed53f6625bd390335dba41ee693bf5b0f4c3c6865729796b58de36dd75416e467b4646a64bb927f7d8231d345b77753337b40184fa0dda908282955a8ae831bf561af1be0a30434d5c131a76f1b0b0aad4c79ba0a6294d926ac1de603af2b5ed30ad6a635a24d12f916671ea282d491f347accbe57bf64c96e53d94b8865425eb01bfbe5b6a6aa54c34c9dc6d3dd79d5b74d6df248277c37fcbe9ea0a61804ded2d094dcb5e66b6874b1fbc9a65144364ffcfdafd65459e7b3a6731bd2817eb9d6452d3b0782904eea8a2aadd7c29ba99551b4a70025b6d38203d2a1c6d8cf44808c23e90f195c9549ad2e56058b0e5aecbbb01703d33b5d695b8b1522a69e7982422bdb9c8d62915160e3e3215bf29bdb4d82341d8bccbaac8f4593384a46515d2f727ff07566ae41feaa54df18ac25ec632006681fb0197ec65b28a0e48b138a5642a8d0b4e94633a5609544d4c429b674321e4d00abadb51cca5e4fa0e51813ed9bd815861d6cdb2e0787ec8c0b07563268ae25b994ba8c347a4ab2) ![2,2,5,3,4,2,3,2,2,1,0,0] (dv 12 (2^1) 0xada) (dv 12 (2^3) 0x2492094)
 (.split 7 (-1) (.infeasible (sv 12 (2^15) 0x278167565b8fea7ff338222bea8f2677f05cf3701)) (.split 4 (-1) (.split 9 (-1) (.infeasible (sv 12 (2^12) 0x1fd9e9cd7e0a0b30443ee8703041dfdc1)) (.split 7 0 (.infeasible (sv 12 (2^11) 0x677092017aa08508604b04)) (.infeasible (sv 12 (2^11) 0xd5b0b14f8abc9126663b42752)))) (.split 9 (-1) (.infeasible (sv 12 (2^8) 0x1dc9c1c89ebf1783341)) (.split 6 (-1) (.infeasible (sv 12 (2^14) 0x6d96b444cb79b1f35ce047d23830bbd39395e1)) (.split 1 0 (.split 2 0 (.split 3 (-1) (.infeasible (sv 12 (2^8) 0x1dafe208de8347b7c)) (.infeasible (sv 12 (2^11) 0x148e48101fae9fd7f34e))) (.split 11 (-1) (.infeasible (sv 12 (2^9) 0x19a73ebe28460430a42)) (.split 0 0 (.infeasible (sv 12 (2^9) 0x90802a4c793459)) (.split 3 (-1) (.infeasible (sv 12 (2^9) 0xf8f4e23847028aba)) (.infeasible (sv 12 (2^6) 0xf06a48e51a9)))))) (.infeasible (sv 12 (2^8) 0x1a49596e3b87bb1))))))))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b16r7ok : b16r7.Valid t16 7 := by decide +kernel
def b16r9 : LengthCase 16 15 := .normal 12
 {base := ![1,0,1,4,1,0,1,0,0,1,0,1,4,1,9], step := (dv 15 (2^4) 0x24a424224242422), boundG := ![0,2,1,0,2,6,3,8,9,4,9,4,1,4,0], var := ![1,2,4,5,6,7,8,9,10,11,12,13],
  numConst := 1014101090101419, numCoef := ![(10^14),(2*10^13),(2*10^11),(10^10),(2*10^9),(10^8),(10^6),200000,10000,2000,500,20],
  rows := (sr 16 12 (2^6) 0x69d5a458a582e44992a84491000a8aa92aa54955254aa932a549152844b122a4c893a6568942152ad1a84ea5428509132448a122850914a552854a0a942a54a140004951214485090a2448522440640c8d2a44685125468d322448912444912224884910000004848912144850a2428912000), right := (denseAt (2^5) 0x13294552803308801000) }
 (.full 12252240 (dm 12 12 (2^22) 0x46a9ad4fed77a43fcb86003b02416c6004beffcefe70149d7c3c1400651807e5e006bb704a9978b10006f67f123680b39bf218b7c8d7e8109f00be28011bac2827ff0e1c82470bf8129013573f1911808aca05f9ffd5201f04d080644600e1c811a3a02f97c0e22bf3ab6004ae1f429b40d0d3f63497c21c002a3002655bf805d3da7fc0556bd13c1f86676024477f2d4c3d106c03038fd28ba802ff7cefd7f0d8dfd0f17f9eab0d4fe38330181ebf3f3eea3c4febf31307c353404281029639f67ae7c4f73fa23a02d7def0fa9fc0f6e0007300ac4df6bc0fddd69761a300771a00dbafd129bf7de73d73d600fbb817c64029ff4182b803ba600d592f358682428e0061080794a01ca4cd78298140f01c579f17ee3cceadfa66f7c144ff1963fc2511f4655024b89f57f2ac46437482d8080b602ebcfc98f8067b5fc0c3505b927f0579f8eef3c84940523a02ef26f6e2a7ca3660a50c808f83f625201154671b5080befa0263cc0e857faf09b0c28f75a52822d5800ccd7c4ac3f4fb78067bd7896701931ff8e0bc09659f) (dm 12 12 (2^4) 0x3532065c60403584050c26353565020310864622c554403684054e20013373153040a3014132723364730824881742310810817733810026060795350013c4673505002402004580) (sm 12 16 (2^24) 0x3933daa3992edbb6f725217bd9f4b5c9df07f537b4de5fe41ed425c25898296ab3aa3297477de86edeabad85c15c17693cb9a435e05b50b6ac55cfa618b01a2a482dacbe9b4d9cd9b4d8437356f6aea67d5283441682f057df9f02e2ee1d791d932c11f7a61b1a3627adc1a09637d4ed53f6625bd390335dba41ee693bf5b0f4c3c6865729796b58de36dd75416e467b4646a64bb927f7d8231d345b77753337b40184fa0dda908282955a8ae831bf561af1be0a30434d5c131a76f1b0b0aad4c79ba0a6294d926ac1de603af2b5ed30ad6a635a24d12f916671ea282d491f347accbe57bf64c96e53d94b8865425eb01bfbe5b6a6aa54c34c9dc6d3dd79d5b74d6df248277c37fcbe9ea0a61804ded2d094dcb5e66b6874b1fbc9a65144364ffcfdafd65459e7b3a6731bd2817eb9d6452d3b0782904eea8a2aadd7c29ba99551b4a70025b6d38203d2a1c6d8cf44808c23e90f195c9549ad2e56058b0e5aecbbb01703d33b5d695b8b1522a69e7982422bdb9c8d62915160e3e3215bf29bdb4d82341d8bccbaac8f4593384a46515d2f727ff07566ae41feaa54df18ac25ec632006681fb0197ec65b28a0e48b138a5642a8d0b4e94633a5609544d4c429b674321e4d00abadb51cca5e4fa0e51813ed9bd815861d6cdb2e0787ec8c0b07563268ae25b994ba8c347a4ab2) (dv 12 (2^4) 0x606262810022) (dv 12 (2^1) 0x3ef) (dv 12 (2^2) 0x80a22a)
 (.split 4 0 (.split 6 (-1) (.infeasible (sv 12 (2^13) 0x1769b3e2087e90092e36fc423f509cc51)) (.split 2 (-1) (.infeasible (sv 12 (2^11) 0x2e64f09804a7691e427771)) (.split 5 (-1) (.infeasible (sv 12 (2^10) 0x1568b7241061767a83484)) (.split 9 (-1) (.infeasible (sv 12 (2^11) 0x5470bc58c4dc66b1379c81)) (.split 1 (-1) (.infeasible (sv 12 (2^4) 0x5a4880)) (.split 7 0 (.infeasible (sv 12 (2^6) 0x7902d622e)) (.infeasible (sv 12 (2^13) 0x436647a222fb05e16ac9088362)))))))) (.split 6 (-1) (.split 5 (-1) (.infeasible (sv 12 (2^12) 0x381c11f1f389cb888ae7e15e641)) (.split 8 (-1) (.infeasible (sv 12 (2^5) 0x1688486af5f1)) (.infeasible (sv 12 (2^14) 0x7578c3ea2bddef826f153b2a8f0d22)))) (.split 5 (-1) (.split 1 (-1) (.infeasible (sv 12 (2^11) 0x52ed93faf83246bcbfe74f137951)) (.infeasible (sv 12 (2^9) 0x814471ff43e3b83f0bd01))) (.split 3 (-1) (.infeasible (sv 12 (2^9) 0x4d2478711a5bfd51a846f)) (.split 8 (-1) (.infeasible (sv 12 (2^14) 0x676051123f2053c32d4d3bd4f3c3b1)) (.split 1 (-1) (.infeasible (sv 12 (2^10) 0x5eb7dc1e088f9012a2)) (.infeasible (sv 12 (2^3) 0x1ae780)))))))))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b16r9ok : b16r9.Valid t16 9 := by decide +kernel
def cs16 : Fin 5 → LengthCase 16 15 := ![b16r1,b16r3,b16r5,b16r7,b16r9]
theorem classify16 (n : ℕ) (h : RemData n 16) : (n : ℤ) ∈ allowed266181 := by
 apply classify_table t16 t16ok cs16 ?_ n h
 intro i
 fin_cases i
 · exact b16r1ok
 · exact b16r3ok
 · exact b16r5ok
 · exact b16r7ok
 · exact b16r9ok
end D7Digit266181

namespace D7Digit266181
def t17 : GroupTable 17 15 := {
 trees := ![(.atom 2),(.atom 3),(.atom 4),(.atom 5),(.atom 6),(.atom 7),(.atom 8),(.atom 9),(.atom 11),(.atom 12),(.atom 13),(.atom 14),(.atom 16),(.atom 17),(.join (.atom 15) (.last))]
 mapping := ![0,1,2,3,4,5,6,7,14,8,9,10,11,14,12,13,14]
 reps := ![2,3,4,5,6,7,8,9,11,12,13,14,16,17,10]
 main := 14
 tens := 0
 coefficients := ![(10^16),(10^15),(10^14),(10^13),(10^12),(10^11),(10^10),(10^9),(10^7),(10^6),100000,10000,100,10,100001001]
}
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem t17ok : t17.Valid := by decide +kernel
def b17r1 : LengthCase 17 15 := .normal 9
 {base := (dv 15 (2^2) 0x2288a2aa), step := (dv 15 (2^4) 0x22442c224222422), boundG := (sv 15 (2^5) 0x4a8a328b28d6414), var := ![2,5,6,8,9,10,11,12,13],
  numConst := 11111011101011101, numCoef := ![(2*10^14),(10^11),(2*10^10),(10^7),6000000,100000,20000,200,10],
  rows := (sr 17 9 (2^6) 0xa4489526548952252b5426469522360a932014952aa4a4aa92aa489962654a162454953234ca93244aa9428489922848a152244a932944a912000a24485321448512240641a4429532342912244489222224889000900242891214144851200), right := (denseAt (2^5) 0xc62010601806200000000) }
 (.full 12252240 (dm 9 9 (2^22) 0x2273eb53e0cccf58003c9fcf11d00cd77c3886046a7807390f065d5d4d38f024180149ff23c580ee7a026975e2e29f2750fd53ac432356c00be021cc8277fdf520a7d205470d7f011b0c027717c0bc2050488233d3f3adb7c1dcdf0dfabc93bc02eedc1b19a73570a009c401ca481e8e7f166bfdbab1f7e0b7c7dc804866fc49957824d7db48ff0958803e4e075ec20082a054613c11a6c4cb3ee01840115800d15af4091fc6f5404a807e10fc02907201b058228d00a5140029f428bfe00fb2c0715bf3b3a7c1a1300198bcd7fa0070080a04ff9d70fc4128084377e1641f) (dm 9 9 (2^4) 0x9946101854b3782b704b32b0363228f12521961452132337172c10114410e5a0086bc827226015219) (sm 9 17 (2^24) 0x171d0b9896d50e91ab502c9cd76270c385b827804a2ba1c1fd99b2f7222fb759a2e35529f0a00fba04cb195eb68347c91970c3ae32e8a2be1457af9d1bf73ab6d8514a174d8dacf22a54e7300e26fe9df8fd1e4dc15701fbb09de7104f27f85b6e731294bb76a5c3ada1b9cfcee872a390c804b15f92288f8806e160f4cd7122d78ba705fc2ebc75b76e6cd6e5a1d842aae0f5041c76a9ac01927f8e1b1656362a195e0e7892c5c45a0fda4b118fbdaec3dea4ba23a655723e1bbd1d69b6021c084c925b256cd8fce54cecc117af0d765f321df75f255e75295317ffce6890e77af10cc901a72ff2bf2bd4620f56caaa570de0cd766447a86706e3140311e832b82d04d4e5a0f1a05b88805ec41275994a2abcd2e45a9d67eca5bf64784aaecd184516bab4abd5dba6ca41028ba4033f406ada0a08223ca166951749f8bdb3b6676b502628a1c8b2ac05bb085f6c305743eada4e0d616) (dv 9 (2^4) 0x3643c404) (dv 9 (2^1) 0x1bc) (dv 9 (2^1) 0x0)
 (.split 8 (-1) (.split 5 (-1) (.infeasible (sv 9 (2^9) 0xc5c228fc518af)) (.infeasible (sv 9 (2^9) 0xdd85f8081992f))) (.split 3 (-1) (.infeasible (sv 9 (2^10) 0x10dd599632490b3)) (.infeasible (sv 9 (2^9) 0x15a882da4419d9)))))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b17r1ok : b17r1.Valid t17 1 := by decide +kernel
def b17r3 : LengthCase 17 15 := .normal 9
 {base := (dv 15 (2^3) 0x182430c86c82), step := (dv 15 (2^4) 0x22442c224222422), boundG := (sv 15 (2^5) 0x4a8a328b28d6414), var := ![2,5,6,8,9,10,11,12,13],
  numConst := 10133013303013103, numCoef := ![(2*10^14),(10^11),(2*10^10),(10^7),6000000,100000,20000,200,10],
  rows := (sr 17 9 (2^6) 0xa4489526548952252b5426469522360a932014952aa4a4aa92aa489962654a162454953234ca93244aa9428489922848a152244a932944a912000a24485321448512240641a4429532342912244489222224889000900242891214144851200), right := (denseAt (2^5) 0x8c1284420c04104801040) }
 (.full 12252240 (dm 9 9 (2^22) 0x2273eb53e0cccf58003c9fcf11d00cd77c3886046a7807390f065d5d4d38f024180149ff23c580ee7a026975e2e29f2750fd53ac432356c00be021cc8277fdf520a7d205470d7f011b0c027717c0bc2050488233d3f3adb7c1dcdf0dfabc93bc02eedc1b19a73570a009c401ca481e8e7f166bfdbab1f7e0b7c7dc804866fc49957824d7db48ff0958803e4e075ec20082a054613c11a6c4cb3ee01840115800d15af4091fc6f5404a807e10fc02907201b058228d00a5140029f428bfe00fb2c0715bf3b3a7c1a1300198bcd7fa0070080a04ff9d70fc4128084377e1641f) (dm 9 9 (2^4) 0x9946101854b3782b704b32b0363228f12521961452132337172c10114410e5a0086bc827226015219) (sm 9 17 (2^24) 0x171d0b9896d50e91ab502c9cd76270c385b827804a2ba1c1fd99b2f7222fb759a2e35529f0a00fba04cb195eb68347c91970c3ae32e8a2be1457af9d1bf73ab6d8514a174d8dacf22a54e7300e26fe9df8fd1e4dc15701fbb09de7104f27f85b6e731294bb76a5c3ada1b9cfcee872a390c804b15f92288f8806e160f4cd7122d78ba705fc2ebc75b76e6cd6e5a1d842aae0f5041c76a9ac01927f8e1b1656362a195e0e7892c5c45a0fda4b118fbdaec3dea4ba23a655723e1bbd1d69b6021c084c925b256cd8fce54cecc117af0d765f321df75f255e75295317ffce6890e77af10cc901a72ff2bf2bd4620f56caaa570de0cd766447a86706e3140311e832b82d04d4e5a0f1a05b88805ec41275994a2abcd2e45a9d67eca5bf64784aaecd184516bab4abd5dba6ca41028ba4033f406ada0a08223ca166951749f8bdb3b6676b502628a1c8b2ac05bb085f6c305743eada4e0d616) (dv 9 (2^4) 0xe41c283c4) (dv 9 (2^1) 0x40) ![1,1,1,1,1,1,0,0,1]
 (.split 1 0 (.split 0 0 (.split 5 0 (.infeasible (sv 9 (2^10) 0x8d081014e87f37)) (.infeasible (sv 9 (2^9) 0x21a4c22888d9bee7))) (.split 2 0 (.infeasible (sv 9 (2^7) 0x2b0141685)) (.infeasible (sv 9 (2^5) 0x1f3acc)))) (.infeasible (sv 9 (2^5) 0xb8a8efad))))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b17r3ok : b17r3.Valid t17 3 := by decide +kernel
def b17r5 : LengthCase 17 15 := .normal 8
 {base := (sv 15 (2^4) 0x5452aaa9551525), step := (dv 15 (2^3) 0x94892512512), boundG := (sv 15 (2^5) 0x254519528d6414), var := ![2,5,6,8,10,11,12,13],
  numConst := 12105015505015105, numCoef := ![(2*10^14),(10^11),(2*10^10),(10^7),100000,20000,200,10],
  rows := (sr 17 8 (2^6) 0x52244a952254894ad50992a446c1526405254aa952554955244cb152858915254c8d5264895528509122848a152244a94a25489000a244850a24289120641a442951a148912224491222488900120090a244850a2428900), right := (denseAt (2^5) 0x830280322404018800040) }
 (.gap 12252240 (dv 8 (2^21) 0x60fc24ae56efb0c0011801cfbf8a8b60058be08570) ![(-2),4,2,9,4,(-2),6,6] (sv 17 (2^24) 0x1aafb3d280c28252564d9d8b9c45b568349647a4ad8ad4a2ea5ed8afaef4b07e3e965dde46) 1)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b17r5ok : b17r5.Valid t17 5 := by decide +kernel
def b17r7 : LengthCase 17 15 := .normal 9
 {base := (dv 15 (2^4) 0xe022020e2024222), step := (dv 15 (2^4) 0x22442c224222422), boundG := (sv 15 (2^5) 0x4a8a328b28d6414), var := ![2,5,6,8,9,10,11,12,13],
  numConst := 11121017701017107, numCoef := ![(2*10^14),(10^11),(2*10^10),(10^7),6000000,100000,20000,200,10],
  rows := (sr 17 9 (2^6) 0xa4489526548952252b5426469522360a932014952aa4a4aa92aa489962654a162454953234ca93244aa9428489922848a152244a932944a912000a24485321448512240641a4429532342912244489222224889000900242891214144851200), right := (denseAt (2^5) 0x1c5714c011c05314401080) }
 (.full 12252240 (dm 9 9 (2^22) 0x2273eb53e0cccf58003c9fcf11d00cd77c3886046a7807390f065d5d4d38f024180149ff23c580ee7a026975e2e29f2750fd53ac432356c00be021cc8277fdf520a7d205470d7f011b0c027717c0bc2050488233d3f3adb7c1dcdf0dfabc93bc02eedc1b19a73570a009c401ca481e8e7f166bfdbab1f7e0b7c7dc804866fc49957824d7db48ff0958803e4e075ec20082a054613c11a6c4cb3ee01840115800d15af4091fc6f5404a807e10fc02907201b058228d00a5140029f428bfe00fb2c0715bf3b3a7c1a1300198bcd7fa0070080a04ff9d70fc4128084377e1641f) (dm 9 9 (2^4) 0x9946101854b3782b704b32b0363228f12521961452132337172c10114410e5a0086bc827226015219) (sm 9 17 (2^24) 0x171d0b9896d50e91ab502c9cd76270c385b827804a2ba1c1fd99b2f7222fb759a2e35529f0a00fba04cb195eb68347c91970c3ae32e8a2be1457af9d1bf73ab6d8514a174d8dacf22a54e7300e26fe9df8fd1e4dc15701fbb09de7104f27f85b6e731294bb76a5c3ada1b9cfcee872a390c804b15f92288f8806e160f4cd7122d78ba705fc2ebc75b76e6cd6e5a1d842aae0f5041c76a9ac01927f8e1b1656362a195e0e7892c5c45a0fda4b118fbdaec3dea4ba23a655723e1bbd1d69b6021c084c925b256cd8fce54cecc117af0d765f321df75f255e75295317ffce6890e77af10cc901a72ff2bf2bd4620f56caaa570de0cd766447a86706e3140311e832b82d04d4e5a0f1a05b88805ec41275994a2abcd2e45a9d67eca5bf64784aaecd184516bab4abd5dba6ca41028ba4033f406ada0a08223ca166951749f8bdb3b6676b502628a1c8b2ac05bb085f6c305743eada4e0d616) (dv 9 (2^4) 0x82462453a) (dv 9 (2^1) 0xf5) (sv 9 (2^2) 0x50aa)
 (.split 0 (-1) (.split 6 (-1) (.split 3 0 (.infeasible (sv 9 (2^12) 0x2dd08b78f7810d6bf0ef)) (.split 7 (-1) (.infeasible (sv 9 (2^6) 0x7418e7f7)) (.infeasible (sv 9 (2^9) 0x10a0e8dfc7e1c887)))) (.infeasible (sv 9 (2^15) 0xcea2bf245ff34e271a501af7ab7))) (.split 5 (-1) (.infeasible (sv 9 (2^14) 0xbd0b7edf457067c404c8a2b2f9)) (.split 2 (-1) (.infeasible (sv 9 (2^8) 0x41ac4430758d)) (.infeasible (sv 9 (2^15) 0x8550df596fc4a62117f0e21ab7f))))))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b17r7ok : b17r7.Valid t17 7 := by decide +kernel
def b17r9 : LengthCase 17 15 := .normal 9
 {base := (sv 15 (2^5) 0x9428a34146a2285), step := (dv 15 (2^4) 0x22442c224222422), boundG := (sv 15 (2^5) 0x4a8a328b28d6414), var := ![2,5,6,8,9,10,11,12,13],
  numConst := 10143010903019109, numCoef := ![(2*10^14),(10^11),(2*10^10),(10^7),6000000,100000,20000,200,10],
  rows := (sr 17 9 (2^6) 0xa4489526548952252b5426469522360a932014952aa4a4aa92aa489962654a162454953234ca93244aa9428489922848a152244a932944a912000a24485321448512240641a4429532342912244489222224889000900242891214144851200), right := (denseAt (2^5) 0x1866018231803210000000) }
 (.full 12252240 (dm 9 9 (2^22) 0x2273eb53e0cccf58003c9fcf11d00cd77c3886046a7807390f065d5d4d38f024180149ff23c580ee7a026975e2e29f2750fd53ac432356c00be021cc8277fdf520a7d205470d7f011b0c027717c0bc2050488233d3f3adb7c1dcdf0dfabc93bc02eedc1b19a73570a009c401ca481e8e7f166bfdbab1f7e0b7c7dc804866fc49957824d7db48ff0958803e4e075ec20082a054613c11a6c4cb3ee01840115800d15af4091fc6f5404a807e10fc02907201b058228d00a5140029f428bfe00fb2c0715bf3b3a7c1a1300198bcd7fa0070080a04ff9d70fc4128084377e1641f) (dm 9 9 (2^4) 0x9946101854b3782b704b32b0363228f12521961452132337172c10114410e5a0086bc827226015219) (sm 9 17 (2^24) 0x171d0b9896d50e91ab502c9cd76270c385b827804a2ba1c1fd99b2f7222fb759a2e35529f0a00fba04cb195eb68347c91970c3ae32e8a2be1457af9d1bf73ab6d8514a174d8dacf22a54e7300e26fe9df8fd1e4dc15701fbb09de7104f27f85b6e731294bb76a5c3ada1b9cfcee872a390c804b15f92288f8806e160f4cd7122d78ba705fc2ebc75b76e6cd6e5a1d842aae0f5041c76a9ac01927f8e1b1656362a195e0e7892c5c45a0fda4b118fbdaec3dea4ba23a655723e1bbd1d69b6021c084c925b256cd8fce54cecc117af0d765f321df75f255e75295317ffce6890e77af10cc901a72ff2bf2bd4620f56caaa570de0cd766447a86706e3140311e832b82d04d4e5a0f1a05b88805ec41275994a2abcd2e45a9d67eca5bf64784aaecd184516bab4abd5dba6ca41028ba4033f406ada0a08223ca166951749f8bdb3b6676b502628a1c8b2ac05bb085f6c305743eada4e0d616) ![5,3,5,7,(-6),3,1,5,3] (dv 9 (2^1) 0x7c) (sv 9 (2^2) 0x5a05)
 (.split 0 0 (.split 5 (-1) (.infeasible (sv 9 (2^12) 0x8cdc35e66d730775c670bb)) (.split 6 (-1) (.infeasible (sv 9 (2^10) 0x2ad3765af0df9ff)) (.infeasible (sv 9 (2^9) 0x1494e9c10fe0b)))) (.split 4 (-1) (.infeasible (sv 9 (2^12) 0x7a3004c0325f71a3d0f5)) (.split 7 0 (.infeasible (sv 9 (2^12) 0xad5aa7d61f4390aacc21)) (.infeasible (sv 9 (2^8) 0x2e8270f6a321))))))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b17r9ok : b17r9.Valid t17 9 := by decide +kernel
def cs17 : Fin 5 → LengthCase 17 15 := ![b17r1,b17r3,b17r5,b17r7,b17r9]
theorem classify17 (n : ℕ) (h : RemData n 17) : (n : ℤ) ∈ allowed266181 := by
 apply classify_table t17 t17ok cs17 ?_ n h
 intro i
 fin_cases i
 · exact b17r1ok
 · exact b17r3ok
 · exact b17r5ok
 · exact b17r7ok
 · exact b17r9ok
end D7Digit266181

namespace D7Digit266181
def t18 : GroupTable 18 17 := {
 trees := ![(.atom 2),(.atom 3),(.atom 4),(.atom 5),(.atom 6),(.atom 7),(.atom 8),(.atom 9),(.atom 11),(.atom 12),(.atom 13),(.atom 14),(.atom 15),(.atom 16),(.atom 17),(.atom 18),(.last)]
 mapping := ![0,1,2,3,4,5,6,7,16,8,9,10,11,12,13,14,15,16]
 reps := ![2,3,4,5,6,7,8,9,11,12,13,14,15,16,17,18,10]
 main := 16
 tens := 0
 coefficients := ![(10^17),(10^16),(10^15),(10^14),(10^13),(10^12),(10^11),(10^10),(10^8),(10^7),(10^6),100000,10000,1000,100,10,1000000001]
}
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem t18ok : t18.Valid := by decide +kernel
def b18r1 : LengthCase 18 17 := .normal 14
 {base := (dv 17 (2^2) 0x28a8822a2), step := (dv 17 (2^4) 0x2424a424224242422), boundG := ![0,2,1,0,2,6,3,8,9,4,9,4,1,4,9,4,0], var := ![1,2,4,5,6,7,8,9,10,11,12,13,14,15],
  numConst := 101110101010111011, numCoef := ![(10^16),(2*10^15),(2*10^13),(10^12),(2*10^11),(10^10),(10^8),20000000,(10^6),200000,50000,2000,100,20],
  rows := (sr 18 14 (2^6) 0x2952ab4cad5b152a53a760912912e44a912a548952244a91ae568d62954c11265a953a1489172000aa92a2aa4aa952554952aa4c8962650a132248a942658913a95689423a946a10a7568d42450a14244c9122848a142452854a552854a0a942a54a1400012144951214485090a24485224401903224a991a14c89223464a9112444891244491222488491000000048485122448512142890a2448000), right := (denseAt (2^6) 0x82059c51001430030c008004000) }
 (.full 232792560 ![(dv 14 (2^26) 0x9945813f2cbf1cc1b7dfb953f54b5c7c84d31f9b9970075395f2f729027e598024c4080676cdf4e77941814c40),(dv 14 (2^26) 0x575025c12324819af7d05f8c9f9e2ca833205bf5293ffc46af002cdb47ce9bbc718fce0133882007fe67c9fe01f),(dv 14 (2^27) 0x12e81dfa628d3f3fbc8fee2b7d7c7a40df91db53f5e115e0012cc7d0b56201659f3f9d126403c3867d84658814bd560),(dv 14 (2^27) 0x1190ab821732502d1e9b023e51011f288008b2c204950c9e650ea00cc5dcf9fc55203ee0b7f13d95806fbeb8042981f),(dv 14 (2^26) 0xafe43dc2359376180c323df480121127d69571f1ea2a7e64b51f4ae2f0046b270267d97c22901f17f55c2c0e01f),(dv 14 (2^26) 0x48c33a1266ca830a8450a6751f51e207ce86b5f45221fe2adc60200737c032c584365c013d52603b40fbc01085f),(dv 14 (2^26) 0x590e15e9ab4b730d4f5095005f406d47c74b3a0639817c365aff82237802ff91782539803d201f3014fbcde67a0),(dv 14 (2^26) 0x2c21c5d4570f72f07a0f56d61f09172fd51f2ff3f8cd4056f5400333d808a7aef2e3d07d688200845d281173080),(dv 14 (2^26) 0x948247d437dbf3256b7d29b29f2899c029f4bdf7f572411e5c2046d957c8e615f4bbf9001d81bf965cbc220e33f),(dv 14 (2^26) 0xae16a422c7bb05c329e15370e055b79813b725f612dbbc6598202b835fc4713f02603b7c0385e05812e025e9d1f),(dv 14 (2^26) 0x67b0740f7deaf5a2147dcb5a6084ab47c4f07403597240670b602b236fc60484738ec07c9be19f30e3dbcce3e20),(dv 14 (2^26) 0x961e01431e1f307897c6eee1f1a5b07cd6d61f9b66f820cace092376808f209f4ad08006836bf3ac0b4008fd3f),(dv 14 (2^26) 0x319b05e9b14572ef6d514fc4df028780153c21fa85ae8124abbf6e69f002f39d78342a800d94e02b870c1397e5f),(dv 14 (2^26) 0x7eb56c1bcaf10ee676809f826009a3cfd139d8021ab37cbbbf203c73c7c6155f8449f7fd053a601275281712720)] (sm 14 14 (2^5) 0x3324848a38e0c94512c91c51513c31c944f3c314492192cba2c30a69e3b25961cb1c53493550c1873c3143d11cb3c9092ab922c92c50c99618e1927ae29219b241573448b24445ae3850934f2cb3469e3873419a4818e68a482496490d1cd0c2c3aa6a2683516c18287640788458d) ![(sv 18 (2^28) 0x372cd29f70943dd7e93946ebadd104540f4da91a143f1ec37c6c05cdce5be71d6a58a059489572e3cff0b69abc663f32b9192941261fb6),(sv 18 (2^28) 0x248a973e6de5ed106fd2ddb87c88d4a618142695c781dbd0f51dfa9af9f315b29a658fbab915c998cfcdd3ba8c5ae1d1e45b0860cdd426),(sv 18 (2^28) 0x23838d5fb189ca1b4e2b66b94a14860b1e52754834b167952b884d2d44d217679ac4da8a7a02df07df6c766acbdecad691ef4d6aa0b86e),(sv 18 (2^28) 0x2059603361d38a96fee6fa9aed329cd630d1320e5eb32c2cec6c3d4f8ed584a9527da7d2bb4e2e886951445f630c3074e0657567203f6a),(sv 18 (2^28) 0x1cb8aad2f3009794aa4fc7bd6b8db460cd9fe7646855002f4f1e239f52514987b6d679675a5aaa7e406e59ba4f803fb2947a3d524e0ca2),(sv 18 (2^28) 0xbef8ac37c911e93f5ab48b6f6fcd429362d6243bae747c682ecb3dbcc61d93306d47800ed9c226ce0921aaf83497036a4ef937774a856),(sv 18 (2^28) 0x1dfed6efa77e5057f0703b985b025569df3c6af0b29340dd75fb9e30b1e6ed3dde474eb3fe93d2715d78402faa025c322226b2e3999452),(sv 18 (2^28) 0x3278443f375419d39377f4ab07020e895210ba9ae3e183b2325837c92ad0a46d9a14be7ffe50beb268c40a025d8148b67abc88733dc856),(sv 18 (2^28) 0x1ad8075eddd737f29eb16f801332073764d3efdbf217b76eeeab4e7d6d58f3e86629ffa6deef32a3e5bc2d4e43fa31d0235c84cfdb0aae),(sv 18 (2^28) 0x2708d6f676f0aba56c2679c3ad31cfd4869acb4018503b83b1ec87fc743d74966053cf818f0172e57f737766c4901346998946d82fbfe),(sv 18 (2^28) 0x214002bf48c105351e0f59bed887fc194fc3a8bb83c78aeef9595b7c9f55d4d9b69f3e22faf14377456665cee9cd92700adcbd4bc7e122),(sv 18 (2^28) 0xe80c363634120bb78c6dda9ab9e7c16ed1de95c690fa8f628499d3ff9d298dc9ed9657bb8b0e9186abed2cafbea46b1ef5d5cc708cd6e),(sv 18 (2^28) 0x9046feeba20f530b4dbcac97671aef4de03b8c550255109dcbc514a984d0c000a7c1c7a8e4c3a255699b89e130e28341d6fe0f2829f7e),(sv 18 (2^28) 0x15955731fca96b119d69dcb83e20738013fb74b52ebbf05b0c9101bc7d02dd88a8f9d1fca37cf8f493fa9eeec90593668b6ec46fbb33a)] (dv 14 (2^4) 0x26222a2e6263a6) (dv 14 (2^3) 0x924b249349) (dv 14 (2^3) 0x12412092890)
 (.split 10 (-1) (.split 0 (-1) (.infeasible (sv 14 (2^21) 0x436ee3421dbc5b60efb435c316c7e9592403a67003d3e41d951c631d2b7471a8d769a181)) (.split 7 (-1) (.infeasible (sv 14 (2^21) 0x1bf3894ee75e1c3cb7b360608a9f11df615df07eb59d78828fc503a12cd9bcb3521)) (.infeasible (sv 14 (2^13) 0x66d44ebf73acc59eda117e146d5fb7b5c30f)))) (.split 4 0 (.split 13 0 (.split 3 0 (.split 0 (-1) (.infeasible (sv 14 (2^18) 0x15fe223d7ae333c49b08b12f37dd2101c35e314a8d85797099111)) (.split 1 (-1) (.infeasible (sv 14 (2^13) 0x32dc79725b4900e8fe1cf8a3f0f810a840e1)) (.split 8 (-1) (.infeasible (sv 14 (2^12) 0x161e19e904414e20883bc0fe14bb0df)) (.split 2 (-1) (.infeasible (sv 14 (2^10) 0x3887e4238a788c890c995ea)) (.split 5 (-1) (.infeasible (sv 14 (2^11) 0xa8571531e0c858f43c237f)) (.split 9 (-1) (.infeasible (sv 14 (2^13) 0x96654b93934801040f11e9197c5ff4c8501f)) (.split 6 (-1) (.infeasible (sv 14 (2^13) 0x12bf7e640a276cb054dd37def9668c339)) (.split 12 0 (.infeasible (sv 14 (2^12) 0x524853dec2014c0b9d474967)) (.split 1 0 (.infeasible (sv 14 (2^14) 0x7624c93c22b611fd2c9498f8b6956d9)) (.infeasible (sv 14 (2^8) 0x1210c5c96d84793c))))))))))) (.split 0 (-1) (.infeasible (sv 14 (2^17) 0x50d4a86bda11bcfb2746ffa2b4f938d3729e8f1526f7b65bc1)) (.infeasible (sv 14 (2^16) 0xe53e35ee82644557e191f847fc02238eab2633c7c4e)))) (.split 0 (-1) (.split 2 (-3) (.infeasible (sv 14 (2^7) 0x11caf171a865529d81)) (.split 4 (-1) (.infeasible (sv 14 (2^16) 0x2c5be0e4bc9e5704b6bad9d3912f9790c05d15e2950f)) (.infeasible (sv 14 (2^17) 0x90b388a7ce191056fc67e105f42f19281a0105c446941)))) (.split 7 (-1) (.infeasible (sv 14 (2^13) 0x8a3ceed8722ff096df19b990186c127be7af)) (.infeasible (sv 14 (2^18) 0x5cbfea8c7741e453a88a17638776f533331dd62778be1683dc72f))))) (.split 7 (-1) (.infeasible (sv 14 (2^19) 0x4787c093a79f59e950a225bbe137125e022086db17131410d14eb593e5f1)) (.split 13 (-1) (.infeasible (sv 14 (2^17) 0x27324cf49c2134221f1b1844e0102a308c5811e8444c81)) (.split 0 (-1) (.infeasible (sv 14 (2^14) 0x7c39e83d224957e8fdcd2b183121a3d236a611)) (.split 1 0 (.split 5 (-1) (.infeasible (sv 14 (2^16) 0x1ca12c0b91623e24a3c494502adc1e88dabe52fe)) (.infeasible (sv 14 (2^6) 0x6ed2076cb76e))) (.infeasible (sv 14 (2^16) 0x5a6110dab573c2e1f58410cd2209fb026bcd3e2)))))))))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b18r1ok : b18r1.Valid t18 1 := by decide +kernel
def b18r3 : LengthCase 18 17 := .normal 14
 {base := (dv 17 (2^3) 0x6416410082c82), step := (dv 17 (2^4) 0x2424a424224242422), boundG := ![0,2,1,0,2,6,3,8,9,4,9,4,1,4,9,4,0], var := ![1,2,4,5,6,7,8,9,10,11,12,13,14,15],
  numConst := 101310103010131013, numCoef := ![(10^16),(2*10^15),(2*10^13),(10^12),(2*10^11),(10^10),(10^8),20000000,(10^6),200000,50000,2000,100,20],
  rows := (sr 18 14 (2^6) 0x2952ab4cad5b152a53a760912912e44a912a548952244a91ae568d62954c11265a953a1489172000aa92a2aa4aa952554952aa4c8962650a132248a942658913a95689423a946a10a7568d42450a14244c9122848a142452854a552854a0a942a54a1400012144951214485090a24485224401903224a991a14c89223464a9112444891244491222488491000000048485122448512142890a2448000), right := (denseAt (2^5) 0x31056294240807208400040) }
 (.full 232792560 ![(dv 14 (2^26) 0x9945813f2cbf1cc1b7dfb953f54b5c7c84d31f9b9970075395f2f729027e598024c4080676cdf4e77941814c40),(dv 14 (2^26) 0x575025c12324819af7d05f8c9f9e2ca833205bf5293ffc46af002cdb47ce9bbc718fce0133882007fe67c9fe01f),(dv 14 (2^27) 0x12e81dfa628d3f3fbc8fee2b7d7c7a40df91db53f5e115e0012cc7d0b56201659f3f9d126403c3867d84658814bd560),(dv 14 (2^27) 0x1190ab821732502d1e9b023e51011f288008b2c204950c9e650ea00cc5dcf9fc55203ee0b7f13d95806fbeb8042981f),(dv 14 (2^26) 0xafe43dc2359376180c323df480121127d69571f1ea2a7e64b51f4ae2f0046b270267d97c22901f17f55c2c0e01f),(dv 14 (2^26) 0x48c33a1266ca830a8450a6751f51e207ce86b5f45221fe2adc60200737c032c584365c013d52603b40fbc01085f),(dv 14 (2^26) 0x590e15e9ab4b730d4f5095005f406d47c74b3a0639817c365aff82237802ff91782539803d201f3014fbcde67a0),(dv 14 (2^26) 0x2c21c5d4570f72f07a0f56d61f09172fd51f2ff3f8cd4056f5400333d808a7aef2e3d07d688200845d281173080),(dv 14 (2^26) 0x948247d437dbf3256b7d29b29f2899c029f4bdf7f572411e5c2046d957c8e615f4bbf9001d81bf965cbc220e33f),(dv 14 (2^26) 0xae16a422c7bb05c329e15370e055b79813b725f612dbbc6598202b835fc4713f02603b7c0385e05812e025e9d1f),(dv 14 (2^26) 0x67b0740f7deaf5a2147dcb5a6084ab47c4f07403597240670b602b236fc60484738ec07c9be19f30e3dbcce3e20),(dv 14 (2^26) 0x961e01431e1f307897c6eee1f1a5b07cd6d61f9b66f820cace092376808f209f4ad08006836bf3ac0b4008fd3f),(dv 14 (2^26) 0x319b05e9b14572ef6d514fc4df028780153c21fa85ae8124abbf6e69f002f39d78342a800d94e02b870c1397e5f),(dv 14 (2^26) 0x7eb56c1bcaf10ee676809f826009a3cfd139d8021ab37cbbbf203c73c7c6155f8449f7fd053a601275281712720)] (sm 14 14 (2^5) 0x3324848a38e0c94512c91c51513c31c944f3c314492192cba2c30a69e3b25961cb1c53493550c1873c3143d11cb3c9092ab922c92c50c99618e1927ae29219b241573448b24445ae3850934f2cb3469e3873419a4818e68a482496490d1cd0c2c3aa6a2683516c18287640788458d) ![(sv 18 (2^28) 0x372cd29f70943dd7e93946ebadd104540f4da91a143f1ec37c6c05cdce5be71d6a58a059489572e3cff0b69abc663f32b9192941261fb6),(sv 18 (2^28) 0x248a973e6de5ed106fd2ddb87c88d4a618142695c781dbd0f51dfa9af9f315b29a658fbab915c998cfcdd3ba8c5ae1d1e45b0860cdd426),(sv 18 (2^28) 0x23838d5fb189ca1b4e2b66b94a14860b1e52754834b167952b884d2d44d217679ac4da8a7a02df07df6c766acbdecad691ef4d6aa0b86e),(sv 18 (2^28) 0x2059603361d38a96fee6fa9aed329cd630d1320e5eb32c2cec6c3d4f8ed584a9527da7d2bb4e2e886951445f630c3074e0657567203f6a),(sv 18 (2^28) 0x1cb8aad2f3009794aa4fc7bd6b8db460cd9fe7646855002f4f1e239f52514987b6d679675a5aaa7e406e59ba4f803fb2947a3d524e0ca2),(sv 18 (2^28) 0xbef8ac37c911e93f5ab48b6f6fcd429362d6243bae747c682ecb3dbcc61d93306d47800ed9c226ce0921aaf83497036a4ef937774a856),(sv 18 (2^28) 0x1dfed6efa77e5057f0703b985b025569df3c6af0b29340dd75fb9e30b1e6ed3dde474eb3fe93d2715d78402faa025c322226b2e3999452),(sv 18 (2^28) 0x3278443f375419d39377f4ab07020e895210ba9ae3e183b2325837c92ad0a46d9a14be7ffe50beb268c40a025d8148b67abc88733dc856),(sv 18 (2^28) 0x1ad8075eddd737f29eb16f801332073764d3efdbf217b76eeeab4e7d6d58f3e86629ffa6deef32a3e5bc2d4e43fa31d0235c84cfdb0aae),(sv 18 (2^28) 0x2708d6f676f0aba56c2679c3ad31cfd4869acb4018503b83b1ec87fc743d74966053cf818f0172e57f737766c4901346998946d82fbfe),(sv 18 (2^28) 0x214002bf48c105351e0f59bed887fc194fc3a8bb83c78aeef9595b7c9f55d4d9b69f3e22faf14377456665cee9cd92700adcbd4bc7e122),(sv 18 (2^28) 0xe80c363634120bb78c6dda9ab9e7c16ed1de95c690fa8f628499d3ff9d298dc9ed9657bb8b0e9186abed2cafbea46b1ef5d5cc708cd6e),(sv 18 (2^28) 0x9046feeba20f530b4dbcac97671aef4de03b8c550255109dcbc514a984d0c000a7c1c7a8e4c3a255699b89e130e28341d6fe0f2829f7e),(sv 18 (2^28) 0x15955731fca96b119d69dcb83e20738013fb74b52ebbf05b0c9101bc7d02dd88a8f9d1fca37cf8f493fa9eeec90593668b6ec46fbb33a)] (dv 14 (2^4) 0x26453886638200) (dv 14 (2^3) 0x3243249149) (dv 14 (2^3) 0x12422092c90)
 (.split 6 (-1) (.split 13 0 (.split 4 0 (.split 0 (-1) (.infeasible (sv 14 (2^16) 0x1a4e27efcba83d7e1e0349a57c99495108b89145b1cb5311)) (.infeasible (sv 14 (2^16) 0xa5de98644539e50115a8f86ba2207b06d88f6c4500e38e1))) (.split 10 (-1) (.infeasible (sv 14 (2^21) 0xc33f4b08d8e46440629aff3a44041d3f72d198429bc1852cf73c07ddc2869)) (.infeasible (sv 14 (2^19) 0x2802c9f512ebe472bf22261c7f16d320342b81799252e50515fad4c5)))) (.split 8 (-2) (.infeasible (sv 14 (2^21) 0x4aa14eed41384b93bc262e0847a3b872884b056f1f45258460f)) (.split 2 (-3) (.infeasible (sv 14 (2^12) 0x38bcbce7b284825ab8a0857e192dc1)) (.split 3 1 (.split 0 (-1) (.infeasible (sv 14 (2^8) 0x197e98bcbf85dc97444609)) (.infeasible (sv 14 (2^18) 0x2374e2e31d43ed9164178602be07e5970419009369846e3fb1aff))) (.split 4 (-1) (.split 11 (-1) (.infeasible (sv 14 (2^15) 0x275f2978974b8a175810204061baf23b7164f)) (.infeasible (sv 14 (2^15) 0xda8e35ce291919372c7dca0382f5f38e72f5f))) (.split 10 (-1) (.infeasible (sv 14 (2^15) 0x19a1dd9fcf6b8701bb4f043025806545f81ef2101)) (.infeasible (sv 14 (2^16) 0x14a5ab77c8eb10647c0f6294eb74d9f077e77f9)))))))) (.split 4 0 (.split 5 (-1) (.split 7 (-1) (.infeasible (sv 14 (2^13) 0x107e29a646f6ddeaa726a222b9453443f)) (.infeasible (sv 14 (2^13) 0x1cde0bd6bc1b6fc68f007e83c2905cb5f))) (.split 1 (-1) (.infeasible (sv 14 (2^12) 0x85e0d78845a736c70ebe10241661df)) (.split 9 0 (.split 8 (-1) (.infeasible (sv 14 (2^13) 0x2cc41d99432406a24dc7f9107d98fd806ecf)) (.split 7 (-1) (.infeasible (sv 14 (2^13) 0x518213dc247060b8197977c2f17474731)) (.split 11 0 (.infeasible (sv 14 (2^14) 0x1db493c94eb100e65083e99fc173a79f)) (.infeasible (sv 14 (2^10) 0x6ea4d0f31e9f67ab7a74f58b306f))))) (.split 11 (-1) (.infeasible (sv 14 (2^10) 0x14f979847ae6814cd78370a9)) (.split 13 0 (.split 12 (-1) (.infeasible (sv 14 (2^15) 0xd3b4dadce9951d0f267f02dd200f2e5119452449)) (.split 11 0 (.infeasible (sv 14 (2^16) 0x3abbe1cc464c5f4779001f977638b4b5f757dc8d)) (.infeasible (sv 14 (2^24) 0x19aaace123485cb0054ee1a5192d544dd9ad76e2138053fe5c79210ec58540471c8a71)))) (.split 3 1 (.infeasible (sv 14 (2^13) 0x8bdb658d5106220c3cec5227cc411505b1f)) (.split 0 (-1) (.infeasible (sv 14 (2^11) 0x179933bcbb4f525c031b971512d9)) (.infeasible (sv 14 (2^20) 0x1b085eab5f99317c4caa4206563c7a1dee3f1b1583f87913d245be9782f))))))))) (.split 5 (-1) (.split 2 (-2) (.infeasible (sv 14 (2^22) 0x1c0e1c8de97925ce5f053fbcc704f94517049a2678a9ddb69a86258d704530e7b28561)) (.split 7 (-1) (.infeasible (sv 14 (2^20) 0x2326b21eaf932bb5deaafc59b7e5563852bc3e2489f2ce08404aa314f21)) (.infeasible (sv 14 (2^18) 0x2872caeb791ea1f899e3d81a11f63ebe8f682c0a4fef91791)))) (.split 13 0 (.split 11 (-1) (.infeasible (sv 14 (2^16) 0x1dd820c71c3722d15ed406535b238ab062cd7f5a7e6d)) (.split 1 0 (.infeasible (sv 14 (2^11) 0x7e22d7cbc8548d1e26f1511a5969)) (.infeasible (sv 14 (2^11) 0x8e106bda72a821ff18d437377265a09)))) (.infeasible (sv 14 (2^17) 0x948bd8f3097953be4da08e8f9089be1a818970706ae409a7)))))))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b18r3ok : b18r3.Valid t18 3 := by decide +kernel
def b18r5 : LengthCase 18 17 := .normal 14
 {base := (sv 17 (2^4) 0x1528a28a145145), step := (dv 17 (2^4) 0x2424a424224242422), boundG := ![0,2,1,0,2,6,3,8,9,4,9,4,1,4,9,4,0], var := ![1,2,4,5,6,7,8,9,10,11,12,13,14,15],
  numConst := 101010105010101015, numCoef := ![(10^16),(2*10^15),(2*10^13),(10^12),(2*10^11),(10^10),(10^8),20000000,(10^6),200000,50000,2000,100,20],
  rows := (sr 18 14 (2^6) 0x2952ab4cad5b152a53a760912912e44a912a548952244a91ae568d62954c11265a953a1489172000aa92a2aa4aa952554952aa4c8962650a132248a942658913a95689423a946a10a7568d42450a14244c9122848a142452854a552854a0a942a54a1400012144951214485090a24485224401903224a991a14c89223464a9112444891244491222488491000000048485122448512142890a2448000), right := (denseAt (2^5) 0x11485000c52000118801000) }
 (.full 232792560 ![(dv 14 (2^26) 0x9945813f2cbf1cc1b7dfb953f54b5c7c84d31f9b9970075395f2f729027e598024c4080676cdf4e77941814c40),(dv 14 (2^26) 0x575025c12324819af7d05f8c9f9e2ca833205bf5293ffc46af002cdb47ce9bbc718fce0133882007fe67c9fe01f),(dv 14 (2^27) 0x12e81dfa628d3f3fbc8fee2b7d7c7a40df91db53f5e115e0012cc7d0b56201659f3f9d126403c3867d84658814bd560),(dv 14 (2^27) 0x1190ab821732502d1e9b023e51011f288008b2c204950c9e650ea00cc5dcf9fc55203ee0b7f13d95806fbeb8042981f),(dv 14 (2^26) 0xafe43dc2359376180c323df480121127d69571f1ea2a7e64b51f4ae2f0046b270267d97c22901f17f55c2c0e01f),(dv 14 (2^26) 0x48c33a1266ca830a8450a6751f51e207ce86b5f45221fe2adc60200737c032c584365c013d52603b40fbc01085f),(dv 14 (2^26) 0x590e15e9ab4b730d4f5095005f406d47c74b3a0639817c365aff82237802ff91782539803d201f3014fbcde67a0),(dv 14 (2^26) 0x2c21c5d4570f72f07a0f56d61f09172fd51f2ff3f8cd4056f5400333d808a7aef2e3d07d688200845d281173080),(dv 14 (2^26) 0x948247d437dbf3256b7d29b29f2899c029f4bdf7f572411e5c2046d957c8e615f4bbf9001d81bf965cbc220e33f),(dv 14 (2^26) 0xae16a422c7bb05c329e15370e055b79813b725f612dbbc6598202b835fc4713f02603b7c0385e05812e025e9d1f),(dv 14 (2^26) 0x67b0740f7deaf5a2147dcb5a6084ab47c4f07403597240670b602b236fc60484738ec07c9be19f30e3dbcce3e20),(dv 14 (2^26) 0x961e01431e1f307897c6eee1f1a5b07cd6d61f9b66f820cace092376808f209f4ad08006836bf3ac0b4008fd3f),(dv 14 (2^26) 0x319b05e9b14572ef6d514fc4df028780153c21fa85ae8124abbf6e69f002f39d78342a800d94e02b870c1397e5f),(dv 14 (2^26) 0x7eb56c1bcaf10ee676809f826009a3cfd139d8021ab37cbbbf203c73c7c6155f8449f7fd053a601275281712720)] (sm 14 14 (2^5) 0x3324848a38e0c94512c91c51513c31c944f3c314492192cba2c30a69e3b25961cb1c53493550c1873c3143d11cb3c9092ab922c92c50c99618e1927ae29219b241573448b24445ae3850934f2cb3469e3873419a4818e68a482496490d1cd0c2c3aa6a2683516c18287640788458d) ![(sv 18 (2^28) 0x372cd29f70943dd7e93946ebadd104540f4da91a143f1ec37c6c05cdce5be71d6a58a059489572e3cff0b69abc663f32b9192941261fb6),(sv 18 (2^28) 0x248a973e6de5ed106fd2ddb87c88d4a618142695c781dbd0f51dfa9af9f315b29a658fbab915c998cfcdd3ba8c5ae1d1e45b0860cdd426),(sv 18 (2^28) 0x23838d5fb189ca1b4e2b66b94a14860b1e52754834b167952b884d2d44d217679ac4da8a7a02df07df6c766acbdecad691ef4d6aa0b86e),(sv 18 (2^28) 0x2059603361d38a96fee6fa9aed329cd630d1320e5eb32c2cec6c3d4f8ed584a9527da7d2bb4e2e886951445f630c3074e0657567203f6a),(sv 18 (2^28) 0x1cb8aad2f3009794aa4fc7bd6b8db460cd9fe7646855002f4f1e239f52514987b6d679675a5aaa7e406e59ba4f803fb2947a3d524e0ca2),(sv 18 (2^28) 0xbef8ac37c911e93f5ab48b6f6fcd429362d6243bae747c682ecb3dbcc61d93306d47800ed9c226ce0921aaf83497036a4ef937774a856),(sv 18 (2^28) 0x1dfed6efa77e5057f0703b985b025569df3c6af0b29340dd75fb9e30b1e6ed3dde474eb3fe93d2715d78402faa025c322226b2e3999452),(sv 18 (2^28) 0x3278443f375419d39377f4ab07020e895210ba9ae3e183b2325837c92ad0a46d9a14be7ffe50beb268c40a025d8148b67abc88733dc856),(sv 18 (2^28) 0x1ad8075eddd737f29eb16f801332073764d3efdbf217b76eeeab4e7d6d58f3e86629ffa6deef32a3e5bc2d4e43fa31d0235c84cfdb0aae),(sv 18 (2^28) 0x2708d6f676f0aba56c2679c3ad31cfd4869acb4018503b83b1ec87fc743d74966053cf818f0172e57f737766c4901346998946d82fbfe),(sv 18 (2^28) 0x214002bf48c105351e0f59bed887fc194fc3a8bb83c78aeef9595b7c9f55d4d9b69f3e22faf14377456665cee9cd92700adcbd4bc7e122),(sv 18 (2^28) 0xe80c363634120bb78c6dda9ab9e7c16ed1de95c690fa8f628499d3ff9d298dc9ed9657bb8b0e9186abed2cafbea46b1ef5d5cc708cd6e),(sv 18 (2^28) 0x9046feeba20f530b4dbcac97671aef4de03b8c550255109dcbc514a984d0c000a7c1c7a8e4c3a255699b89e130e28341d6fe0f2829f7e),(sv 18 (2^28) 0x15955731fca96b119d69dcb83e20738013fb74b52ebbf05b0c9101bc7d02dd88a8f9d1fca37cf8f493fa9eeec90593668b6ec46fbb33a)] (dv 14 (2^5) 0x4090d032846000c3) (dv 14 (2^2) 0x15711d1) (dv 14 (2^3) 0x12412092512)
 (.split 13 0 (.split 2 0 (.split 9 (-1) (.infeasible (sv 14 (2^10) 0x278896883d2882f95b0dfe72)) (.split 11 (-1) (.infeasible (sv 14 (2^19) 0x2998c9ab3843149e6c0e582cc9519810e6570e899128a13f5e938ee1)) (.split 10 (-1) (.infeasible (sv 14 (2^13) 0x4e824f55c81a43ca21108529f99062ee1)) (.split 3 (-1) (.infeasible (sv 14 (2^17) 0x2dd444e09c63310ef1aa704872d96ea6648b99af551679)) (.infeasible (sv 14 (2^12) 0x201a7ebdfc99e318854b0105482e61)))))) (.split 8 (-1) (.split 10 (-1) (.infeasible (sv 14 (2^17) 0x79a048466e21c2e4179554160786193f0f02c8fff2807c)) (.split 12 0 (.infeasible (sv 14 (2^9) 0x1fa1d1220428610c4ff)) (.infeasible (sv 14 (2^8) 0x26e41c3650e312ba7f)))) (.split 10 (-1) (.infeasible (sv 14 (2^17) 0xcd7647b0c65d87723043e0307d8e04ebbbbae6524e7b41)) (.split 6 0 (.infeasible (sv 14 (2^19) 0x22b1b5163fc85144199859acfc2df043214ab67bebedc225301)) (.split 3 (-1) (.split 9 (-1) (.infeasible (sv 14 (2^9) 0x12c9b207381ea9e50952)) (.infeasible (sv 14 (2^12) 0x4ebc57200fd617bb84d22c41))) (.infeasible (sv 14 (2^13) 0x17a56ed8470c137fbee3ba8df5))))))) (.split 6 (-1) (.infeasible (sv 14 (2^14) 0x1a23e0772c9f245e722e83b275f25a2431d9689)) (.split 2 (-1) (.split 1 0 (.infeasible (sv 14 (2^16) 0x8fbe170441ede835fcaba231c7abfca405c0b57)) (.infeasible (sv 14 (2^11) 0xdeec3a0f3177ee814e51237f84a))) (.split 11 (-1) (.infeasible (sv 14 (2^10) 0x4f211c59da1150c818821248fd67aff)) (.split 4 (-1) (.split 3 0 (.split 8 (-1) (.infeasible (sv 14 (2^10) 0xbf871b390088a718d042c1f)) (.infeasible (sv 14 (2^12) 0x111e7a9c1047dfba7dae25f51fdefdf))) (.infeasible (sv 14 (2^13) 0x123982dc179c851b077bdbc417))) (.split 10 (-1) (.infeasible (sv 14 (2^14) 0x7a8994fa817260542780a3e0f2ca1fdebf9e5f)) (.infeasible (sv 14 (2^11) 0x77eeab37f9f12df83da29f86f7bf)))))))))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b18r5ok : b18r5.Valid t18 5 := by decide +kernel
def b18r7 : LengthCase 18 17 := .normal 14
 {base := (sv 17 (2^4) 0x1d28a928a1454945), step := (dv 17 (2^4) 0x2424a424224242422), boundG := ![0,2,1,0,2,6,3,8,9,4,9,4,1,4,9,4,0], var := ![1,2,4,5,6,7,8,9,10,11,12,13,14,15],
  numConst := 101210107010121017, numCoef := ![(10^16),(2*10^15),(2*10^13),(10^12),(2*10^11),(10^10),(10^8),20000000,(10^6),200000,50000,2000,100,20],
  rows := (sr 18 14 (2^6) 0x2952ab4cad5b152a53a760912912e44a912a548952244a91ae568d62954c11265a953a1489172000aa92a2aa4aa952554952aa4c8962650a132248a942658913a95689423a946a10a7568d42450a14244c9122848a142452854a552854a0a942a54a1400012144951214485090a24485224401903224a991a14c89223464a9112444891244491222488491000000048485122448512142890a2448000), right := (denseAt (2^5) 0x424004141001004400040) }
 (.full 232792560 ![(dv 14 (2^26) 0x9945813f2cbf1cc1b7dfb953f54b5c7c84d31f9b9970075395f2f729027e598024c4080676cdf4e77941814c40),(dv 14 (2^26) 0x575025c12324819af7d05f8c9f9e2ca833205bf5293ffc46af002cdb47ce9bbc718fce0133882007fe67c9fe01f),(dv 14 (2^27) 0x12e81dfa628d3f3fbc8fee2b7d7c7a40df91db53f5e115e0012cc7d0b56201659f3f9d126403c3867d84658814bd560),(dv 14 (2^27) 0x1190ab821732502d1e9b023e51011f288008b2c204950c9e650ea00cc5dcf9fc55203ee0b7f13d95806fbeb8042981f),(dv 14 (2^26) 0xafe43dc2359376180c323df480121127d69571f1ea2a7e64b51f4ae2f0046b270267d97c22901f17f55c2c0e01f),(dv 14 (2^26) 0x48c33a1266ca830a8450a6751f51e207ce86b5f45221fe2adc60200737c032c584365c013d52603b40fbc01085f),(dv 14 (2^26) 0x590e15e9ab4b730d4f5095005f406d47c74b3a0639817c365aff82237802ff91782539803d201f3014fbcde67a0),(dv 14 (2^26) 0x2c21c5d4570f72f07a0f56d61f09172fd51f2ff3f8cd4056f5400333d808a7aef2e3d07d688200845d281173080),(dv 14 (2^26) 0x948247d437dbf3256b7d29b29f2899c029f4bdf7f572411e5c2046d957c8e615f4bbf9001d81bf965cbc220e33f),(dv 14 (2^26) 0xae16a422c7bb05c329e15370e055b79813b725f612dbbc6598202b835fc4713f02603b7c0385e05812e025e9d1f),(dv 14 (2^26) 0x67b0740f7deaf5a2147dcb5a6084ab47c4f07403597240670b602b236fc60484738ec07c9be19f30e3dbcce3e20),(dv 14 (2^26) 0x961e01431e1f307897c6eee1f1a5b07cd6d61f9b66f820cace092376808f209f4ad08006836bf3ac0b4008fd3f),(dv 14 (2^26) 0x319b05e9b14572ef6d514fc4df028780153c21fa85ae8124abbf6e69f002f39d78342a800d94e02b870c1397e5f),(dv 14 (2^26) 0x7eb56c1bcaf10ee676809f826009a3cfd139d8021ab37cbbbf203c73c7c6155f8449f7fd053a601275281712720)] (sm 14 14 (2^5) 0x3324848a38e0c94512c91c51513c31c944f3c314492192cba2c30a69e3b25961cb1c53493550c1873c3143d11cb3c9092ab922c92c50c99618e1927ae29219b241573448b24445ae3850934f2cb3469e3873419a4818e68a482496490d1cd0c2c3aa6a2683516c18287640788458d) ![(sv 18 (2^28) 0x372cd29f70943dd7e93946ebadd104540f4da91a143f1ec37c6c05cdce5be71d6a58a059489572e3cff0b69abc663f32b9192941261fb6),(sv 18 (2^28) 0x248a973e6de5ed106fd2ddb87c88d4a618142695c781dbd0f51dfa9af9f315b29a658fbab915c998cfcdd3ba8c5ae1d1e45b0860cdd426),(sv 18 (2^28) 0x23838d5fb189ca1b4e2b66b94a14860b1e52754834b167952b884d2d44d217679ac4da8a7a02df07df6c766acbdecad691ef4d6aa0b86e),(sv 18 (2^28) 0x2059603361d38a96fee6fa9aed329cd630d1320e5eb32c2cec6c3d4f8ed584a9527da7d2bb4e2e886951445f630c3074e0657567203f6a),(sv 18 (2^28) 0x1cb8aad2f3009794aa4fc7bd6b8db460cd9fe7646855002f4f1e239f52514987b6d679675a5aaa7e406e59ba4f803fb2947a3d524e0ca2),(sv 18 (2^28) 0xbef8ac37c911e93f5ab48b6f6fcd429362d6243bae747c682ecb3dbcc61d93306d47800ed9c226ce0921aaf83497036a4ef937774a856),(sv 18 (2^28) 0x1dfed6efa77e5057f0703b985b025569df3c6af0b29340dd75fb9e30b1e6ed3dde474eb3fe93d2715d78402faa025c322226b2e3999452),(sv 18 (2^28) 0x3278443f375419d39377f4ab07020e895210ba9ae3e183b2325837c92ad0a46d9a14be7ffe50beb268c40a025d8148b67abc88733dc856),(sv 18 (2^28) 0x1ad8075eddd737f29eb16f801332073764d3efdbf217b76eeeab4e7d6d58f3e86629ffa6deef32a3e5bc2d4e43fa31d0235c84cfdb0aae),(sv 18 (2^28) 0x2708d6f676f0aba56c2679c3ad31cfd4869acb4018503b83b1ec87fc743d74966053cf818f0172e57f737766c4901346998946d82fbfe),(sv 18 (2^28) 0x214002bf48c105351e0f59bed887fc194fc3a8bb83c78aeef9595b7c9f55d4d9b69f3e22faf14377456665cee9cd92700adcbd4bc7e122),(sv 18 (2^28) 0xe80c363634120bb78c6dda9ab9e7c16ed1de95c690fa8f628499d3ff9d298dc9ed9657bb8b0e9186abed2cafbea46b1ef5d5cc708cd6e),(sv 18 (2^28) 0x9046feeba20f530b4dbcac97671aef4de03b8c550255109dcbc514a984d0c000a7c1c7a8e4c3a255699b89e130e28341d6fe0f2829f7e),(sv 18 (2^28) 0x15955731fca96b119d69dcb83e20738013fb74b52ebbf05b0c9101bc7d02dd88a8f9d1fca37cf8f493fa9eeec90593668b6ec46fbb33a)] (dv 14 (2^4) 0x4a4c8a48ac4144) (dv 14 (2^2) 0x55511d1) (dv 14 (2^3) 0x14414490592)
 (.split 4 (-1) (.split 2 (-1) (.split 5 0 (.infeasible (sv 14 (2^16) 0x182be25691722a4cee4cc71339273748f61a665f)) (.split 11 (-1) (.infeasible (sv 14 (2^12) 0xedea671fe4996acc2385232a95f)) (.infeasible (sv 14 (2^17) 0x4664e4ac387c7e849f897c7c01a9b2a02713a408e1)))) (.split 8 (-1) (.infeasible (sv 14 (2^14) 0x9daec4dc85d936196bef14219be6724d47f270f9df)) (.split 7 0 (.split 11 (-1) (.infeasible (sv 14 (2^20) 0x4a3cf145028fcc44be82e1163f2f5eaaa25a20f2cf095b780f42211481)) (.split 10 (-1) (.infeasible (sv 14 (2^15) 0x15a797306a11d7f3c150412b3374f24190f1729c7)) (.infeasible (sv 14 (2^16) 0x1fee0df7409fc0023515d79a4c4d5626351)))) (.split 0 (-1) (.infeasible (sv 14 (2^14) 0x5aa215191afe6a9a11fc3f4f5b588b2e6fd2d7aa79)) (.split 2 0 (.split 8 0 (.infeasible (sv 14 (2^14) 0x338e0f642a5ca8101c1f7082a8fc83fb41f)) (.infeasible (sv 14 (2^13) 0x1d8e09f210e5a1b33bd131aeec57c81ae))) (.split 8 0 (.split 11 0 (.infeasible (sv 14 (2^15) 0x2e8436f699c4545c036c7373759e7)) (.infeasible (sv 14 (2^6) 0xb816be0707))) (.split 13 (-1) (.infeasible (sv 14 (2^22) 0x5b7c468af829a407110a87e0f7fae2c3c3c1eacb4d39679473211e0c92)) (.split 1 0 (.infeasible (sv 14 (2^14) 0x1bd1b69923a2875ec41d330860b101fb806)) (.split 6 (-1) (.infeasible (sv 14 (2^11) 0x3a60b1e638a101daec823e2c3)) (.split 3 0 (.split 12 0 (.infeasible (sv 14 (2^10) 0xf0415b1da143dcb)) (.infeasible (sv 14 (2^15) 0x960e13b34236305f1b1f829f8653e363e1b1f))) (.infeasible (sv 14 (2^10) 0x688e0e2aa1bb50f35e51837)))))))))))) (.split 0 (-1) (.infeasible (sv 14 (2^18) 0xf7f4a2937350875497d38bfa568081f10d1751281422957d07d0cc4a1)) (.split 3 (-1) (.split 7 0 (.infeasible (sv 14 (2^19) 0x5a4784c0eba0638127662d7e217c0e79c67a5fd18a2a1092b9)) (.split 13 (-1) (.split 6 0 (.split 9 (-1) (.infeasible (sv 14 (2^11) 0xcc2dbd1311e141f8a84274342b12)) (.infeasible (sv 14 (2^13) 0x775c144dc42f664ef3078f02ca029f92dc09))) (.split 10 (-1) (.infeasible (sv 14 (2^9) 0xec9c8bee1b4939f7166)) (.split 3 (-2) (.infeasible (sv 14 (2^14) 0x13bc9b9d8fc1231d146f2bb44ec92b3)) (.split 8 0 (.infeasible (sv 14 (2^9) 0x487b52540843d23c182)) (.infeasible (sv 14 (2^14) 0x1cf25d9bf78c83493d3a2eae045f421a)))))) (.infeasible (sv 14 (2^10) 0x2cfc794825260ae8d45a519c77)))) (.split 10 (-1) (.infeasible (sv 14 (2^11) 0x1129f44f671437021f1b663f56308f)) (.split 8 0 (.split 11 (-1) (.infeasible (sv 14 (2^18) 0xbc5644d6227bb34a6c5f288c4a3b4a1c20187c4d1c9dd4f)) (.split 5 0 (.infeasible (sv 14 (2^16) 0xe7ce1db94d77c057837578a927c6ece44c1)) (.infeasible (sv 14 (2^15) 0x4c5700a944afc84887464024d2fd100df55f906ff)))) (.infeasible (sv 14 (2^18) 0x81ef850bc7d34920c10c8d08db8324ba20c4dc2124b9929))))))))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b18r7ok : b18r7.Valid t18 7 := by decide +kernel
def b18r9 : LengthCase 18 17 := .normal 14
 {base := (sv 17 (2^5) 0x9450a88a14142a2285), step := (dv 17 (2^4) 0x2424a424224242422), boundG := ![0,2,1,0,2,6,3,8,9,4,9,4,1,4,9,4,0], var := ![1,2,4,5,6,7,8,9,10,11,12,13,14,15],
  numConst := 101410109010141019, numCoef := ![(10^16),(2*10^15),(2*10^13),(10^12),(2*10^11),(10^10),(10^8),20000000,(10^6),200000,50000,2000,100,20],
  rows := (sr 18 14 (2^6) 0x2952ab4cad5b152a53a760912912e44a912a548952244a91ae568d62954c11265a953a1489172000aa92a2aa4aa952554952aa4c8962650a132248a942658913a95689423a946a10a7568d42450a14244c9122848a142452854a552854a0a942a54a1400012144951214485090a24485224401903224a991a14c89223464a9112444891244491222488491000000048485122448512142890a2448000), right := (denseAt (2^5) 0x3d8d300833000230c001080) }
 (.full 232792560 ![(dv 14 (2^26) 0x9945813f2cbf1cc1b7dfb953f54b5c7c84d31f9b9970075395f2f729027e598024c4080676cdf4e77941814c40),(dv 14 (2^26) 0x575025c12324819af7d05f8c9f9e2ca833205bf5293ffc46af002cdb47ce9bbc718fce0133882007fe67c9fe01f),(dv 14 (2^27) 0x12e81dfa628d3f3fbc8fee2b7d7c7a40df91db53f5e115e0012cc7d0b56201659f3f9d126403c3867d84658814bd560),(dv 14 (2^27) 0x1190ab821732502d1e9b023e51011f288008b2c204950c9e650ea00cc5dcf9fc55203ee0b7f13d95806fbeb8042981f),(dv 14 (2^26) 0xafe43dc2359376180c323df480121127d69571f1ea2a7e64b51f4ae2f0046b270267d97c22901f17f55c2c0e01f),(dv 14 (2^26) 0x48c33a1266ca830a8450a6751f51e207ce86b5f45221fe2adc60200737c032c584365c013d52603b40fbc01085f),(dv 14 (2^26) 0x590e15e9ab4b730d4f5095005f406d47c74b3a0639817c365aff82237802ff91782539803d201f3014fbcde67a0),(dv 14 (2^26) 0x2c21c5d4570f72f07a0f56d61f09172fd51f2ff3f8cd4056f5400333d808a7aef2e3d07d688200845d281173080),(dv 14 (2^26) 0x948247d437dbf3256b7d29b29f2899c029f4bdf7f572411e5c2046d957c8e615f4bbf9001d81bf965cbc220e33f),(dv 14 (2^26) 0xae16a422c7bb05c329e15370e055b79813b725f612dbbc6598202b835fc4713f02603b7c0385e05812e025e9d1f),(dv 14 (2^26) 0x67b0740f7deaf5a2147dcb5a6084ab47c4f07403597240670b602b236fc60484738ec07c9be19f30e3dbcce3e20),(dv 14 (2^26) 0x961e01431e1f307897c6eee1f1a5b07cd6d61f9b66f820cace092376808f209f4ad08006836bf3ac0b4008fd3f),(dv 14 (2^26) 0x319b05e9b14572ef6d514fc4df028780153c21fa85ae8124abbf6e69f002f39d78342a800d94e02b870c1397e5f),(dv 14 (2^26) 0x7eb56c1bcaf10ee676809f826009a3cfd139d8021ab37cbbbf203c73c7c6155f8449f7fd053a601275281712720)] (sm 14 14 (2^5) 0x3324848a38e0c94512c91c51513c31c944f3c314492192cba2c30a69e3b25961cb1c53493550c1873c3143d11cb3c9092ab922c92c50c99618e1927ae29219b241573448b24445ae3850934f2cb3469e3873419a4818e68a482496490d1cd0c2c3aa6a2683516c18287640788458d) ![(sv 18 (2^28) 0x372cd29f70943dd7e93946ebadd104540f4da91a143f1ec37c6c05cdce5be71d6a58a059489572e3cff0b69abc663f32b9192941261fb6),(sv 18 (2^28) 0x248a973e6de5ed106fd2ddb87c88d4a618142695c781dbd0f51dfa9af9f315b29a658fbab915c998cfcdd3ba8c5ae1d1e45b0860cdd426),(sv 18 (2^28) 0x23838d5fb189ca1b4e2b66b94a14860b1e52754834b167952b884d2d44d217679ac4da8a7a02df07df6c766acbdecad691ef4d6aa0b86e),(sv 18 (2^28) 0x2059603361d38a96fee6fa9aed329cd630d1320e5eb32c2cec6c3d4f8ed584a9527da7d2bb4e2e886951445f630c3074e0657567203f6a),(sv 18 (2^28) 0x1cb8aad2f3009794aa4fc7bd6b8db460cd9fe7646855002f4f1e239f52514987b6d679675a5aaa7e406e59ba4f803fb2947a3d524e0ca2),(sv 18 (2^28) 0xbef8ac37c911e93f5ab48b6f6fcd429362d6243bae747c682ecb3dbcc61d93306d47800ed9c226ce0921aaf83497036a4ef937774a856),(sv 18 (2^28) 0x1dfed6efa77e5057f0703b985b025569df3c6af0b29340dd75fb9e30b1e6ed3dde474eb3fe93d2715d78402faa025c322226b2e3999452),(sv 18 (2^28) 0x3278443f375419d39377f4ab07020e895210ba9ae3e183b2325837c92ad0a46d9a14be7ffe50beb268c40a025d8148b67abc88733dc856),(sv 18 (2^28) 0x1ad8075eddd737f29eb16f801332073764d3efdbf217b76eeeab4e7d6d58f3e86629ffa6deef32a3e5bc2d4e43fa31d0235c84cfdb0aae),(sv 18 (2^28) 0x2708d6f676f0aba56c2679c3ad31cfd4869acb4018503b83b1ec87fc743d74966053cf818f0172e57f737766c4901346998946d82fbfe),(sv 18 (2^28) 0x214002bf48c105351e0f59bed887fc194fc3a8bb83c78aeef9595b7c9f55d4d9b69f3e22faf14377456665cee9cd92700adcbd4bc7e122),(sv 18 (2^28) 0xe80c363634120bb78c6dda9ab9e7c16ed1de95c690fa8f628499d3ff9d298dc9ed9657bb8b0e9186abed2cafbea46b1ef5d5cc708cd6e),(sv 18 (2^28) 0x9046feeba20f530b4dbcac97671aef4de03b8c550255109dcbc514a984d0c000a7c1c7a8e4c3a255699b89e130e28341d6fe0f2829f7e),(sv 18 (2^28) 0x15955731fca96b119d69dcb83e20738013fb74b52ebbf05b0c9101bc7d02dd88a8f9d1fca37cf8f493fa9eeec90593668b6ec46fbb33a)] (dv 14 (2^4) 0x4a6428a0a66451) (dv 14 (2^2) 0x7551755) (dv 14 (2^3) 0x12412490910)
 (.split 8 (-1) (.split 1 (-1) (.infeasible (sv 14 (2^19) 0xb7f78bb0785429d2a0e684c3c8354c2e66e06bb9349f914cb721241)) (.split 4 (-1) (.infeasible (sv 14 (2^21) 0x13375baf246e0fb58668ebf7ae0b209337c9fa75225b4582dbfde48c72c99f)) (.infeasible (sv 14 (2^19) 0xcf5fe30d2c7a07ce3ef9e0221a1edf077dbbf6d1895df6bcd17563f)))) (.split 1 0 (.split 3 0 (.split 6 (-1) (.infeasible (sv 14 (2^19) 0x16f7ca5fa39460a97b8091513e7b9c205a8240e62859e11f2ef2f161)) (.split 2 0 (.split 0 (-1) (.infeasible (sv 14 (2^11) 0x5b10a2b7b84d20923a384a7b94f9829)) (.split 12 (-1) (.infeasible (sv 14 (2^6) 0xb2293232235107)) (.split 5 (-1) (.infeasible (sv 14 (2^14) 0x29855edbdc70d2e48872d926942b7d1)) (.infeasible (sv 14 (2^7) 0x20c0b83c0949a9))))) (.split 12 (-1) (.infeasible (sv 14 (2^20) 0xee69216c37568328287851d6022345f07d3891e56fc0d1843942279adf)) (.split 5 (-1) (.infeasible (sv 14 (2^18) 0x32b04ac2c966c4aef27f494fb22df5b6e1370bffa8e4f43855f17aa121)) (.split 9 (-1) (.infeasible (sv 14 (2^15) 0x1f5c2a562a27a39d78d0bd173f301fc529415f)) (.split 13 (-1) (.infeasible (sv 14 (2^17) 0x1bebd17b490e8e0544a3ac894d3e14f3d43711f0ae5f99)) (.split 10 (-1) (.infeasible (sv 14 (2^11) 0xfd26eeb877020bfea1f36114f361)) (.split 4 (-1) (.split 8 0 (.split 6 0 (.infeasible (sv 14 (2^2) 0x38180)) (.infeasible (sv 14 (2^9) 0x1ef8e317c0af11e24849))) (.infeasible (sv 14 (2^17) 0x2f938803202ac9222b1289c28f1c8ce17133e17f1))) (.infeasible (sv 14 (2^14) 0x94f7d5fe3b88390537740b84a378981)))))))))) (.split 0 (-1) (.split 11 (-1) (.infeasible (sv 14 (2^16) 0x1473a10bb11ee8d12c20571f37a6fe5053a8b734f2e70a41)) (.infeasible (sv 14 (2^20) 0x46172480a721b2ed7a0fcf227f12e08c9a3fdf90c90146f98bc059ef21))) (.split 11 (-1) (.infeasible (sv 14 (2^15) 0x13ad8e2438449ade9809cc17298965b7afdf20d1)) (.split 6 (-1) (.infeasible (sv 14 (2^12) 0xade74f11aae049bf8f531c8994e1ff)) (.split 13 0 (.infeasible (sv 14 (2^13) 0x2e5cdf2b722a978443beab27c72bf722c5e9)) (.infeasible (sv 14 (2^17) 0x39163465b419d501d4c58c18d83b2a7acd1c75166d1447))))))) (.split 9 0 (.split 3 0 (.split 12 (-1) (.infeasible (sv 14 (2^11) 0x8492768308c64e143d2a6a46957d557)) (.split 7 0 (.infeasible (sv 14 (2^20) 0x1d90c205e01c98fbcfc11e3ba848b61c4207521ec3158f439482071360a)) (.split 6 0 (.split 2 0 (.infeasible (sv 14 (2^8) 0xe4790c51a3dd28f2)) (.split 13 (-1) (.infeasible (sv 14 (2^17) 0x1ea62999f51c3165d5e29811170231b043c0f857e1)) (.infeasible (sv 14 (2^5) 0x692912cd44d3)))) (.split 9 (-1) (.infeasible (sv 14 (2^16) 0x36b02d7414c9ea0ec44a9e0fb0513379cc3dad32c4df)) (.infeasible (sv 14 (2^11) 0x6f205f12272107fcd5413edf6)))))) (.split 5 0 (.infeasible (sv 14 (2^16) 0x106f21459039ba429e34d48bb42584344b8d09bc570f)) (.infeasible (sv 14 (2^19) 0x1981081affd500043d55579d5732d0929a6b0830fde43751c196f317)))) (.split 7 0 (.split 0 (-1) (.infeasible (sv 14 (2^16) 0xe81f3fd1f2d3e39feb6c08d402dced09c85f2f31ee1)) (.infeasible (sv 14 (2^22) 0x22c7f1e24d65364453e017d1b6a103b8009d23431ea85e35d1bcc38038a3061))) (.infeasible (sv 14 (2^23) 0xe33b3c013ea6d8f122355fb113205f16340f0770e105f7e534146130965f80fcff06a981)))))))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b18r9ok : b18r9.Valid t18 9 := by decide +kernel
def cs18 : Fin 5 → LengthCase 18 17 := ![b18r1,b18r3,b18r5,b18r7,b18r9]
theorem classify18 (n : ℕ) (h : RemData n 18) : (n : ℤ) ∈ allowed266181 := by
 apply classify_table t18 t18ok cs18 ?_ n h
 intro i
 fin_cases i
 · exact b18r1ok
 · exact b18r3ok
 · exact b18r5ok
 · exact b18r7ok
 · exact b18r9ok
end D7Digit266181

namespace D7Digit266181
def t19 : GroupTable 19 18 := {
 trees := ![(.atom 2),(.atom 3),(.atom 4),(.atom 5),(.atom 6),(.atom 7),(.atom 8),(.atom 9),(.atom 11),(.atom 12),(.atom 13),(.atom 14),(.atom 15),(.atom 16),(.atom 17),(.atom 18),(.atom 19),(.last)]
 mapping := ![0,1,2,3,4,5,6,7,17,8,9,10,11,12,13,14,15,16,17]
 reps := ![2,3,4,5,6,7,8,9,11,12,13,14,15,16,17,18,19,10]
 main := 17
 tens := 16
 coefficients := ![(10^18),(10^17),(10^16),(10^15),(10^14),(10^13),(10^12),(10^11),(10^9),(10^8),(10^7),(10^6),100000,10000,1000,100,10,10000000001]
}
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem t19ok : t19.Valid := by decide +kernel
def b19r1 : LengthCase 19 18 := .normal 14
 {base := (dv 18 (2^2) 0x88a8822a2), step := (dv 18 (2^4) 0x24428a428228242222), boundG := (dv 18 (2^5) 0x844882448928098400080), var := ![1,4,5,6,7,8,9,10,11,12,13,14,15,16],
  numConst := 1011101010101110101, numCoef := ![(10^17),(2*10^14),(10^13),(4*10^12),(10^11),(10^9),(4*10^8),(10^7),2000000,500000,40000,1000,200,20],
  rows := (sr 19 14 (2^6) 0x24a96255e8d7ab64b94ad5a89125245c8952454a922a44a91ad5ac16a14ab53a342ad82a48a142c4002a554a91552a54a952a4aa93244c89225284cb122a48b13a558b13a252a962448a92a450a122450a122224489142452895244c8952452a922a44a900004890a44a890a442888512148800883244c892224685325488922544892244489224489122444400000004890a144890a142850a1448000), right := (denseAt (2^6) 0x3a0018514488180308108000000) }
 (.full 232792560 ![(dv 14 (2^26) 0xaf96501f4db6017fe07c4db01f353c700af2e40c77568092e4ffc7730fd786b20b6a11fccb7f00fb2367cf1dfff),(dv 14 (2^26) 0x2d810624d794fb436241384d880de918073badf3282781e001dfa5743fc12afbf0a79b826433c0443fb7f5352c0),(dv 14 (2^26) 0x88f201e928bcf95e713dddaa073d5b800212d1f8b0e6fccf95df04cf400c995003841cbcc699e093427036c1580),(dv 14 (2^26) 0x358e4fc176b9f6e06180341840a2cbc81b7f2df9f9777c202d7f578780096ce3f46ab40134349f12af6fe06cf00),(dv 14 (2^27) 0xf60d9c012b470459141e022069c5ed7100521fc02991a402e9f000e91b00030b060033b25e4f960fe19d5a01166920),(dv 14 (2^26) 0x8ee7a1c1112f0c377741c6af380ed620064ea5f4397bfc72cb80fb2c9fdfbb15f98998c0fa117f424c2fc11bc00),(dv 14 (2^27) 0x15412d3a28111099814e049b34dcd6730f8181a9f18d2d7e3f6b280a749efa07ce9f4110540374447c0bbacf86eb4a0),(dv 14 (2^26) 0xd35ea0ed9b30d5c1a3c25de3767abb0283d5e0a0b9f00d5b88019ef6021ede6001d13c10fe5a05addb8262a09f),(dv 14 (2^26) 0x71456c219b15f7e86efcb93bff0d2a2807fa9df2397b81f2a33f2a8c2ff5142a05bb7c3d5f70c09648f80b127df),(dv 14 (2^26) 0x1ca367cbdfcdf9c3a0fd1e89708c9c67c7650200b4550012493f413fbffba01a0a6615c070435f1eb4c809df1bf),(dv 14 (2^27) 0x1ed993b982e901d86520774b41c7dc440008c31f0e0a7400f3cc7c165defc04e57f23b5fe00bbcffc25ea9001ad880),(dv 14 (2^26) 0xfeb301c2033706de69c0480eb7032bdfc32bdff4931582a4157f73a640376b89f0d1e98178409f3ff40801db8c0),(dv 14 (2^26) 0x97b1160cdafef43ec3406ac1386f99b0302b5e02e14401cc405f3e2c9025d42df21b893c537c7f5a04100390580),(dv 14 (2^26) 0xf6cca2928b303b0ca3ddd2d083ee21fc08c3201c14e7c3cf3200b2ef80ef88a0476bfbc2ef40012f547c1ad87f)] (dm 14 14 (2^4) 0x1a0a125302544240200c5500030050020165201300465303151586002231340704a534224125373412875222844424282114a5160208114211164112931343200203861017660440a1134843123033063030310600240160204a0602032241343934) ![(sv 19 (2^28) 0x24f09546879c31d9479fac9452f346597f46ec0979139765eba9c5de78cd8503d6530649eca4e69e490d79ae37f58891bb1d6a6),(sv 19 (2^28) 0xa2acfd6e3445ad55e49f5c08d6e6eb43dbee1f7e469bf681698bff2314ee6a88a301b3f2c55f3fa59b84452b91c3972631fe96),(sv 19 (2^28) 0x1405a272af3fc791fcecb4b6e1a7b73b200af4c419ddd1d5638e0e7b9f6133f50668d7cf1b2b0ce16edc263a23b6ead32ae0942),(sv 19 (2^28) 0xdb4b3c25bba7b7698cf0ca6eaf43c976530286573034b9bf08c8a8997ed247b0a94b2f9be63e64fdc85b70f8d542fd001e7f6e),(sv 19 (2^28) 0x33df11263f45ecb4d7fd3cb9bd2c0dab7973b5742c8b5c15525b32b30b524443765996866e78a88d53f2c4c2e07987314d26776),(sv 19 (2^28) 0x2bd45acf89fd4573c2b7f08a58618e68919e2b867851432907c81a176ac964a652cb16345afb4f3cf6d7a9ef47e4b0b15893f6e),(sv 19 (2^28) 0x360f1c3784c079569ff8dbbc11e8ecc2ca3ebad5e8e54dbe9e39f02bc9c112f48a3a7fb4a90db359d7fe9a8671cdf0934c9cd0a),(sv 19 (2^28) 0x1805c89b6e24ea5d0d1b7fe860e9ae816d23ee2cf35dccac252ba10015569cc4621cfc490ab22b436e26cdb207ae44b30bbb29a),(sv 19 (2^28) 0x6c451bee3fdd71ae7cf92ac63267e6911dcb244d215041ffaf9115ecf51de6912da684e2ea520196dc507da4ef33dd0d3b2cfe),(sv 19 (2^28) 0x2fa5151f06e007134ec478bf3ca866d6e094e8a84613910958abbef9d2da4481aa8ba8e9180de680ebac49e372f20f32f4f5072),(sv 19 (2^28) 0x2b2651f2a5242a39afb4d8c1d589ce572b573b16723f3f53c3792b883a592cdd961817ddec82fbc960ff319725342111e3e220e),(sv 19 (2^28) 0xdc3bb67424a0b3dc18815ca6ef854eed81e6a9e433fb397b9ba1c4aeeef606bf22c7370e858ccd3c0059d5375386412f7c52f2),(sv 19 (2^28) 0x30b2f6de21ed0ad8bde88dd2aed537023575bb693a75845263cb3eedaad7a8829e248f3bf98e619d489c56be45afdb90c207dd2),(sv 19 (2^28) 0x13d28c9339e6e1face67d1aca277163b31f0e9bac8b595d9b6ac4c7bd9c41f5e06a53eb779f68fdd4fb48b9e8e53b1100ccbbfe)] (dv 14 (2^4) 0x802108a0422462) (dv 14 (2^2) 0x357d537) (dv 14 (2^3) 0x10492520494)
 (.split 0 (-1) (.split 7 (-1) (.split 12 (-1) (.split 9 (-1) (.infeasible (sv 14 (2^15) 0xba0d045f1b12df28e198aa54bd5b825a44d0e0889)) (.split 10 (-1) (.infeasible (sv 14 (2^11) 0x152cb21a3a8106115100aa05e76e)) (.infeasible (sv 14 (2^19) 0x4965d013eed79744e55053596401ca98596729a31297e7234cf)))) (.split 2 (-1) (.split 4 (-1) (.infeasible (sv 14 (2^15) 0x2ebb5bd39eb92f4b14f1889fa315ca059)) (.infeasible (sv 14 (2^15) 0x9256cf2a07ca5897b1d7492d9797513dee8b4b09))) (.split 4 (-1) (.split 11 0 (.infeasible (sv 14 (2^10) 0x1351a32dab6e4c855095c)) (.split 1 0 (.infeasible (sv 14 (2^3) 0x5169285)) (.infeasible (sv 14 (2^13) 0x1cfab50845b8c7888491dd48ff6c5ece7)))) (.infeasible (sv 14 (2^4) 0x9320916))))) (.split 6 (-1) (.infeasible (sv 14 (2^17) 0x33ddb0f80b1936a753881a90e104286ac075b3a9ac49cd)) (.split 13 0 (.split 3 0 (.infeasible (sv 14 (2^20) 0xe75431e191213cf4c6a3a31f7304883c99cee729755641781c28ddb5462f161)) (.infeasible (sv 14 (2^19) 0x9c6f55dc849febb9d84e175ae0c8273fc77058cf619df16d713161f08ed7))) (.infeasible (sv 14 (2^16) 0x8d7bab473f6bd94d23ac89199c2b4e46bf262e8071f))))) (.split 1 0 (.split 3 0 (.split 8 0 (.split 6 (-1) (.infeasible (sv 14 (2^11) 0x796aa36b3186dbe01484526610a1)) (.split 13 0 (.split 0 0 (.split 8 (-1) (.infeasible (sv 14 (2^12) 0xe5a0516062b3f353ac3ce593e3806e741)) (.infeasible (sv 14 (2^11) 0x7b35275d1930bf8d4859e54f231))) (.infeasible (sv 14 (2^10) 0x719956678e394f0f9032f0594bc1))) (.infeasible (sv 14 (2^16) 0x31e3ec672df0cabae05225cb72193c42c68173d1c623a69)))) (.infeasible (sv 14 (2^18) 0x1390619ad2e09a5c63ba865155dc1036f68af7fad70e))) (.split 6 0 (.split 13 0 (.infeasible (sv 14 (2^18) 0x9f23922b923de5946be466e4116443b638253e9a68948b52)) (.infeasible (sv 14 (2^17) 0x729b91ffcaf49933de492095f9202288c3373f5a4360150a64983f))) (.split 5 0 (.split 10 (-1) (.infeasible (sv 14 (2^16) 0x52e951b38dfca069d0ba5d2f4b3a92820150f0a22c7)) (.split 13 0 (.infeasible (sv 14 (2^13) 0xc771f7f3b0fe6e852807d8ecad27a)) (.infeasible (sv 14 (2^16) 0x3963c0a72cbad1062025922e08b7bc27de8440202d7)))) (.split 11 (-1) (.infeasible (sv 14 (2^16) 0x92730c4ddc61e78f1b69ac9e8c219365e1c09e42809)) (.split 9 (-1) (.split 6 1 (.infeasible (sv 14 (2^14) 0x275e075b834e1024143d37e5f6e870493d9)) (.infeasible (sv 14 (2^14) 0x19d5d337a2ed395e2884b0bc280735c4))) (.split 13 0 (.infeasible (sv 14 (2^16) 0x18463b3a643ae33f10e7dc20f9b9a8558c282d1)) (.infeasible (sv 14 (2^13) 0x328b58ba5bb37244e1348449906a88622)))))))) (.split 0 0 (.split 6 0 (.infeasible (sv 14 (2^18) 0x82ebeaa092fd832ebae45a84f6c0409f76e29dcbb93d26d7)) (.split 5 0 (.infeasible (sv 14 (2^20) 0xf4cadb05f99ee322994109107a4332400029c5293c3efffb0d2f)) (.split 7 (-2) (.infeasible (sv 14 (2^20) 0xe5906172738a7ac6d666a53d6d01030473e9293b7d429c09ae0b4)) (.split 11 (-1) (.split 9 0 (.infeasible (sv 14 (2^3) 0x160c70b7)) (.infeasible (sv 14 (2^11) 0x59964805e2a299b0498c75e7))) (.split 8 (-1) (.split 3 0 (.infeasible (sv 14 (2^16) 0xd7ea1f40e4962731f120b8fdbc76c925bb9607ccc4e)) (.infeasible (sv 14 (2^14) 0x39cb9f9313914e1024014430163047))) (.split 9 0 (.infeasible (sv 14 (2^9) 0x524068f63c8f10a8c6f)) (.infeasible (sv 14 (2^17) 0x96789ba324718e99690f4dc2718bfbd36d1bea54614cbc9ae7)))))))) (.split 8 0 (.split 3 0 (.split 11 (-1) (.split 5 0 (.infeasible (sv 14 (2^15) 0xa7ab0497c2a04695cbace3d7719456a977889745f)) (.infeasible (sv 14 (2^16) 0x26b713af9bf8ce3f2479f267fef94236f580e3c9df29611))) (.split 5 0 (.split 9 (-1) (.infeasible (sv 14 (2^16) 0x1868e311d4fa52a163855a474a9fa0eddcbca232060f)) (.infeasible (sv 14 (2^14) 0x2cd454c8d37a34f14245bca52dcc848a0f))) (.split 8 (-1) (.split 10 0 (.infeasible (sv 14 (2^14) 0x50dbd5fb205eea9d94357022d1ac082)) (.infeasible (sv 14 (2^16) 0x113531ffda2e9484be05e71e5f85a6450bb2089200f8))) (.infeasible (sv 14 (2^15) 0x7ebc6fb4515ccc2c2976fee46ebc0f5c5a71))))) (.infeasible (sv 14 (2^19) 0x337eb931a5c7172f0d5fd3a8e44c9720a1370c87d2547105749c45e7))) (.infeasible (sv 14 (2^13) 0x1a863453a1bbd52d1e47c7a53a51dc9a7)))))))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b19r1ok : b19r1.Valid t19 1 := by decide +kernel
def b19r3 : LengthCase 19 18 := .normal 14
 {base := (sv 18 (2^3) 0x695baad34bba5), step := (dv 18 (2^4) 0x24428a428228242222), boundG := (dv 18 (2^5) 0x844842448528098400080), var := ![1,4,5,6,7,8,9,10,11,12,13,14,15,16],
  numConst := 1033103030301330103, numCoef := ![(10^17),(2*10^14),(10^13),(4*10^12),(10^11),(10^9),(4*10^8),(10^7),2000000,500000,40000,1000,200,20],
  rows := (sr 19 14 (2^6) 0x24a96255e8d7ab64b94ad5a89125245c8952454a922a44a91ad5ac16a14ab53a342ad82a48a142c4002a554a91552a54a952a4aa93244c89225284cb122a48b13a558b13a252a962448a92a450a122450a122224489142452895244c8952452a922a44a900004890a44a890a442888512148800883244c892224685325488922544892244489224489122444400000004890a144890a142850a1448000), right := (denseAt (2^5) 0x2c096158241808210000080) }
 (.full 232792560 ![(dv 14 (2^26) 0xaf96501f4db6017fe07c4db01f353c700af2e40c77568092e4ffc7730fd786b20b6a11fccb7f00fb2367cf1dfff),(dv 14 (2^26) 0x2d810624d794fb436241384d880de918073badf3282781e001dfa5743fc12afbf0a79b826433c0443fb7f5352c0),(dv 14 (2^26) 0x88f201e928bcf95e713dddaa073d5b800212d1f8b0e6fccf95df04cf400c995003841cbcc699e093427036c1580),(dv 14 (2^26) 0x358e4fc176b9f6e06180341840a2cbc81b7f2df9f9777c202d7f578780096ce3f46ab40134349f12af6fe06cf00),(dv 14 (2^27) 0xf60d9c012b470459141e022069c5ed7100521fc02991a402e9f000e91b00030b060033b25e4f960fe19d5a01166920),(dv 14 (2^26) 0x8ee7a1c1112f0c377741c6af380ed620064ea5f4397bfc72cb80fb2c9fdfbb15f98998c0fa117f424c2fc11bc00),(dv 14 (2^27) 0x15412d3a28111099814e049b34dcd6730f8181a9f18d2d7e3f6b280a749efa07ce9f4110540374447c0bbacf86eb4a0),(dv 14 (2^26) 0xd35ea0ed9b30d5c1a3c25de3767abb0283d5e0a0b9f00d5b88019ef6021ede6001d13c10fe5a05addb8262a09f),(dv 14 (2^26) 0x71456c219b15f7e86efcb93bff0d2a2807fa9df2397b81f2a33f2a8c2ff5142a05bb7c3d5f70c09648f80b127df),(dv 14 (2^26) 0x1ca367cbdfcdf9c3a0fd1e89708c9c67c7650200b4550012493f413fbffba01a0a6615c070435f1eb4c809df1bf),(dv 14 (2^27) 0x1ed993b982e901d86520774b41c7dc440008c31f0e0a7400f3cc7c165defc04e57f23b5fe00bbcffc25ea9001ad880),(dv 14 (2^26) 0xfeb301c2033706de69c0480eb7032bdfc32bdff4931582a4157f73a640376b89f0d1e98178409f3ff40801db8c0),(dv 14 (2^26) 0x97b1160cdafef43ec3406ac1386f99b0302b5e02e14401cc405f3e2c9025d42df21b893c537c7f5a04100390580),(dv 14 (2^26) 0xf6cca2928b303b0ca3ddd2d083ee21fc08c3201c14e7c3cf3200b2ef80ef88a0476bfbc2ef40012f547c1ad87f)] (dm 14 14 (2^4) 0x1a0a125302544240200c5500030050020165201300465303151586002231340704a534224125373412875222844424282114a5160208114211164112931343200203861017660440a1134843123033063030310600240160204a0602032241343934) ![(sv 19 (2^28) 0x24f09546879c31d9479fac9452f346597f46ec0979139765eba9c5de78cd8503d6530649eca4e69e490d79ae37f58891bb1d6a6),(sv 19 (2^28) 0xa2acfd6e3445ad55e49f5c08d6e6eb43dbee1f7e469bf681698bff2314ee6a88a301b3f2c55f3fa59b84452b91c3972631fe96),(sv 19 (2^28) 0x1405a272af3fc791fcecb4b6e1a7b73b200af4c419ddd1d5638e0e7b9f6133f50668d7cf1b2b0ce16edc263a23b6ead32ae0942),(sv 19 (2^28) 0xdb4b3c25bba7b7698cf0ca6eaf43c976530286573034b9bf08c8a8997ed247b0a94b2f9be63e64fdc85b70f8d542fd001e7f6e),(sv 19 (2^28) 0x33df11263f45ecb4d7fd3cb9bd2c0dab7973b5742c8b5c15525b32b30b524443765996866e78a88d53f2c4c2e07987314d26776),(sv 19 (2^28) 0x2bd45acf89fd4573c2b7f08a58618e68919e2b867851432907c81a176ac964a652cb16345afb4f3cf6d7a9ef47e4b0b15893f6e),(sv 19 (2^28) 0x360f1c3784c079569ff8dbbc11e8ecc2ca3ebad5e8e54dbe9e39f02bc9c112f48a3a7fb4a90db359d7fe9a8671cdf0934c9cd0a),(sv 19 (2^28) 0x1805c89b6e24ea5d0d1b7fe860e9ae816d23ee2cf35dccac252ba10015569cc4621cfc490ab22b436e26cdb207ae44b30bbb29a),(sv 19 (2^28) 0x6c451bee3fdd71ae7cf92ac63267e6911dcb244d215041ffaf9115ecf51de6912da684e2ea520196dc507da4ef33dd0d3b2cfe),(sv 19 (2^28) 0x2fa5151f06e007134ec478bf3ca866d6e094e8a84613910958abbef9d2da4481aa8ba8e9180de680ebac49e372f20f32f4f5072),(sv 19 (2^28) 0x2b2651f2a5242a39afb4d8c1d589ce572b573b16723f3f53c3792b883a592cdd961817ddec82fbc960ff319725342111e3e220e),(sv 19 (2^28) 0xdc3bb67424a0b3dc18815ca6ef854eed81e6a9e433fb397b9ba1c4aeeef606bf22c7370e858ccd3c0059d5375386412f7c52f2),(sv 19 (2^28) 0x30b2f6de21ed0ad8bde88dd2aed537023575bb693a75845263cb3eedaad7a8829e248f3bf98e619d489c56be45afdb90c207dd2),(sv 19 (2^28) 0x13d28c9339e6e1face67d1aca277163b31f0e9bac8b595d9b6ac4c7bd9c41f5e06a53eb779f68fdd4fb48b9e8e53b1100ccbbfe)] (dv 14 (2^4) 0x82c10aa6862886) (dv 14 (2^2) 0x355755d) (dv 14 (2^3) 0x8924a0494)
 (.split 9 (-1) (.split 2 (-1) (.split 3 0 (.infeasible (sv 14 (2^15) 0x7f1d43346dbc3e8e14de742981e537cf0057058f)) (.infeasible (sv 14 (2^13) 0x3fb972b817816ba51e57081fa0248cfe))) (.split 10 0 (.infeasible (sv 14 (2^12) 0x5760ee186d37e365e94a66c0ca113)) (.infeasible (sv 14 (2^12) 0xb5a59d5d1e12a56d12f3853d1ce8d7)))) (.split 3 0 (.split 8 0 (.split 7 (-1) (.infeasible (sv 14 (2^15) 0x38b60e8dc48c895483424a3242dc2102210a7)) (.split 2 (-1) (.split 5 (-1) (.infeasible (sv 14 (2^9) 0x3ee4ea05045138d75b8345b9)) (.split 10 (-1) (.infeasible (sv 14 (2^3) 0x48030)) (.split 3 (-1) (.infeasible (sv 14 (2^17) 0x2aadc06a7db88d44f0e1a1f1fcdcea311da762d666200d)) (.split 11 0 (.infeasible (sv 14 (2^15) 0xa1e6131f44ad9cbf053f236b8c8fe0c1919d9)) (.split 4 (-1) (.infeasible (sv 14 (2^7) 0x244a6570b168d68561)) (.infeasible (sv 14 (2^10) 0x5eaa361dc5fe75473c11))))))) (.split 11 0 (.split 6 (-1) (.infeasible (sv 14 (2^13) 0x1019e9726e4a83b1878fbe827c628ac6e77445cf)) (.infeasible (sv 14 (2^15) 0x40ceacd7c0b7be1fcfea53d661f1e1307))) (.split 5 (-1) (.infeasible (sv 14 (2^17) 0x2cb354fd125365821be3b8d9320a641387283195ec)) (.split 1 (-1) (.split 6 (-1) (.infeasible (sv 14 (2^10) 0x41c696c21556b82a40310ae)) (.infeasible (sv 14 (2^17) 0x60b748c314e7712b5bc6c9b8c4a927ddcc06145dcd0c85))) (.split 4 (-1) (.infeasible (sv 14 (2^12) 0x391a00e231733a45e90d1805c)) (.infeasible (sv 14 (2^12) 0x25d371c0b5533af442bd2e1f8cb)))))))) (.split 6 (-1) (.infeasible (sv 14 (2^23) 0x7d17afcceda51cf4c2b32a2e1412425faf2e72ae021c15e22c6a830f69a73d6c2f06d1d9)) (.infeasible (sv 14 (2^17) 0x365ca3aeea3bc9e292439e931295c885e903091b4c2c388ccc62e1)))) (.split 2 (-1) (.infeasible (sv 14 (2^20) 0x96c994cd27895374b3cfe3fd5100267c1808e85f259ce4e46bd8225991)) (.split 10 (-1) (.infeasible (sv 14 (2^3) 0x48030)) (.infeasible (sv 14 (2^18) 0xe23e8615f4f12b8fcd92bb921fb84c104e7c024761f9426f)))))))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b19r3ok : b19r3.Valid t19 3 := by decide +kernel
def b19r5 : LengthCase 19 18 := .normal 14
 {base := (sv 18 (2^4) 0x2a28a28a145145), step := (dv 18 (2^4) 0x24428a428228242222), boundG := (dv 18 (2^5) 0x844882448928098400080), var := ![1,4,5,6,7,8,9,10,11,12,13,14,15,16],
  numConst := 1010101050101010105, numCoef := ![(10^17),(2*10^14),(10^13),(4*10^12),(10^11),(10^9),(4*10^8),(10^7),2000000,500000,40000,1000,200,20],
  rows := (sr 19 14 (2^6) 0x24a96255e8d7ab64b94ad5a89125245c8952454a922a44a91ad5ac16a14ab53a342ad82a48a142c4002a554a91552a54a952a4aa93244c89225284cb122a48b13a558b13a252a962448a92a450a122450a122224489142452895244c8952452a922a44a900004890a44a890a442888512148800883244c892224685325488922544892244489224489122444400000004890a144890a142850a1448000), right := (denseAt (2^6) 0x814310010488200000008000000) }
 (.full 232792560 ![(dv 14 (2^26) 0xaf96501f4db6017fe07c4db01f353c700af2e40c77568092e4ffc7730fd786b20b6a11fccb7f00fb2367cf1dfff),(dv 14 (2^26) 0x2d810624d794fb436241384d880de918073badf3282781e001dfa5743fc12afbf0a79b826433c0443fb7f5352c0),(dv 14 (2^26) 0x88f201e928bcf95e713dddaa073d5b800212d1f8b0e6fccf95df04cf400c995003841cbcc699e093427036c1580),(dv 14 (2^26) 0x358e4fc176b9f6e06180341840a2cbc81b7f2df9f9777c202d7f578780096ce3f46ab40134349f12af6fe06cf00),(dv 14 (2^27) 0xf60d9c012b470459141e022069c5ed7100521fc02991a402e9f000e91b00030b060033b25e4f960fe19d5a01166920),(dv 14 (2^26) 0x8ee7a1c1112f0c377741c6af380ed620064ea5f4397bfc72cb80fb2c9fdfbb15f98998c0fa117f424c2fc11bc00),(dv 14 (2^27) 0x15412d3a28111099814e049b34dcd6730f8181a9f18d2d7e3f6b280a749efa07ce9f4110540374447c0bbacf86eb4a0),(dv 14 (2^26) 0xd35ea0ed9b30d5c1a3c25de3767abb0283d5e0a0b9f00d5b88019ef6021ede6001d13c10fe5a05addb8262a09f),(dv 14 (2^26) 0x71456c219b15f7e86efcb93bff0d2a2807fa9df2397b81f2a33f2a8c2ff5142a05bb7c3d5f70c09648f80b127df),(dv 14 (2^26) 0x1ca367cbdfcdf9c3a0fd1e89708c9c67c7650200b4550012493f413fbffba01a0a6615c070435f1eb4c809df1bf),(dv 14 (2^27) 0x1ed993b982e901d86520774b41c7dc440008c31f0e0a7400f3cc7c165defc04e57f23b5fe00bbcffc25ea9001ad880),(dv 14 (2^26) 0xfeb301c2033706de69c0480eb7032bdfc32bdff4931582a4157f73a640376b89f0d1e98178409f3ff40801db8c0),(dv 14 (2^26) 0x97b1160cdafef43ec3406ac1386f99b0302b5e02e14401cc405f3e2c9025d42df21b893c537c7f5a04100390580),(dv 14 (2^26) 0xf6cca2928b303b0ca3ddd2d083ee21fc08c3201c14e7c3cf3200b2ef80ef88a0476bfbc2ef40012f547c1ad87f)] (dm 14 14 (2^4) 0x1a0a125302544240200c5500030050020165201300465303151586002231340704a534224125373412875222844424282114a5160208114211164112931343200203861017660440a1134843123033063030310600240160204a0602032241343934) ![(sv 19 (2^28) 0x24f09546879c31d9479fac9452f346597f46ec0979139765eba9c5de78cd8503d6530649eca4e69e490d79ae37f58891bb1d6a6),(sv 19 (2^28) 0xa2acfd6e3445ad55e49f5c08d6e6eb43dbee1f7e469bf681698bff2314ee6a88a301b3f2c55f3fa59b84452b91c3972631fe96),(sv 19 (2^28) 0x1405a272af3fc791fcecb4b6e1a7b73b200af4c419ddd1d5638e0e7b9f6133f50668d7cf1b2b0ce16edc263a23b6ead32ae0942),(sv 19 (2^28) 0xdb4b3c25bba7b7698cf0ca6eaf43c976530286573034b9bf08c8a8997ed247b0a94b2f9be63e64fdc85b70f8d542fd001e7f6e),(sv 19 (2^28) 0x33df11263f45ecb4d7fd3cb9bd2c0dab7973b5742c8b5c15525b32b30b524443765996866e78a88d53f2c4c2e07987314d26776),(sv 19 (2^28) 0x2bd45acf89fd4573c2b7f08a58618e68919e2b867851432907c81a176ac964a652cb16345afb4f3cf6d7a9ef47e4b0b15893f6e),(sv 19 (2^28) 0x360f1c3784c079569ff8dbbc11e8ecc2ca3ebad5e8e54dbe9e39f02bc9c112f48a3a7fb4a90db359d7fe9a8671cdf0934c9cd0a),(sv 19 (2^28) 0x1805c89b6e24ea5d0d1b7fe860e9ae816d23ee2cf35dccac252ba10015569cc4621cfc490ab22b436e26cdb207ae44b30bbb29a),(sv 19 (2^28) 0x6c451bee3fdd71ae7cf92ac63267e6911dcb244d215041ffaf9115ecf51de6912da684e2ea520196dc507da4ef33dd0d3b2cfe),(sv 19 (2^28) 0x2fa5151f06e007134ec478bf3ca866d6e094e8a84613910958abbef9d2da4481aa8ba8e9180de680ebac49e372f20f32f4f5072),(sv 19 (2^28) 0x2b2651f2a5242a39afb4d8c1d589ce572b573b16723f3f53c3792b883a592cdd961817ddec82fbc960ff319725342111e3e220e),(sv 19 (2^28) 0xdc3bb67424a0b3dc18815ca6ef854eed81e6a9e433fb397b9ba1c4aeeef606bf22c7370e858ccd3c0059d5375386412f7c52f2),(sv 19 (2^28) 0x30b2f6de21ed0ad8bde88dd2aed537023575bb693a75845263cb3eedaad7a8829e248f3bf98e619d489c56be45afdb90c207dd2),(sv 19 (2^28) 0x13d28c9339e6e1face67d1aca277163b31f0e9bac8b595d9b6ac4c7bd9c41f5e06a53eb779f68fdd4fb48b9e8e53b1100ccbbfe)] ![2,5,5,0,5,4,1,3,2,1,4,2,2,2] (dv 14 (2^2) 0x547d775) (dv 14 (2^3) 0x2892520414)
 (.split 13 (-1) (.split 11 1 (.infeasible (sv 14 (2^15) 0x5fa49151aece97a1845bc02d432d4743e0f921ad6)) (.infeasible (sv 14 (2^18) 0x27d3b2c4a468039c32d1101e015bc60778dba10e40b89e411473e))) (.split 12 (-1) (.split 5 0 (.split 0 0 (.split 8 (-1) (.infeasible (sv 14 (2^18) 0xe5baa428395af939f02492e4e07b70fca7795d62ec4699c487267)) (.infeasible (sv 14 (2^11) 0x9326129dcfd480c3ccb23fbcf969))) (.split 3 (-1) (.split 9 0 (.infeasible (sv 14 (2^14) 0x1387cd92973296d52c26842cb41a9fecd949b41)) (.infeasible (sv 14 (2^13) 0x49a9604d70864705bd5c1aad6189c811))) (.split 11 (-1) (.infeasible (sv 14 (2^14) 0x617557eefb44649c33d6173d19c910f)) (.split 1 (-1) (.infeasible (sv 14 (2^9) 0x1b5eb79d2a30cb58aa96e5a)) (.infeasible (sv 14 (2^11) 0x23752fc55acf10c7e4829493bf)))))) (.split 1 0 (.split 8 (-1) (.split 0 0 (.infeasible (sv 14 (2^14) 0xf0021c70db8187c30b9c502e3f38c610a0f)) (.infeasible (sv 14 (2^17) 0x514b693bf0d2a674d09cef2739bca2c1076e1ad4043f39))) (.infeasible (sv 14 (2^14) 0xbb60bbf83aea4918e3a1bd61e05c7da9a1))) (.split 3 0 (.infeasible (sv 14 (2^15) 0xcf6be1fad08e6025ae2494f99def46398f5775096fff)) (.infeasible (sv 14 (2^13) 0x706ee30c8895a05ae91a074ad489f3c660cf))))) (.split 6 (-1) (.infeasible (sv 14 (2^16) 0x1ca26d41c9dc0da8de233399be458ae43b09073c0df22a91)) (.split 1 (-1) (.split 5 (-1) (.split 7 0 (.infeasible (sv 14 (2^10) 0xf593e4dc82c72393288f88f)) (.infeasible (sv 14 (2^12) 0x2739ff00335bf491957cd961716bf1))) (.split 4 (-1) (.infeasible (sv 14 (2^17) 0x65b8c2dae3114cc0b9241dd29d502d462fd3408b182e55cf19)) (.split 3 0 (.split 9 (-1) (.infeasible (sv 14 (2^14) 0xa01910fc267855726b7229e9609538e)) (.split 0 0 (.infeasible (sv 14 (2^13) 0x34e4ccb036480f111e2f56b28c83e)) (.infeasible (sv 14 (2^9) 0x133aa22988f22e0aacc9f9)))) (.infeasible (sv 14 (2^14) 0x1871a893611f4ebe5ac41f7c16f67bf7773f55b))))) (.split 6 0 (.split 0 0 (.infeasible (sv 14 (2^10) 0x4967130c22a2e842a30dcc3de7)) (.split 11 (-1) (.infeasible (sv 14 (2^18) 0xe79d613277bc9d70ceb72db121312a4e59c156f8187f)) (.split 4 (-1) (.infeasible (sv 14 (2^16) 0x2bf8d318c43ce4a0f5a2048b4ab07dea1522029)) (.split 9 (-1) (.infeasible (sv 14 (2^14) 0x1d5ded274d1b0235221e31629a872f23)) (.split 7 0 (.infeasible (sv 14 (2^5) 0x17979a3a1a6f7)) (.infeasible (sv 14 (2^10) 0x5ac50722f4783ee4afb7987))))))) (.split 3 0 (.split 7 (-1) (.infeasible (sv 14 (2^13) 0x1f4da672b5f13483a108e47c9271a16f9022)) (.infeasible (sv 14 (2^12) 0x180f31dcc427f7092c2d7276850c2d6285))) (.split 10 0 (.infeasible (sv 14 (2^14) 0x136848f328c59423f447c2c5d08640ba2f)) (.infeasible (sv 14 (2^12) 0x16b33f260c3422b92ac82440432507))))))))))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b19r5ok : b19r5.Valid t19 5 := by decide +kernel
def b19r7 : LengthCase 19 18 := .normal 14
 {base := (sv 18 (2^4) 0x3a29a929a3454b45), step := (dv 18 (2^4) 0x24428a428228242222), boundG := (dv 18 (2^5) 0x844842448528098400080), var := ![1,4,5,6,7,8,9,10,11,12,13,14,15,16],
  numConst := 1032103070301230107, numCoef := ![(10^17),(2*10^14),(10^13),(4*10^12),(10^11),(10^9),(4*10^8),(10^7),2000000,500000,40000,1000,200,20],
  rows := (sr 19 14 (2^6) 0x24a96255e8d7ab64b94ad5a89125245c8952454a922a44a91ad5ac16a14ab53a342ad82a48a142c4002a554a91552a54a952a4aa93244c89225284cb122a48b13a558b13a252a962448a92a450a122450a122224489142452895244c8952452a922a44a900004890a44a890a442888512148800883244c892224685325488922544892244489224489122444400000004890a144890a142850a1448000), right := (denseAt (2^5) 0x58f4294241c02008000080) }
 (.full 232792560 ![(dv 14 (2^26) 0xaf96501f4db6017fe07c4db01f353c700af2e40c77568092e4ffc7730fd786b20b6a11fccb7f00fb2367cf1dfff),(dv 14 (2^26) 0x2d810624d794fb436241384d880de918073badf3282781e001dfa5743fc12afbf0a79b826433c0443fb7f5352c0),(dv 14 (2^26) 0x88f201e928bcf95e713dddaa073d5b800212d1f8b0e6fccf95df04cf400c995003841cbcc699e093427036c1580),(dv 14 (2^26) 0x358e4fc176b9f6e06180341840a2cbc81b7f2df9f9777c202d7f578780096ce3f46ab40134349f12af6fe06cf00),(dv 14 (2^27) 0xf60d9c012b470459141e022069c5ed7100521fc02991a402e9f000e91b00030b060033b25e4f960fe19d5a01166920),(dv 14 (2^26) 0x8ee7a1c1112f0c377741c6af380ed620064ea5f4397bfc72cb80fb2c9fdfbb15f98998c0fa117f424c2fc11bc00),(dv 14 (2^27) 0x15412d3a28111099814e049b34dcd6730f8181a9f18d2d7e3f6b280a749efa07ce9f4110540374447c0bbacf86eb4a0),(dv 14 (2^26) 0xd35ea0ed9b30d5c1a3c25de3767abb0283d5e0a0b9f00d5b88019ef6021ede6001d13c10fe5a05addb8262a09f),(dv 14 (2^26) 0x71456c219b15f7e86efcb93bff0d2a2807fa9df2397b81f2a33f2a8c2ff5142a05bb7c3d5f70c09648f80b127df),(dv 14 (2^26) 0x1ca367cbdfcdf9c3a0fd1e89708c9c67c7650200b4550012493f413fbffba01a0a6615c070435f1eb4c809df1bf),(dv 14 (2^27) 0x1ed993b982e901d86520774b41c7dc440008c31f0e0a7400f3cc7c165defc04e57f23b5fe00bbcffc25ea9001ad880),(dv 14 (2^26) 0xfeb301c2033706de69c0480eb7032bdfc32bdff4931582a4157f73a640376b89f0d1e98178409f3ff40801db8c0),(dv 14 (2^26) 0x97b1160cdafef43ec3406ac1386f99b0302b5e02e14401cc405f3e2c9025d42df21b893c537c7f5a04100390580),(dv 14 (2^26) 0xf6cca2928b303b0ca3ddd2d083ee21fc08c3201c14e7c3cf3200b2ef80ef88a0476bfbc2ef40012f547c1ad87f)] (dm 14 14 (2^4) 0x1a0a125302544240200c5500030050020165201300465303151586002231340704a534224125373412875222844424282114a5160208114211164112931343200203861017660440a1134843123033063030310600240160204a0602032241343934) ![(sv 19 (2^28) 0x24f09546879c31d9479fac9452f346597f46ec0979139765eba9c5de78cd8503d6530649eca4e69e490d79ae37f58891bb1d6a6),(sv 19 (2^28) 0xa2acfd6e3445ad55e49f5c08d6e6eb43dbee1f7e469bf681698bff2314ee6a88a301b3f2c55f3fa59b84452b91c3972631fe96),(sv 19 (2^28) 0x1405a272af3fc791fcecb4b6e1a7b73b200af4c419ddd1d5638e0e7b9f6133f50668d7cf1b2b0ce16edc263a23b6ead32ae0942),(sv 19 (2^28) 0xdb4b3c25bba7b7698cf0ca6eaf43c976530286573034b9bf08c8a8997ed247b0a94b2f9be63e64fdc85b70f8d542fd001e7f6e),(sv 19 (2^28) 0x33df11263f45ecb4d7fd3cb9bd2c0dab7973b5742c8b5c15525b32b30b524443765996866e78a88d53f2c4c2e07987314d26776),(sv 19 (2^28) 0x2bd45acf89fd4573c2b7f08a58618e68919e2b867851432907c81a176ac964a652cb16345afb4f3cf6d7a9ef47e4b0b15893f6e),(sv 19 (2^28) 0x360f1c3784c079569ff8dbbc11e8ecc2ca3ebad5e8e54dbe9e39f02bc9c112f48a3a7fb4a90db359d7fe9a8671cdf0934c9cd0a),(sv 19 (2^28) 0x1805c89b6e24ea5d0d1b7fe860e9ae816d23ee2cf35dccac252ba10015569cc4621cfc490ab22b436e26cdb207ae44b30bbb29a),(sv 19 (2^28) 0x6c451bee3fdd71ae7cf92ac63267e6911dcb244d215041ffaf9115ecf51de6912da684e2ea520196dc507da4ef33dd0d3b2cfe),(sv 19 (2^28) 0x2fa5151f06e007134ec478bf3ca866d6e094e8a84613910958abbef9d2da4481aa8ba8e9180de680ebac49e372f20f32f4f5072),(sv 19 (2^28) 0x2b2651f2a5242a39afb4d8c1d589ce572b573b16723f3f53c3792b883a592cdd961817ddec82fbc960ff319725342111e3e220e),(sv 19 (2^28) 0xdc3bb67424a0b3dc18815ca6ef854eed81e6a9e433fb397b9ba1c4aeeef606bf22c7370e858ccd3c0059d5375386412f7c52f2),(sv 19 (2^28) 0x30b2f6de21ed0ad8bde88dd2aed537023575bb693a75845263cb3eedaad7a8829e248f3bf98e619d489c56be45afdb90c207dd2),(sv 19 (2^28) 0x13d28c9339e6e1face67d1aca277163b31f0e9bac8b595d9b6ac4c7bd9c41f5e06a53eb779f68fdd4fb48b9e8e53b1100ccbbfe)] (dv 14 (2^4) 0x44486621aa0e14) (dv 14 (2^2) 0x545d57f) (dv 14 (2^3) 0x2892522492)
 (.split 13 (-1) (.split 5 1 (.split 0 (-1) (.infeasible (sv 14 (2^21) 0x11cfad63f524131ba33ada4653f81ad0204a278356c3c188d11777bc1d25f)) (.infeasible (sv 14 (2^21) 0xc6f3948a5db62d514c481700b8dc78bab0e37242a9d7c11f410c21cc0df1f))) (.infeasible (sv 14 (2^18) 0x199bcbd044cf1dcde39038121439c51f24c69601c1c42d38b949))) (.split 4 0 (.split 2 (-1) (.split 1 (-1) (.infeasible (sv 14 (2^18) 0x5aeaf2fa8ea2aad372c81fdf020d25683c0685a340e69e94de1e1)) (.split 11 (-1) (.infeasible (sv 14 (2^19) 0x7540d8310de0a562138ee92af751c9179a6f2fd832bd0f58a615ac11)) (.infeasible (sv 14 (2^15) 0xa8a749a9a43481c884ec4340e7ffa25ae56a2)))) (.split 0 0 (.split 11 (-1) (.infeasible (sv 14 (2^14) 0x180a231617ea29b07821f4d1459643052b)) (.split 7 (-1) (.infeasible (sv 14 (2^19) 0x254889518791cf9dbd1a5e4b67a90b4d4fb40ddd4e96ba0daeaecbc3)) (.split 0 (-1) (.infeasible (sv 14 (2^15) 0x97990ca1ccd850baa16567b16431320631bff1315)) (.split 1 (-1) (.split 9 0 (.infeasible (sv 14 (2^14) 0x723f3e720b4e18ec714903730aea552b1c1)) (.infeasible (sv 14 (2^15) 0x17aaa0f41a69c800b9abe4332f1c99137906c9))) (.infeasible (sv 14 (2^16) 0xd69a80d76914cb6723b571e5a46fc73f35d403ee99f)))))) (.infeasible (sv 14 (2^20) 0x588da12ccf44534e0b56716ada5c968259f5f50f1c9f739e5ae721c657)))) (.split 1 (-2) (.split 11 0 (.infeasible (sv 14 (2^19) 0x11ebf5d4ba46636c3d52c9cfc56796cc2e1c4a71683a7a840e1)) (.split 8 (-1) (.infeasible (sv 14 (2^21) 0x4bf3ce5cebcab90f651f4c862c6e22ecc97a7de58c738866351ef664)) (.infeasible (sv 14 (2^16) 0x228920f2d47cb230c14520470de340281f24006ed239)))) (.split 8 0 (.split 12 (-1) (.infeasible (sv 14 (2^14) 0x226885443e2a4899ddff421a7addfd38236eaa7)) (.split 10 0 (.split 7 0 (.infeasible (sv 14 (2^11) 0x19dcd2b3c902ce9669aa3dfacf)) (.infeasible (sv 14 (2^11) 0x4df90dd639cda1996785587e2))) (.infeasible (sv 14 (2^18) 0x2a737ae01ca560b8b9729e420071c014243b05a2ec7c4ab3964c7)))) (.infeasible (sv 14 (2^13) 0x3c5e83443479ad26ac5561b0926cbd5f6)))))))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b19r7ok : b19r7.Valid t19 7 := by decide +kernel
def b19r9 : LengthCase 19 18 := .normal 14
 {base := (sv 18 (2^5) 0x12850a88a14142a2285), step := (dv 18 (2^4) 0x24428a428228242222), boundG := (dv 18 (2^5) 0x844882448928098400080), var := ![1,4,5,6,7,8,9,10,11,12,13,14,15,16],
  numConst := 1014101090101410109, numCoef := ![(10^17),(2*10^14),(10^13),(4*10^12),(10^11),(10^9),(4*10^8),(10^7),2000000,500000,40000,1000,200,20],
  rows := (sr 19 14 (2^6) 0x24a96255e8d7ab64b94ad5a89125245c8952454a922a44a91ad5ac16a14ab53a342ad82a48a142c4002a554a91552a54a952a4aa93244c89225284cb122a48b13a558b13a252a962448a92a450a122450a122224489142452895244c8952452a922a44a900004890a44a890a442888512148800883244c892224685325488922544892244489224489122444400000004890a144890a142850a1448000), right := (denseAt (2^5) 0x21872000701002218000080) }
 (.full 232792560 ![(dv 14 (2^26) 0xaf96501f4db6017fe07c4db01f353c700af2e40c77568092e4ffc7730fd786b20b6a11fccb7f00fb2367cf1dfff),(dv 14 (2^26) 0x2d810624d794fb436241384d880de918073badf3282781e001dfa5743fc12afbf0a79b826433c0443fb7f5352c0),(dv 14 (2^26) 0x88f201e928bcf95e713dddaa073d5b800212d1f8b0e6fccf95df04cf400c995003841cbcc699e093427036c1580),(dv 14 (2^26) 0x358e4fc176b9f6e06180341840a2cbc81b7f2df9f9777c202d7f578780096ce3f46ab40134349f12af6fe06cf00),(dv 14 (2^27) 0xf60d9c012b470459141e022069c5ed7100521fc02991a402e9f000e91b00030b060033b25e4f960fe19d5a01166920),(dv 14 (2^26) 0x8ee7a1c1112f0c377741c6af380ed620064ea5f4397bfc72cb80fb2c9fdfbb15f98998c0fa117f424c2fc11bc00),(dv 14 (2^27) 0x15412d3a28111099814e049b34dcd6730f8181a9f18d2d7e3f6b280a749efa07ce9f4110540374447c0bbacf86eb4a0),(dv 14 (2^26) 0xd35ea0ed9b30d5c1a3c25de3767abb0283d5e0a0b9f00d5b88019ef6021ede6001d13c10fe5a05addb8262a09f),(dv 14 (2^26) 0x71456c219b15f7e86efcb93bff0d2a2807fa9df2397b81f2a33f2a8c2ff5142a05bb7c3d5f70c09648f80b127df),(dv 14 (2^26) 0x1ca367cbdfcdf9c3a0fd1e89708c9c67c7650200b4550012493f413fbffba01a0a6615c070435f1eb4c809df1bf),(dv 14 (2^27) 0x1ed993b982e901d86520774b41c7dc440008c31f0e0a7400f3cc7c165defc04e57f23b5fe00bbcffc25ea9001ad880),(dv 14 (2^26) 0xfeb301c2033706de69c0480eb7032bdfc32bdff4931582a4157f73a640376b89f0d1e98178409f3ff40801db8c0),(dv 14 (2^26) 0x97b1160cdafef43ec3406ac1386f99b0302b5e02e14401cc405f3e2c9025d42df21b893c537c7f5a04100390580),(dv 14 (2^26) 0xf6cca2928b303b0ca3ddd2d083ee21fc08c3201c14e7c3cf3200b2ef80ef88a0476bfbc2ef40012f547c1ad87f)] (dm 14 14 (2^4) 0x1a0a125302544240200c5500030050020165201300465303151586002231340704a534224125373412875222844424282114a5160208114211164112931343200203861017660440a1134843123033063030310600240160204a0602032241343934) ![(sv 19 (2^28) 0x24f09546879c31d9479fac9452f346597f46ec0979139765eba9c5de78cd8503d6530649eca4e69e490d79ae37f58891bb1d6a6),(sv 19 (2^28) 0xa2acfd6e3445ad55e49f5c08d6e6eb43dbee1f7e469bf681698bff2314ee6a88a301b3f2c55f3fa59b84452b91c3972631fe96),(sv 19 (2^28) 0x1405a272af3fc791fcecb4b6e1a7b73b200af4c419ddd1d5638e0e7b9f6133f50668d7cf1b2b0ce16edc263a23b6ead32ae0942),(sv 19 (2^28) 0xdb4b3c25bba7b7698cf0ca6eaf43c976530286573034b9bf08c8a8997ed247b0a94b2f9be63e64fdc85b70f8d542fd001e7f6e),(sv 19 (2^28) 0x33df11263f45ecb4d7fd3cb9bd2c0dab7973b5742c8b5c15525b32b30b524443765996866e78a88d53f2c4c2e07987314d26776),(sv 19 (2^28) 0x2bd45acf89fd4573c2b7f08a58618e68919e2b867851432907c81a176ac964a652cb16345afb4f3cf6d7a9ef47e4b0b15893f6e),(sv 19 (2^28) 0x360f1c3784c079569ff8dbbc11e8ecc2ca3ebad5e8e54dbe9e39f02bc9c112f48a3a7fb4a90db359d7fe9a8671cdf0934c9cd0a),(sv 19 (2^28) 0x1805c89b6e24ea5d0d1b7fe860e9ae816d23ee2cf35dccac252ba10015569cc4621cfc490ab22b436e26cdb207ae44b30bbb29a),(sv 19 (2^28) 0x6c451bee3fdd71ae7cf92ac63267e6911dcb244d215041ffaf9115ecf51de6912da684e2ea520196dc507da4ef33dd0d3b2cfe),(sv 19 (2^28) 0x2fa5151f06e007134ec478bf3ca866d6e094e8a84613910958abbef9d2da4481aa8ba8e9180de680ebac49e372f20f32f4f5072),(sv 19 (2^28) 0x2b2651f2a5242a39afb4d8c1d589ce572b573b16723f3f53c3792b883a592cdd961817ddec82fbc960ff319725342111e3e220e),(sv 19 (2^28) 0xdc3bb67424a0b3dc18815ca6ef854eed81e6a9e433fb397b9ba1c4aeeef606bf22c7370e858ccd3c0059d5375386412f7c52f2),(sv 19 (2^28) 0x30b2f6de21ed0ad8bde88dd2aed537023575bb693a75845263cb3eedaad7a8829e248f3bf98e619d489c56be45afdb90c207dd2),(sv 19 (2^28) 0x13d28c9339e6e1face67d1aca277163b31f0e9bac8b595d9b6ac4c7bd9c41f5e06a53eb779f68fdd4fb48b9e8e53b1100ccbbfe)] (dv 14 (2^4) 0x248018a2aab444) (dv 14 (2^2) 0x547d577) (dv 14 (2^3) 0x24925224a2)
 (.split 11 (-1) (.split 12 (-1) (.split 2 0 (.split 1 0 (.split 3 0 (.split 4 (-1) (.infeasible (sv 14 (2^13) 0x27f4ff9533c0efa22217d4b5783a6709)) (.infeasible (sv 14 (2^13) 0xc7b0bc8dff272a77b0e1d149c))) (.infeasible (sv 14 (2^14) 0x72d3f6eed06028aed72ecf36462104d8c9aef))) (.split 3 0 (.split 6 0 (.infeasible (sv 14 (2^15) 0x3c688dbc0d48af3a04977163437d6b13)) (.infeasible (sv 14 (2^19) 0x1098f83cc968c7a55114517f8f85d0359f3e38b96dd57ec61b2))) (.infeasible (sv 14 (2^17) 0xc50d20f7d50c5db696c89c454985c1d34932d79f)))) (.infeasible (sv 14 (2^22) 0x2de0e8e734f56f341e10cc26b048895e9d74e4b320b89cace16bdf89d7f30cef))) (.split 13 (-1) (.infeasible (sv 14 (2^20) 0x1c7ce7451711760fcdce856307e076972258dd33b325bed190dbdc1ee620ab0f)) (.split 9 0 (.infeasible (sv 14 (2^17) 0x1fdbd85afe1fa9d680f6ea5c6e412b09c42492ac7a6ffb8324f)) (.split 8 0 (.infeasible (sv 14 (2^16) 0x2200603470c249a7ec761ee75f02bc40143c4f9e061f)) (.infeasible (sv 14 (2^10) 0x4c6002f20449a29dab857)))))) (.split 0 (-2) (.split 12 (-1) (.infeasible (sv 14 (2^13) 0x559a143842d5985921036e134e009c03f)) (.split 10 0 (.split 9 0 (.infeasible (sv 14 (2^13) 0x14177e124d6710a6fe90083831638b4fc09f)) (.infeasible (sv 14 (2^24) 0x37cb9c8b97ceca7df32aaf95703daac96cb7c43a751e9f7535947c065bb2d5e0ecef1))) (.infeasible (sv 14 (2^18) 0x6163a10fa54dc221cafcd47c8870f5453f1d525d8bbac46b81281)))) (.split 13 (-1) (.infeasible (sv 14 (2^22) 0x6e7fe12652eed6ed54d50ff8029b919a3ce14c48435650609666447e8382ad8f)) (.split 7 (-1) (.split 12 (-1) (.infeasible (sv 14 (2^7) 0xa9371c5e40323a)) (.split 9 (-1) (.infeasible (sv 14 (2^19) 0x3917d4c5b93946c700e414e1c21b6f335d98826d16cc713cf908f11)) (.split 4 (-1) (.infeasible (sv 14 (2^10) 0x4ef4036b226238458a09cc0817)) (.infeasible (sv 14 (2^9) 0xbf14fb44464349214ecff))))) (.split 9 0 (.split 12 (-1) (.infeasible (sv 14 (2^14) 0x2d9ca6b70152b2856864cc4c352a488d2fa8c95)) (.split 3 0 (.split 8 (-1) (.split 5 0 (.split 7 0 (.infeasible (sv 14 (2^12) 0x856155ee520470d5cbce5ca9502247)) (.infeasible (sv 14 (2^11) 0x1fa65e92321f5cf57becbb425342))) (.infeasible (sv 14 (2^7) 0xbe8f553b1b8aa4915))) (.infeasible (sv 14 (2^21) 0x1bd29b260f1c0ade9129875469ef2c3a04974e88d8b9eeba7c56aedf474ffc12591))) (.infeasible (sv 14 (2^9) 0x2985592c1706e5380681b)))) (.split 3 0 (.split 2 (-1) (.split 12 (-1) (.infeasible (sv 14 (2^14) 0x3f2aa13f143d68935ba42838c3f01a24d9089a1)) (.split 1 (-1) (.infeasible (sv 14 (2^7) 0x1d7117371f732a9)) (.infeasible (sv 14 (2^11) 0x363db26d2dd4f7243eefbe69aa7e)))) (.split 4 0 (.infeasible (sv 14 (2^14) 0xf31a37522aedd648b6f436104b2042386a7)) (.infeasible (sv 14 (2^12) 0x73894d4b521af05c414aa226a8f)))) (.infeasible (sv 14 (2^14) 0x1f8229adae1e198418840d8e8d999b10dff)))))))))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b19r9ok : b19r9.Valid t19 9 := by decide +kernel
def cs19 : Fin 5 → LengthCase 19 18 := ![b19r1,b19r3,b19r5,b19r7,b19r9]
theorem classify19 (n : ℕ) (h : RemData n 19) : (n : ℤ) ∈ allowed266181 := by
 apply classify_table t19 t19ok cs19 ?_ n h
 intro i
 fin_cases i
 · exact b19r1ok
 · exact b19r3ok
 · exact b19r5ok
 · exact b19r7ok
 · exact b19r9ok
end D7Digit266181

namespace D7Digit266181
def t21 : GroupTable 21 18 := {
 trees := ![(.atom 2),(.atom 3),(.atom 4),(.atom 5),(.atom 6),(.atom 7),(.atom 8),(.atom 9),(.atom 12),(.atom 13),(.atom 14),(.atom 15),(.atom 16),(.atom 17),(.atom 18),(.atom 19),(.atom 21),(.join (.atom 20) (.join (.atom 11) (.last)))]
 mapping := ![0,1,2,3,4,5,6,7,17,17,8,9,10,11,12,13,14,15,17,16,17]
 reps := ![2,3,4,5,6,7,8,9,12,13,14,15,16,17,18,19,21,10]
 main := 17
 tens := 16
 coefficients := ![(10^20),(10^19),(10^18),(10^17),(10^16),(10^15),(10^14),(10^13),(10^10),(10^9),(10^8),(10^7),(10^6),100000,10000,1000,10,1100000000101]
}
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem t21ok : t21.Valid := by decide +kernel
def b21r1 : LengthCase 21 18 := .normal 14
 {base := (dv 18 (2^2) 0x822a222a2), step := (dv 18 (2^4) 0x242428a42828242222), boundG := (dv 18 (2^5) 0x892244122448098400080), var := ![1,4,5,6,7,8,9,10,11,12,13,14,15,16],
  numConst := 101110101110111010101, numCoef := ![(10^19),(2*10^16),(10^15),(4*10^14),(10^13),(4*10^10),(10^9),(2*10^8),50000000,4000000,100000,20000,1000,20],
  rows := (sr 21 14 (2^6) 0xa2a44a922644a922a48a912a64b543348a15ad60a90ad50a900002ad6234cc97b262b53a850a912a4a48b912a48a922a44a91ae50951285e9d42b5eb112e48a118800aa92aa548aa952a54a92aa4c9942c48a112644a942650a93ac4c9122b4aad62a54b132a509142448a142444489142452a912a489912a48a922a44a90000485121489512148888512148800883264295221489912342950a34491124488912448912244440000000485121428912142850a1448000), right := (denseAt (2^6) 0x898009c69828c590200208284000080) }
 (.full 232792560 ![(dv 14 (2^26) 0x2f6853d7e8fa06625afe2d4f40c0a8dc2f0a6200885b7d29f7609c2c50078bcbf17542fce949df1199f013eb05f),(dv 14 (2^26) 0x2a2f38032a6e0830927d597e3f3b82c3c0f6dff452518037ba407dd3b7d3e579f48b2dc0222f3f52cd080a4613f),(dv 14 (2^26) 0x4ec0be180b690469d2fc13497f3e4729dc1ccbf39a5d0348adc01b65c00e63c9fa463fc084291f44c7f7cd5213f),(dv 14 (2^26) 0x4b12e7c0ccc4054c3101e7fa80b26ee82795a2029547810a5d5f16516fcd7f4ff0b2d6818bac7f212757c00e5ff),(dv 14 (2^27) 0xbfbcd803302202177bbe3c011820fdb67afbf65f016543e8e2e980658f5f904cf7f4d5508084efe0049db301bd7620),(dv 14 (2^27) 0x35113b81103f00b6120019815fe0731fc0fb68002b722fe3fa227c51418f9a2d0404cae27e81ad7fc3883d013f3a7f),(dv 14 (2^26) 0x91e3d9c4be510397f380dd46e0c9a27a1395e803ba53810014e050838fc0116c00ae38006ce3002f96a7dc5777f),(dv 14 (2^26) 0xef2adcc5887015bbe823dfac0f15e95e0c0aff10986fc61b3df14aed7c9f8cff51e35c039b5c031bf9fc255bbf),(dv 14 (2^27) 0xa71047933caff2a700fe1db22fe579e078bde15f0a5d97e347b500ad51ff8a9c0403b646002b3c98025f9e0056a900),(dv 14 (2^26) 0x3ec236165066f207c6805d35df2248d6165d9ff4105780816500405c6816ec97fd668abd7005bf400bc7cd744bf),(dv 14 (2^26) 0x3fff0bc3814e072460fe51610087747c10482004dca5fdd9fac0039e40148a65f444af80af7b20897d7fd1a377f),(dv 14 (2^26) 0xc65d17c02cc3f950307d0e14a0c16b000c68b801d6550024a2bf2b810805913205ff4d7dc41ddf3da4efc93fa7f),(dv 14 (2^26) 0xba0c661556def806befc7cb000134cbe04cf4a04cf4a0064559f01760fc758b406b466bd37945f238e2fc44303f),(dv 14 (2^26) 0x10b620211114022578fc09a7e03c2773c2f985f24fab81f961802eb07fc750c5f551c0bc59ec9f6f52bfc2e2d3f)] (dm 14 14 (2^4) 0xa013604507056833602811a023172704763220118233122b1172491174011162953433920783a1407210608350900000b114621c4381a49202423b6741981010a450a5030cc03640604554d0c2023232444a931045300055b0065020636066030c5) ![(sv 21 (2^28) 0x6c70669c94e996a5278fd9fc50efb8c36664724d62a7b15a7f8c3c758ea3321ecc05ec8624d8fdeb9e106fcd9af0e39894ef51fc7027a),(sv 21 (2^28) 0x13fa3ff9367ce8692520953eb1deab0b1ff5eb1f1f263ed945194901e3d50f6dccd1967169a0e7d9ddcb28966c5483aa0b00cd16c069d2),(sv 21 (2^28) 0x38fa07a89486c1a1951d57c0a90369575740f390184a25f6b739ea8567af00b064fced28ea18866daeda2d4f308ae7393a02c5172caa8e),(sv 21 (2^28) 0x90f87d5871b64b3a8f132fc413239c6a47bc64379ad6b6982cb4619d03c8ed7f8c36b2a660b646eba6b753dc231b4c288da19d0a559306),(sv 21 (2^28) 0xbc00c4a7926ac2db40a99cea7c8ce5418226d9a807afe6dead6084ec6ae15cb64b346dfe4d09d58d3d96fe477360af6732c0f306fdc36),(sv 21 (2^28) 0x1925269a3a7534609ca007a51af14ed7affcefd8582b0afcc0b51282569ad5898f72022d2b498878df3d62458501fa28bc1025346706c6),(sv 21 (2^28) 0xff8aaf946a2c9a5db0b0345c911aacd03d6da8a2d6f135988bcc0ec63bf595064fa57882398d9d8b0b1987e42d1fef730dd93281a8152),(sv 21 (2^28) 0x74ac6b2b399a2ca3088f153a6b94cc9b1a86c0ce24a286eb4dd95e6ca8d3e8dcad8117baa642e4278c09a9f6a55ebc75c681d132600d96),(sv 21 (2^28) 0xc3e46f0a2badd3bafceeaf49d8cbfeeb5cc67572d74b98c0af79d899c4b0911c6e6a991a66ba5283c56ef2bd3dc783a5d926990efaddba),(sv 21 (2^28) 0xc670430ab540ad26cf10dd2ef2ab3a754358f2601c1fb7d2b75b382780de518d7f673c2ca4e5da2fb799070c8eb5b5f11cf1a309ce0192),(sv 21 (2^28) 0xbbef6d999b639723786c813ffcc26b04d74dd06ac30b117063920edd56bf8dc06e7b25d16980a4b49f8734676473d9b3adf96124dccc5e),(sv 21 (2^28) 0x342adeca0393ee2125f3e1b24559381667f06cf2c4dba877347833ee939079714deddc1d681ebe63b7f4c67cef5f2eb0ab90ab1336abd6),(sv 21 (2^28) 0x3bfbd948c3a86121d0a1b5329fc47c4c12b7549d0963825747dc0a855d92357745b237e8e682ab89e66310749250e36659d5632c1f8c5a),(sv 21 (2^28) 0x94d37edacf2779afa6a7539a1ef5c9a4b045f5a818f2fc31b3b949841baaed607515ebd7e7a419f4a3dc838e72ddd1a3437cfd180a3b8e)] (dv 14 (2^5) 0xc442102618321b066) (dv 14 (2^1) 0x1e68) (sv 14 (2^3) 0x1452a92955)
 (.split 2 0 (.split 7 0 (.infeasible (sv 14 (2^18) 0xebed196c30c91a11b84e62e86adb897c26890c32f7a40bb)) (.split 6 (-1) (.infeasible (sv 14 (2^13) 0xec6231d1982d2081521dbc052061d4ff)) (.infeasible (sv 14 (2^12) 0x2efa1bf80fc6b528179aed1bc0e2d91)))) (.split 7 0 (.split 9 (-1) (.infeasible (sv 14 (2^18) 0xd0289506a7be98d226f656c2d24838eea15171ec2e3020ce16b8dc7f)) (.split 6 (-1) (.split 1 0 (.infeasible (sv 14 (2^7) 0x1fcfd0dceb7d4c6fdf)) (.infeasible (sv 14 (2^10) 0x11b854fe108b58a6c6213c5f))) (.split 3 (-1) (.infeasible (sv 14 (2^18) 0xa2575c88f4cb0fd92af0a0928bdd2f7fdd0920da3c1)) (.infeasible (sv 14 (2^14) 0x11f789c1a09713dc50388d48935863b80af))))) (.split 9 (-1) (.split 0 0 (.infeasible (sv 14 (2^19) 0x1f65b977f32a4d42375aa6ab5931dabe3597504b302bdb339ab)) (.split 8 0 (.infeasible (sv 14 (2^14) 0xa1e8ab54530657273215ded88e533c2ae82bd)) (.split 3 (-1) (.infeasible (sv 14 (2^19) 0xcb459e728a8c26518384913b48798c3ce4e81efe77cb621eb6)) (.infeasible (sv 14 (2^14) 0x8db0d5b2bac3a896f71791887739be))))) (.split 12 (-1) (.split 4 0 (.infeasible (sv 14 (2^14) 0x98eaccf613b30d1418c95a7c671a36a9365500aeed)) (.split 0 0 (.infeasible (sv 14 (2^10) 0x28a9ae82b944012cc4c08f8861)) (.split 2 1 (.infeasible (sv 14 (2^10) 0x3f6be18e7520a75d5dfc21f9)) (.infeasible (sv 14 (2^15) 0x139ae0b0f5c6968eee950b7a1614bd41e9))))) (.split 8 0 (.infeasible (sv 14 (2^4) 0x2e0180)) (.split 0 0 (.infeasible (sv 14 (2^13) 0x5dc81c2a6556010c390586132407f)) (.infeasible (sv 14 (2^10) 0x25a74e7c8f105f05a2e6041)))))))))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b21r1ok : b21r1.Valid t21 1 := by decide +kernel
def b21r3 : LengthCase 21 18 := .normal 14
 {base := (sv 18 (2^3) 0x68add56b4bba5), step := (dv 18 (2^4) 0x242428a42828242222), boundG := (dv 18 (2^5) 0x892242122428098400080), var := ![1,4,5,6,7,8,9,10,11,12,13,14,15,16],
  numConst := 103310303330133010303, numCoef := ![(10^19),(2*10^16),(10^15),(4*10^14),(10^13),(4*10^10),(10^9),(2*10^8),50000000,4000000,100000,20000,1000,20],
  rows := (sr 21 14 (2^6) 0xa2a44a922644a922a48a912a64b543348a15ad60a90ad50a900002ad6234cc97b262b53a850a912a4a48b912a48a922a44a91ae50951285e9d42b5eb112e48a118800aa92aa548aa952a54a92aa4c9942c48a112644a942650a93ac4c9122b4aad62a54b132a509142448a142444489142452a912a489912a48a922a44a90000485121489512148888512148800883264295221489912342950a34491124488912448912244440000000485121428912142850a1448000), right := (denseAt (2^6) 0x28580518208298190480108200000100) }
 (.full 232792560 ![(dv 14 (2^26) 0x2f6853d7e8fa06625afe2d4f40c0a8dc2f0a6200885b7d29f7609c2c50078bcbf17542fce949df1199f013eb05f),(dv 14 (2^26) 0x2a2f38032a6e0830927d597e3f3b82c3c0f6dff452518037ba407dd3b7d3e579f48b2dc0222f3f52cd080a4613f),(dv 14 (2^26) 0x4ec0be180b690469d2fc13497f3e4729dc1ccbf39a5d0348adc01b65c00e63c9fa463fc084291f44c7f7cd5213f),(dv 14 (2^26) 0x4b12e7c0ccc4054c3101e7fa80b26ee82795a2029547810a5d5f16516fcd7f4ff0b2d6818bac7f212757c00e5ff),(dv 14 (2^27) 0xbfbcd803302202177bbe3c011820fdb67afbf65f016543e8e2e980658f5f904cf7f4d5508084efe0049db301bd7620),(dv 14 (2^27) 0x35113b81103f00b6120019815fe0731fc0fb68002b722fe3fa227c51418f9a2d0404cae27e81ad7fc3883d013f3a7f),(dv 14 (2^26) 0x91e3d9c4be510397f380dd46e0c9a27a1395e803ba53810014e050838fc0116c00ae38006ce3002f96a7dc5777f),(dv 14 (2^26) 0xef2adcc5887015bbe823dfac0f15e95e0c0aff10986fc61b3df14aed7c9f8cff51e35c039b5c031bf9fc255bbf),(dv 14 (2^27) 0xa71047933caff2a700fe1db22fe579e078bde15f0a5d97e347b500ad51ff8a9c0403b646002b3c98025f9e0056a900),(dv 14 (2^26) 0x3ec236165066f207c6805d35df2248d6165d9ff4105780816500405c6816ec97fd668abd7005bf400bc7cd744bf),(dv 14 (2^26) 0x3fff0bc3814e072460fe51610087747c10482004dca5fdd9fac0039e40148a65f444af80af7b20897d7fd1a377f),(dv 14 (2^26) 0xc65d17c02cc3f950307d0e14a0c16b000c68b801d6550024a2bf2b810805913205ff4d7dc41ddf3da4efc93fa7f),(dv 14 (2^26) 0xba0c661556def806befc7cb000134cbe04cf4a04cf4a0064559f01760fc758b406b466bd37945f238e2fc44303f),(dv 14 (2^26) 0x10b620211114022578fc09a7e03c2773c2f985f24fab81f961802eb07fc750c5f551c0bc59ec9f6f52bfc2e2d3f)] (dm 14 14 (2^4) 0xa013604507056833602811a023172704763220118233122b1172491174011162953433920783a1407210608350900000b114621c4381a49202423b6741981010a450a5030cc03640604554d0c2023232444a931045300055b0065020636066030c5) ![(sv 21 (2^28) 0x6c70669c94e996a5278fd9fc50efb8c36664724d62a7b15a7f8c3c758ea3321ecc05ec8624d8fdeb9e106fcd9af0e39894ef51fc7027a),(sv 21 (2^28) 0x13fa3ff9367ce8692520953eb1deab0b1ff5eb1f1f263ed945194901e3d50f6dccd1967169a0e7d9ddcb28966c5483aa0b00cd16c069d2),(sv 21 (2^28) 0x38fa07a89486c1a1951d57c0a90369575740f390184a25f6b739ea8567af00b064fced28ea18866daeda2d4f308ae7393a02c5172caa8e),(sv 21 (2^28) 0x90f87d5871b64b3a8f132fc413239c6a47bc64379ad6b6982cb4619d03c8ed7f8c36b2a660b646eba6b753dc231b4c288da19d0a559306),(sv 21 (2^28) 0xbc00c4a7926ac2db40a99cea7c8ce5418226d9a807afe6dead6084ec6ae15cb64b346dfe4d09d58d3d96fe477360af6732c0f306fdc36),(sv 21 (2^28) 0x1925269a3a7534609ca007a51af14ed7affcefd8582b0afcc0b51282569ad5898f72022d2b498878df3d62458501fa28bc1025346706c6),(sv 21 (2^28) 0xff8aaf946a2c9a5db0b0345c911aacd03d6da8a2d6f135988bcc0ec63bf595064fa57882398d9d8b0b1987e42d1fef730dd93281a8152),(sv 21 (2^28) 0x74ac6b2b399a2ca3088f153a6b94cc9b1a86c0ce24a286eb4dd95e6ca8d3e8dcad8117baa642e4278c09a9f6a55ebc75c681d132600d96),(sv 21 (2^28) 0xc3e46f0a2badd3bafceeaf49d8cbfeeb5cc67572d74b98c0af79d899c4b0911c6e6a991a66ba5283c56ef2bd3dc783a5d926990efaddba),(sv 21 (2^28) 0xc670430ab540ad26cf10dd2ef2ab3a754358f2601c1fb7d2b75b382780de518d7f673c2ca4e5da2fb799070c8eb5b5f11cf1a309ce0192),(sv 21 (2^28) 0xbbef6d999b639723786c813ffcc26b04d74dd06ac30b117063920edd56bf8dc06e7b25d16980a4b49f8734676473d9b3adf96124dccc5e),(sv 21 (2^28) 0x342adeca0393ee2125f3e1b24559381667f06cf2c4dba877347833ee939079714deddc1d681ebe63b7f4c67cef5f2eb0ab90ab1336abd6),(sv 21 (2^28) 0x3bfbd948c3a86121d0a1b5329fc47c4c12b7549d0963825747dc0a855d92357745b237e8e682ab89e66310749250e36659d5632c1f8c5a),(sv 21 (2^28) 0x94d37edacf2779afa6a7539a1ef5c9a4b045f5a818f2fc31b3b949841baaed607515ebd7e7a419f4a3dc838e72ddd1a3437cfd180a3b8e)] (dv 14 (2^5) 0x4c548024302401081) (dv 14 (2^1) 0x2edd) (dv 14 (2^2) 0x2220a20)
 (.split 9 (-1) (.split 11 (-1) (.infeasible (sv 14 (2^92) 0x95f0d916d8efa8ec0f36cff1390b0d9015caf70d3d63dc28036493aeff5b76baeef98f39ac46f9caf56f713ef77b28c860b7ad950be9823d348c51c202423a7f909d0006f43a8a892d3601be65a4622206fce9cfde4e8c7a11c1c71897b3cbe56093f2d83c161ce37d21e29785f7cfe590407edfe68c89b1f772bf292dc7487f)) (.split 10 (-1) (.infeasible (sv 14 (2^19) 0x1d50707c3b5078fcec3a2b7ccb36a67008634a55f5a7df)) (.infeasible (sv 14 (2^16) 0xd7fcbcc879ca42172e3220703b8c79a66c0601)))) (.split 11 (-1) (.infeasible (sv 14 (2^9) 0x406d1ca88910723ed670dc6f)) (.split 3 (-1) (.split 8 0 (.infeasible (sv 14 (2^15) 0x12e868ff23ab297272eb3a9f90d8d350d0e71)) (.infeasible (sv 14 (2^13) 0x16aab7c9aee8f82233cd11161e0bc42ff))) (.split 10 (-1) (.infeasible (sv 14 (2^16) 0xb58f8b086e55b6191ce034c94237945661673ef)) (.split 6 (-1) (.infeasible (sv 14 (2^11) 0x98c76c236c13492dec76f)) (.infeasible (sv 14 (2^12) 0x83f09bca6e0313db01203a70dd))))))))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b21r3ok : b21r3.Valid t21 3 := by decide +kernel
def b21r5 : LengthCase 21 18 := .normal 14
 {base := (sv 18 (2^4) 0x2a145145145145), step := (dv 18 (2^4) 0x242428a42828242222), boundG := (dv 18 (2^5) 0x892244122448098400080), var := ![1,4,5,6,7,8,9,10,11,12,13,14,15,16],
  numConst := 101010105510101010505, numCoef := ![(10^19),(2*10^16),(10^15),(4*10^14),(10^13),(4*10^10),(10^9),(2*10^8),50000000,4000000,100000,20000,1000,20],
  rows := (sr 21 14 (2^6) 0xa2a44a922644a922a48a912a64b543348a15ad60a90ad50a900002ad6234cc97b262b53a850a912a4a48b912a48a922a44a91ae50951285e9d42b5eb112e48a118800aa92aa548aa952a54a92aa4c9942c48a112644a942650a93ac4c9122b4aad62a54b132a509142448a142444489142452a912a489912a48a922a44a90000485121489512148888512148800883264295221489912342950a34491124488912448912244440000000485121428912142850a1448000), right := (denseAt (2^6) 0x2828028011028c200480400280000100) }
 (.full 232792560 ![(dv 14 (2^26) 0x2f6853d7e8fa06625afe2d4f40c0a8dc2f0a6200885b7d29f7609c2c50078bcbf17542fce949df1199f013eb05f),(dv 14 (2^26) 0x2a2f38032a6e0830927d597e3f3b82c3c0f6dff452518037ba407dd3b7d3e579f48b2dc0222f3f52cd080a4613f),(dv 14 (2^26) 0x4ec0be180b690469d2fc13497f3e4729dc1ccbf39a5d0348adc01b65c00e63c9fa463fc084291f44c7f7cd5213f),(dv 14 (2^26) 0x4b12e7c0ccc4054c3101e7fa80b26ee82795a2029547810a5d5f16516fcd7f4ff0b2d6818bac7f212757c00e5ff),(dv 14 (2^27) 0xbfbcd803302202177bbe3c011820fdb67afbf65f016543e8e2e980658f5f904cf7f4d5508084efe0049db301bd7620),(dv 14 (2^27) 0x35113b81103f00b6120019815fe0731fc0fb68002b722fe3fa227c51418f9a2d0404cae27e81ad7fc3883d013f3a7f),(dv 14 (2^26) 0x91e3d9c4be510397f380dd46e0c9a27a1395e803ba53810014e050838fc0116c00ae38006ce3002f96a7dc5777f),(dv 14 (2^26) 0xef2adcc5887015bbe823dfac0f15e95e0c0aff10986fc61b3df14aed7c9f8cff51e35c039b5c031bf9fc255bbf),(dv 14 (2^27) 0xa71047933caff2a700fe1db22fe579e078bde15f0a5d97e347b500ad51ff8a9c0403b646002b3c98025f9e0056a900),(dv 14 (2^26) 0x3ec236165066f207c6805d35df2248d6165d9ff4105780816500405c6816ec97fd668abd7005bf400bc7cd744bf),(dv 14 (2^26) 0x3fff0bc3814e072460fe51610087747c10482004dca5fdd9fac0039e40148a65f444af80af7b20897d7fd1a377f),(dv 14 (2^26) 0xc65d17c02cc3f950307d0e14a0c16b000c68b801d6550024a2bf2b810805913205ff4d7dc41ddf3da4efc93fa7f),(dv 14 (2^26) 0xba0c661556def806befc7cb000134cbe04cf4a04cf4a0064559f01760fc758b406b466bd37945f238e2fc44303f),(dv 14 (2^26) 0x10b620211114022578fc09a7e03c2773c2f985f24fab81f961802eb07fc750c5f551c0bc59ec9f6f52bfc2e2d3f)] (dm 14 14 (2^4) 0xa013604507056833602811a023172704763220118233122b1172491174011162953433920783a1407210608350900000b114621c4381a49202423b6741981010a450a5030cc03640604554d0c2023232444a931045300055b0065020636066030c5) ![(sv 21 (2^28) 0x6c70669c94e996a5278fd9fc50efb8c36664724d62a7b15a7f8c3c758ea3321ecc05ec8624d8fdeb9e106fcd9af0e39894ef51fc7027a),(sv 21 (2^28) 0x13fa3ff9367ce8692520953eb1deab0b1ff5eb1f1f263ed945194901e3d50f6dccd1967169a0e7d9ddcb28966c5483aa0b00cd16c069d2),(sv 21 (2^28) 0x38fa07a89486c1a1951d57c0a90369575740f390184a25f6b739ea8567af00b064fced28ea18866daeda2d4f308ae7393a02c5172caa8e),(sv 21 (2^28) 0x90f87d5871b64b3a8f132fc413239c6a47bc64379ad6b6982cb4619d03c8ed7f8c36b2a660b646eba6b753dc231b4c288da19d0a559306),(sv 21 (2^28) 0xbc00c4a7926ac2db40a99cea7c8ce5418226d9a807afe6dead6084ec6ae15cb64b346dfe4d09d58d3d96fe477360af6732c0f306fdc36),(sv 21 (2^28) 0x1925269a3a7534609ca007a51af14ed7affcefd8582b0afcc0b51282569ad5898f72022d2b498878df3d62458501fa28bc1025346706c6),(sv 21 (2^28) 0xff8aaf946a2c9a5db0b0345c911aacd03d6da8a2d6f135988bcc0ec63bf595064fa57882398d9d8b0b1987e42d1fef730dd93281a8152),(sv 21 (2^28) 0x74ac6b2b399a2ca3088f153a6b94cc9b1a86c0ce24a286eb4dd95e6ca8d3e8dcad8117baa642e4278c09a9f6a55ebc75c681d132600d96),(sv 21 (2^28) 0xc3e46f0a2badd3bafceeaf49d8cbfeeb5cc67572d74b98c0af79d899c4b0911c6e6a991a66ba5283c56ef2bd3dc783a5d926990efaddba),(sv 21 (2^28) 0xc670430ab540ad26cf10dd2ef2ab3a754358f2601c1fb7d2b75b382780de518d7f673c2ca4e5da2fb799070c8eb5b5f11cf1a309ce0192),(sv 21 (2^28) 0xbbef6d999b639723786c813ffcc26b04d74dd06ac30b117063920edd56bf8dc06e7b25d16980a4b49f8734676473d9b3adf96124dccc5e),(sv 21 (2^28) 0x342adeca0393ee2125f3e1b24559381667f06cf2c4dba877347833ee939079714deddc1d681ebe63b7f4c67cef5f2eb0ab90ab1336abd6),(sv 21 (2^28) 0x3bfbd948c3a86121d0a1b5329fc47c4c12b7549d0963825747dc0a855d92357745b237e8e682ab89e66310749250e36659d5632c1f8c5a),(sv 21 (2^28) 0x94d37edacf2779afa6a7539a1ef5c9a4b045f5a818f2fc31b3b949841baaed607515ebd7e7a419f4a3dc838e72ddd1a3437cfd180a3b8e)] (dv 14 (2^4) 0x8e44c684c4085) (dv 14 (2^2) 0x5016c1) (sv 14 (2^3) 0xaa555534aa)
 (.split 5 (-1) (.split 7 0 (.split 8 0 (.infeasible (sv 14 (2^18) 0x1e05e0caee5514629b59bbff15dde2393e11804b5c282c338452f)) (.split 6 (-1) (.infeasible (sv 14 (2^22) 0xae2a9551688cb67e12801c3176f9f17c4c700f6a61ddf2cff14398548f)) (.infeasible (sv 14 (2^23) 0x38addab5058c51328c6ba05cf3556fe791942740783a768a343394726ec0f)))) (.split 4 1 (.infeasible (sv 14 (2^16) 0x21302c8ebad28bcb5fb5f7fd04708fede4131b5ae052d5f1)) (.split 8 0 (.split 0 (-1) (.infeasible (sv 14 (2^10) 0x25d9419ff4e49dc9268379a3)) (.split 11 (-1) (.infeasible (sv 14 (2^5) 0x6c37641abd9)) (.infeasible (sv 14 (2^10) 0x958347264188fc8a881c9bf)))) (.split 10 0 (.infeasible (sv 14 (2^12) 0x241283a9e908a21af149854e207)) (.split 0 (-1) (.infeasible (sv 14 (2^12) 0x835134167eb13a044d8f2429)) (.infeasible (sv 14 (2^10) 0x37e861045cc5937837))))))) (.split 11 (-1) (.infeasible (sv 14 (2^78) 0x24a0ab54f9b1a7994dff843cdff386633ed4569763793e50fea4812b177e60114f54c39b00db7f345a571c58acb1ed5ae7a57f7f70fd1aa23529f58948ab01b30056d90382a9a390b41e5c8d39eee4f0d0b0cec87b4f22fe7aa175cfba3e309aca200ad3d4d1f3713bae2764bf82998f0947d1f8646249)) (.split 2 0 (.infeasible (sv 14 (2^10) 0x54e1f7aa1a3a9a2d8da49757de)) (.infeasible (sv 14 (2^24) 0x24617f06e8ec62644a619cd972be954859c9626812df3d4b6ea75f7c41f734e68d949))))))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b21r5ok : b21r5.Valid t21 5 := by decide +kernel
def b21r7 : LengthCase 21 18 := .normal 14
 {base := (sv 18 (2^4) 0x3a14d494d3454b45), step := (dv 18 (2^4) 0x242428a42828242222), boundG := (dv 18 (2^5) 0x892242122428098400080), var := ![1,4,5,6,7,8,9,10,11,12,13,14,15,16],
  numConst := 103210307730123010707, numCoef := ![(10^19),(2*10^16),(10^15),(4*10^14),(10^13),(4*10^10),(10^9),(2*10^8),50000000,4000000,100000,20000,1000,20],
  rows := (sr 21 14 (2^6) 0xa2a44a922644a922a48a912a64b543348a15ad60a90ad50a900002ad6234cc97b262b53a850a912a4a48b912a48a922a44a91ae50951285e9d42b5eb112e48a118800aa92aa548aa952a54a92aa4c9942c48a112644a942650a93ac4c9122b4aad62a54b132a509142448a142444489142452a912a489912a48a922a44a90000485121489512148888512148800883264295221489912342950a34491124488912448912244440000000485121428912142850a1448000), right := (denseAt (2^6) 0x1c900720500298480180300208000000) }
 (.full 232792560 ![(dv 14 (2^26) 0x2f6853d7e8fa06625afe2d4f40c0a8dc2f0a6200885b7d29f7609c2c50078bcbf17542fce949df1199f013eb05f),(dv 14 (2^26) 0x2a2f38032a6e0830927d597e3f3b82c3c0f6dff452518037ba407dd3b7d3e579f48b2dc0222f3f52cd080a4613f),(dv 14 (2^26) 0x4ec0be180b690469d2fc13497f3e4729dc1ccbf39a5d0348adc01b65c00e63c9fa463fc084291f44c7f7cd5213f),(dv 14 (2^26) 0x4b12e7c0ccc4054c3101e7fa80b26ee82795a2029547810a5d5f16516fcd7f4ff0b2d6818bac7f212757c00e5ff),(dv 14 (2^27) 0xbfbcd803302202177bbe3c011820fdb67afbf65f016543e8e2e980658f5f904cf7f4d5508084efe0049db301bd7620),(dv 14 (2^27) 0x35113b81103f00b6120019815fe0731fc0fb68002b722fe3fa227c51418f9a2d0404cae27e81ad7fc3883d013f3a7f),(dv 14 (2^26) 0x91e3d9c4be510397f380dd46e0c9a27a1395e803ba53810014e050838fc0116c00ae38006ce3002f96a7dc5777f),(dv 14 (2^26) 0xef2adcc5887015bbe823dfac0f15e95e0c0aff10986fc61b3df14aed7c9f8cff51e35c039b5c031bf9fc255bbf),(dv 14 (2^27) 0xa71047933caff2a700fe1db22fe579e078bde15f0a5d97e347b500ad51ff8a9c0403b646002b3c98025f9e0056a900),(dv 14 (2^26) 0x3ec236165066f207c6805d35df2248d6165d9ff4105780816500405c6816ec97fd668abd7005bf400bc7cd744bf),(dv 14 (2^26) 0x3fff0bc3814e072460fe51610087747c10482004dca5fdd9fac0039e40148a65f444af80af7b20897d7fd1a377f),(dv 14 (2^26) 0xc65d17c02cc3f950307d0e14a0c16b000c68b801d6550024a2bf2b810805913205ff4d7dc41ddf3da4efc93fa7f),(dv 14 (2^26) 0xba0c661556def806befc7cb000134cbe04cf4a04cf4a0064559f01760fc758b406b466bd37945f238e2fc44303f),(dv 14 (2^26) 0x10b620211114022578fc09a7e03c2773c2f985f24fab81f961802eb07fc750c5f551c0bc59ec9f6f52bfc2e2d3f)] (dm 14 14 (2^4) 0xa013604507056833602811a023172704763220118233122b1172491174011162953433920783a1407210608350900000b114621c4381a49202423b6741981010a450a5030cc03640604554d0c2023232444a931045300055b0065020636066030c5) ![(sv 21 (2^28) 0x6c70669c94e996a5278fd9fc50efb8c36664724d62a7b15a7f8c3c758ea3321ecc05ec8624d8fdeb9e106fcd9af0e39894ef51fc7027a),(sv 21 (2^28) 0x13fa3ff9367ce8692520953eb1deab0b1ff5eb1f1f263ed945194901e3d50f6dccd1967169a0e7d9ddcb28966c5483aa0b00cd16c069d2),(sv 21 (2^28) 0x38fa07a89486c1a1951d57c0a90369575740f390184a25f6b739ea8567af00b064fced28ea18866daeda2d4f308ae7393a02c5172caa8e),(sv 21 (2^28) 0x90f87d5871b64b3a8f132fc413239c6a47bc64379ad6b6982cb4619d03c8ed7f8c36b2a660b646eba6b753dc231b4c288da19d0a559306),(sv 21 (2^28) 0xbc00c4a7926ac2db40a99cea7c8ce5418226d9a807afe6dead6084ec6ae15cb64b346dfe4d09d58d3d96fe477360af6732c0f306fdc36),(sv 21 (2^28) 0x1925269a3a7534609ca007a51af14ed7affcefd8582b0afcc0b51282569ad5898f72022d2b498878df3d62458501fa28bc1025346706c6),(sv 21 (2^28) 0xff8aaf946a2c9a5db0b0345c911aacd03d6da8a2d6f135988bcc0ec63bf595064fa57882398d9d8b0b1987e42d1fef730dd93281a8152),(sv 21 (2^28) 0x74ac6b2b399a2ca3088f153a6b94cc9b1a86c0ce24a286eb4dd95e6ca8d3e8dcad8117baa642e4278c09a9f6a55ebc75c681d132600d96),(sv 21 (2^28) 0xc3e46f0a2badd3bafceeaf49d8cbfeeb5cc67572d74b98c0af79d899c4b0911c6e6a991a66ba5283c56ef2bd3dc783a5d926990efaddba),(sv 21 (2^28) 0xc670430ab540ad26cf10dd2ef2ab3a754358f2601c1fb7d2b75b382780de518d7f673c2ca4e5da2fb799070c8eb5b5f11cf1a309ce0192),(sv 21 (2^28) 0xbbef6d999b639723786c813ffcc26b04d74dd06ac30b117063920edd56bf8dc06e7b25d16980a4b49f8734676473d9b3adf96124dccc5e),(sv 21 (2^28) 0x342adeca0393ee2125f3e1b24559381667f06cf2c4dba877347833ee939079714deddc1d681ebe63b7f4c67cef5f2eb0ab90ab1336abd6),(sv 21 (2^28) 0x3bfbd948c3a86121d0a1b5329fc47c4c12b7549d0963825747dc0a855d92357745b237e8e682ab89e66310749250e36659d5632c1f8c5a),(sv 21 (2^28) 0x94d37edacf2779afa6a7539a1ef5c9a4b045f5a818f2fc31b3b949841baaed607515ebd7e7a419f4a3dc838e72ddd1a3437cfd180a3b8e)] (dv 14 (2^4) 0x6e2e2118066180) (dv 14 (2^1) 0xcbf) (dv 14 (2^2) 0xa2a2220)
 (.split 2 (-1) (.split 1 (-1) (.infeasible (sv 14 (2^12) 0x11ba0c70df85b2b52906228f)) (.infeasible (sv 14 (2^16) 0x46ca626f0c6598124b3d29d56866d22acf))) (.split 5 (-1) (.split 7 (-1) (.infeasible (sv 14 (2^20) 0x5d936d1a193597fc40105e4847266ff549efbb153f4d4de5141fc764a34bbbf)) (.split 0 (-1) (.infeasible (sv 14 (2^7) 0x8c3ea99d134762d03)) (.split 11 (-1) (.infeasible (sv 14 (2^10) 0xb9e14f34a29c06e0aa124538e1)) (.split 4 0 (.infeasible (sv 14 (2^9) 0x2d244d198794a1)) (.infeasible (sv 14 (2^16) 0xbc748665e1eb623fd097ed75cc11ee0a88d0b4e8713)))))) (.split 11 (-1) (.infeasible (sv 14 (2^16) 0x3628668739e0641be52208881ed1a324d530a3665d31)) (.split 3 (-1) (.infeasible (sv 14 (2^19) 0x3dfd6622f6488dd6eeb44d23c5837dcce6fe028fe06df442a51)) (.split 13 0 (.infeasible (sv 14 (2^13) 0x1eae28af3e24b278e6eccbde6d148d865)) (.infeasible (sv 14 (2^18) 0xaf58c55f3808cfd75ca3ef4cffc5ea8d88437d5520482fa1))))))))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b21r7ok : b21r7.Valid t21 7 := by decide +kernel
def b21r9 : LengthCase 21 18 := .normal 14
 {base := (sv 18 (2^5) 0x1282854450a142a2285), step := (dv 18 (2^4) 0x242428a42828242222), boundG := (dv 18 (2^5) 0x892244122448098400080), var := ![1,4,5,6,7,8,9,10,11,12,13,14,15,16],
  numConst := 101410109910141010909, numCoef := ![(10^19),(2*10^16),(10^15),(4*10^14),(10^13),(4*10^10),(10^9),(2*10^8),50000000,4000000,100000,20000,1000,20],
  rows := (sr 21 14 (2^6) 0xa2a44a922644a922a48a912a64b543348a15ad60a90ad50a900002ad6234cc97b262b53a850a912a4a48b912a48a922a44a91ae50951285e9d42b5eb112e48a118800aa92aa548aa952a54a92aa4c9942c48a112644a942650a93ac4c9122b4aad62a54b132a509142448a142444489142452a912a489912a48a922a44a90000485121489512148888512148800883264295221489912342950a34491124488912448912244440000000485121428912142850a1448000), right := (denseAt (2^5) 0x4e001812010500802200000080) }
 (.full 232792560 ![(dv 14 (2^26) 0x2f6853d7e8fa06625afe2d4f40c0a8dc2f0a6200885b7d29f7609c2c50078bcbf17542fce949df1199f013eb05f),(dv 14 (2^26) 0x2a2f38032a6e0830927d597e3f3b82c3c0f6dff452518037ba407dd3b7d3e579f48b2dc0222f3f52cd080a4613f),(dv 14 (2^26) 0x4ec0be180b690469d2fc13497f3e4729dc1ccbf39a5d0348adc01b65c00e63c9fa463fc084291f44c7f7cd5213f),(dv 14 (2^26) 0x4b12e7c0ccc4054c3101e7fa80b26ee82795a2029547810a5d5f16516fcd7f4ff0b2d6818bac7f212757c00e5ff),(dv 14 (2^27) 0xbfbcd803302202177bbe3c011820fdb67afbf65f016543e8e2e980658f5f904cf7f4d5508084efe0049db301bd7620),(dv 14 (2^27) 0x35113b81103f00b6120019815fe0731fc0fb68002b722fe3fa227c51418f9a2d0404cae27e81ad7fc3883d013f3a7f),(dv 14 (2^26) 0x91e3d9c4be510397f380dd46e0c9a27a1395e803ba53810014e050838fc0116c00ae38006ce3002f96a7dc5777f),(dv 14 (2^26) 0xef2adcc5887015bbe823dfac0f15e95e0c0aff10986fc61b3df14aed7c9f8cff51e35c039b5c031bf9fc255bbf),(dv 14 (2^27) 0xa71047933caff2a700fe1db22fe579e078bde15f0a5d97e347b500ad51ff8a9c0403b646002b3c98025f9e0056a900),(dv 14 (2^26) 0x3ec236165066f207c6805d35df2248d6165d9ff4105780816500405c6816ec97fd668abd7005bf400bc7cd744bf),(dv 14 (2^26) 0x3fff0bc3814e072460fe51610087747c10482004dca5fdd9fac0039e40148a65f444af80af7b20897d7fd1a377f),(dv 14 (2^26) 0xc65d17c02cc3f950307d0e14a0c16b000c68b801d6550024a2bf2b810805913205ff4d7dc41ddf3da4efc93fa7f),(dv 14 (2^26) 0xba0c661556def806befc7cb000134cbe04cf4a04cf4a0064559f01760fc758b406b466bd37945f238e2fc44303f),(dv 14 (2^26) 0x10b620211114022578fc09a7e03c2773c2f985f24fab81f961802eb07fc750c5f551c0bc59ec9f6f52bfc2e2d3f)] (dm 14 14 (2^4) 0xa013604507056833602811a023172704763220118233122b1172491174011162953433920783a1407210608350900000b114621c4381a49202423b6741981010a450a5030cc03640604554d0c2023232444a931045300055b0065020636066030c5) ![(sv 21 (2^28) 0x6c70669c94e996a5278fd9fc50efb8c36664724d62a7b15a7f8c3c758ea3321ecc05ec8624d8fdeb9e106fcd9af0e39894ef51fc7027a),(sv 21 (2^28) 0x13fa3ff9367ce8692520953eb1deab0b1ff5eb1f1f263ed945194901e3d50f6dccd1967169a0e7d9ddcb28966c5483aa0b00cd16c069d2),(sv 21 (2^28) 0x38fa07a89486c1a1951d57c0a90369575740f390184a25f6b739ea8567af00b064fced28ea18866daeda2d4f308ae7393a02c5172caa8e),(sv 21 (2^28) 0x90f87d5871b64b3a8f132fc413239c6a47bc64379ad6b6982cb4619d03c8ed7f8c36b2a660b646eba6b753dc231b4c288da19d0a559306),(sv 21 (2^28) 0xbc00c4a7926ac2db40a99cea7c8ce5418226d9a807afe6dead6084ec6ae15cb64b346dfe4d09d58d3d96fe477360af6732c0f306fdc36),(sv 21 (2^28) 0x1925269a3a7534609ca007a51af14ed7affcefd8582b0afcc0b51282569ad5898f72022d2b498878df3d62458501fa28bc1025346706c6),(sv 21 (2^28) 0xff8aaf946a2c9a5db0b0345c911aacd03d6da8a2d6f135988bcc0ec63bf595064fa57882398d9d8b0b1987e42d1fef730dd93281a8152),(sv 21 (2^28) 0x74ac6b2b399a2ca3088f153a6b94cc9b1a86c0ce24a286eb4dd95e6ca8d3e8dcad8117baa642e4278c09a9f6a55ebc75c681d132600d96),(sv 21 (2^28) 0xc3e46f0a2badd3bafceeaf49d8cbfeeb5cc67572d74b98c0af79d899c4b0911c6e6a991a66ba5283c56ef2bd3dc783a5d926990efaddba),(sv 21 (2^28) 0xc670430ab540ad26cf10dd2ef2ab3a754358f2601c1fb7d2b75b382780de518d7f673c2ca4e5da2fb799070c8eb5b5f11cf1a309ce0192),(sv 21 (2^28) 0xbbef6d999b639723786c813ffcc26b04d74dd06ac30b117063920edd56bf8dc06e7b25d16980a4b49f8734676473d9b3adf96124dccc5e),(sv 21 (2^28) 0x342adeca0393ee2125f3e1b24559381667f06cf2c4dba877347833ee939079714deddc1d681ebe63b7f4c67cef5f2eb0ab90ab1336abd6),(sv 21 (2^28) 0x3bfbd948c3a86121d0a1b5329fc47c4c12b7549d0963825747dc0a855d92357745b237e8e682ab89e66310749250e36659d5632c1f8c5a),(sv 21 (2^28) 0x94d37edacf2779afa6a7539a1ef5c9a4b045f5a818f2fc31b3b949841baaed607515ebd7e7a419f4a3dc838e72ddd1a3437cfd180a3b8e)] (dv 14 (2^4) 0x8840140c8a1244) (dv 14 (2^1) 0x3335) (dv 14 (2^3) 0x500492482)
 (.split 3 0 (.split 12 (-1) (.infeasible (sv 14 (2^20) 0x5a8035b06254a0bd51d14903a7e33e51c93dce3ae1e20751)) (.split 0 (-1) (.infeasible (sv 14 (2^16) 0xdcd51508d38d09cee20afea309f03fa39db)) (.split 2 (-1) (.infeasible (sv 14 (2^15) 0x2b34891b5015abcff79f3ac456d1f391707e1)) (.split 6 0 (.infeasible (sv 14 (2^6) 0x762ab97ade6c37)) (.infeasible (sv 14 (2^13) 0xad3f2641df4c1c98381f7a6fb171)))))) (.split 11 0 (.split 6 0 (.infeasible (sv 14 (2^14) 0x34e98ce12c1cc3deef3d589974cf66861f5e6cf)) (.split 0 0 (.split 5 (-1) (.infeasible (sv 14 (2^5) 0x7e1e5b116f8c)) (.infeasible (sv 14 (2^13) 0xccbcc4d99ce17fa17916f65cf8ea9))) (.infeasible (sv 14 (2^18) 0xcf4785f9ec281de461c4fbf0d04e135c131a560fc79)))) (.split 13 (-1) (.infeasible (sv 14 (2^18) 0x2459b0f8645f51e5866c23a6c72ed0c77e68d5e0cd860a89818f1)) (.split 5 0 (.split 8 (-1) (.infeasible (sv 14 (2^12) 0x2f4a4be45d07192f5e0e43280b6)) (.split 9 (-1) (.infeasible (sv 14 (2^10) 0x1fcaae85306f23e0aa496116)) (.split 0 0 (.infeasible (sv 14 (2^8) 0x37a0390e2124e21b)) (.infeasible (sv 14 (2^11) 0x8875af88ae95a646b5a396))))) (.infeasible (sv 14 (2^18) 0x21ca32caa7adb47044ca0a415d8fe9701ac0d0521995)))))))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b21r9ok : b21r9.Valid t21 9 := by decide +kernel
def cs21 : Fin 5 → LengthCase 21 18 := ![b21r1,b21r3,b21r5,b21r7,b21r9]
theorem classify21 (n : ℕ) (h : RemData n 21) : (n : ℤ) ∈ allowed266181 := by
 apply classify_table t21 t21ok cs21 ?_ n h
 intro i
 fin_cases i
 · exact b21r1ok
 · exact b21r3ok
 · exact b21r5ok
 · exact b21r7ok
 · exact b21r9ok
end D7Digit266181

namespace D7Digit266181
def t23 : GroupTable 23 18 := {
 trees := ![(.atom 2),(.atom 3),(.atom 4),(.atom 5),(.atom 6),(.atom 7),(.atom 8),(.atom 9),(.atom 13),(.atom 14),(.atom 16),(.atom 17),(.atom 18),(.atom 19),(.atom 21),(.join (.atom 11) (.atom 22)),(.atom 23),(.join (.atom 20) (.join (.atom 15) (.join (.atom 12) (.last))))]
 mapping := ![0,1,2,3,4,5,6,7,17,15,17,8,9,17,10,11,12,13,17,14,15,16,17]
 reps := ![2,3,4,5,6,7,8,9,13,14,16,17,18,19,21,11,23,10]
 main := 17
 tens := 16
 coefficients := ![(10^22),(10^21),(10^20),(10^19),(10^18),(10^17),(10^16),(10^15),(10^11),(10^10),(10^8),(10^7),(10^6),100000,1000,10000000000100,10,101001000010001]
}
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem t23ok : t23.Valid := by decide +kernel
def b23r1 : LengthCase 23 18 := .normal 11
 {base := (dv 18 (2^2) 0x8a228a2aa), step := ![1,1,1,1,1,1,1,3,1,2,8,1,6,1,3,2,2,1], boundG := (sv 18 (2^5) 0x451265165151949320), var := ![5,7,8,9,10,11,12,13,14,15,16],
  numConst := 11111011111011101011101, numCoef := ![(10^17),(3*10^15),(10^11),(2*10^10),(8*10^8),(10^7),6000000,100000,3000,20000000000200,20],
  rows := (sr 23 11 (2^6) 0x51828282850c141925335ab98296cbd8b468a152654a112a50a9a2a5ecd32a44a19b2668000b162894af46c9725448922c5494a112a58a91a150991a452911a2549142842102aa4a4a4a95525265491626548932c48b13ac549132a4e991aa48a122222285091114a950a932a508952854800124468532150890a0a4400323489532344852a44889222222244911100000048505051224282800), right := (denseAt (2^5) 0x230cd02949228ca21801214800040) }
 (.full 5354228880 ![(dv 11 (2^30) 0xca0960779d9dcc16e175af0b5c727ea5752e041582a03f860c0f1e604500b20bf5f101eeefd6e5495f),(dv 11 (2^31) 0x30e76a0d3b9298039d50f09762ad8012f326fc46544201cd8a6ef4a95d2be0ba8c900faf14ef88106c80),(dv 11 (2^31) 0x3d755ac17ca5e0f894893c047cef6c06ab25b00bcc96500a974dc0118a53be0711447c6657f5fc7d5c85f),(dv 11 (2^30) 0x20fe90f0099f1100e4fa3df947e677d5714ddf49faa20163d74ff23a3a6fde8565ff30539a03a419440),(dv 11 (2^30) 0x16c744b01729038270fb0a0d9289400a0503c0321c4080b85965f39ffb6fe0b61be08f33c4002252f3f),(dv 11 (2^30) 0x6e29e4f02bdae0357879606e005280f245f405442a282133f88025bffe816f3d79f5ff4b281501755f),(dv 11 (2^31) 0x2aa9cbfcc865adf89affec08a0352be37f50780dbe5ca0155606c01b61b4fe3edaf000c56ed9fa064cebf),(dv 11 (2^30) 0x17128b00c523081986c17fa093a581544ba9f4b23cd000f9e700619e3c017d39fc0890750fc73220ff),(dv 11 (2^30) 0x12ecf1ef153508818164bdf06f37681e1ba7ff007a39fdbff1f20762a937e37be25f6364dd016bf9a7f),(dv 11 (2^30) 0x3c8b8acf83f625fe6e3cbbf2a74c78016e689f2884d0015eb8a6003a4008097a2a1f185825fca5fc75f),(dv 11 (2^30) 0x2b7f61788e3aac173d60ef14d7d97d74941402d0072fd3d4829016fde0fc0af03bf0bbf5a7c36aed40)] (dm 11 11 (2^5) 0x842c5214062019692910610444501030b4402850b220a24b88c30463210e1608e8184665084a3212110003109402c20240ca0238412894c494880882508c62310000ac6b20cc1088c920485) ![(sv 23 (2^33) 0xdbcc5a4a7b195c487a51b46794438aafd3c0974e17c21b20cc1928bb16be336a3c22332dc7ac88a3253aaf499c27ee4df0b53abc93f5764d636ebd2),(sv 23 (2^33) 0x4d6a77c4063e640982f06eb58e4eafbfc376a4f01122c8a02d1c8d3cfac3c3fe40222cafcacc9ef11cf0911c06cae42a1dee3ad5168212208d5b492),(sv 23 (2^33) 0x2b19dea442be3e07a31af358754d6e2e94432f9887906ae74fc5a82c3348299cddde56c2dd59430e2a053c168f3046151040f395df94ee2439dd71d2),(sv 23 (2^33) 0x22f425bc5587fce88326e60bf9341fe57c07b31909837c467fd34f77f4992c4563a699615186d356f4b19a17d5e28ad845d29d8070a5f9e4bb017eaa),(sv 23 (2^33) 0x14982c52e969e6ca69144771337a7860470efc1d520a0adc44a7b0172db0a2dac4e9c23c9c445b8f79d2baba603c6a9e8f57b88c375bea312b6ebba),(sv 23 (2^33) 0xc9a79a514026c6ba09cbf1852176fbe359e274a092be78425c32743412ad6f30fd27a98d3c1ccb8123fe89b030a2ee378d88888f5feb463e0b89ea6),(sv 23 (2^33) 0x136faf44fe5d07788dd0efda9771ce6e65639af1272512ec57ca1a9f2c1a1b7c6ca69f72d151c6edbaa4f8ed6347a2e74e9a4abed333cae0967ad9ae),(sv 23 (2^33) 0x4514704d100479f823455ab9482b2cc44ab8544471f50dfe4410e701daa9d7de0c697c90245428199c1fb9d0410e62e25982ac5d26835e4c0cc6dde),(sv 23 (2^33) 0xda62984af043dc88a98afd594f3cb73acbaf8163d3ffeeed04ec9da94ec4406663a224aa4b1cf7df65a997099b96a284caa26cf2aa89422b304527e),(sv 23 (2^32) 0x31cbbd268736e209b150dd83b1fbb0b9a8964d34b970bd57d032f9f5d511e0d88bd24c4342869f3978f552335eccfb468d3357240f7321b6a2d6),(sv 23 (2^32) 0x1067a5e3dd7a81cb56ff989b36a5282982a9e56298eac70cd168142693adf773f969ef7116a095a4a8b02a8e5ed04bd1c0a569599ab2c597c412)] (dv 11 (2^5) 0x9c4a10c531860) (dv 11 (2^1) 0xb7) (dv 11 (2^2) 0x2085)
 (.split 4 (-1) (.infeasible (sv 11 (2^8) 0x310e4aa0bb4ac7)) (.infeasible (sv 11 (2^10) 0xdc47c4ec671c371e))))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b23r1ok : b23r1.Valid t23 1 := by decide +kernel
def b23r3 : LengthCase 23 18 := .normal 10
 {base := (sv 18 (2^3) 0xd29ad535bba5), step := (dv 18 (2^4) 0x24462c224262222222), boundG := (sv 18 (2^5) 0x2289b28b291949320), var := ![5,7,8,9,11,12,13,14,15,16],
  numConst := 10333030313013303030103, numCoef := ![(10^17),(3*10^15),(10^11),(2*10^10),(10^7),6000000,100000,3000,20000000000200,20],
  rows := (sr 23 10 (2^6) 0x28c14141430506494cd6ae52d97b168d142a4ca912a50a9a2a5ecd32a50cd9334000b162894af64b92a2449162a4a44a962a4685426469122344a922850802aa4a4a4aa92932a48b132a4cb122c4eb15244ca9323549142444445091114a950a932a44a942a40012446853214485052200323489532342952244491111112444400000485050512141400), right := (denseAt (2^6) 0x28080580104518298310000408204000100) }
 (.full 5354228880 ![(dv 10 (2^30) 0x4f050c3c15861df38337601d28ea1f37bad87d30c8ebf2a618f82d3837df2adf7cfc773f080),(dv 10 (2^30) 0x47be431d9c255b029a732bc993779f94468dfc0cb5b60a749effc14f15402b655ffdb4ca51f),(dv 10 (2^30) 0x6fcd0e29bf55d01161aec3c102de00794aefc10357e03b023380aa280003072647c1878d80),(dv 10 (2^30) 0x85c8dc1c971462f37c623c0a52a89f3ac54aff29a6f002b5f047da28701f16da167d6534ce0),(dv 10 (2^30) 0x3ee5a3cf48309f02ec6afcfa128e00b5e77fc7c73060d02dd8fc7b84dbf4d0642fc688df00),(dv 10 (2^30) 0x1382e1e6aac9af777cb4bd3eb447f4d7e3b7d1c59b60269c0880d311fc05894ec7c8b9ae7f),(dv 10 (2^30) 0xed007881a2253bf129f827d338211f2becaafc6ba7d8054176480e1fadbf4e8d76806332380),(dv 10 (2^30) 0x3f5849d475138f36b1fcbcb5055401bd7ee000e9e9df311f5c824caf79f8eca3d0048d0aa0),(dv 10 (2^30) 0xadfd85e238eab05cf583bc535f65f5d250500b401cbf16fde0fc0af03bf0bbf5a7c36aed40),(dv 10 (2^29) 0x13d13fde3c2737f02df5a0097b670261c2341b9627406abc4c029c6ee7c22fca3fa50369f)] (dm 10 10 (2^5) 0x200c0728493dc8e99d84094aa395aa18c078028600c6801c2019e222810258907021016a5a0198031c000238861b8e24152202061688a142c002042933de1) ![(sv 23 (2^33) 0x478c37c2e2cdf5f9bf33349908d3b398c96317c07431adee5c5976f646ca796e522062ab4c84e28147419174f21ceb1040afab09b0b99e4fa42e042),(sv 23 (2^33) 0x10612fe4cd7da1ffa1c48aa410ca94561c8c7fd287566ff818d1819ee1fae126a2365ff6114847fca16f68319237ee6c524f80b914229223fa60995e),(sv 23 (2^33) 0xeaee7c6d411f889fb33313d39fd9747521f8d49f1ac6bf94d21d07eeecd856aaba4305f3864a3d3a84eaf429e54e1816869ac48a47ebe3970938b2),(sv 23 (2^33) 0xd652e1cabbd37f497c66f58d48d62725c4123ae5d5c5c4a1f474b51fc8c6a16d6569137901f51ea7025d940dd5f92aa9c1657c17de2db6257adbe02),(sv 23 (2^33) 0x3ebb8fc2cdd3947825c38c297a424440c2361fe4f235ae95dccafcb45bc5f0747ea94fd8af4d3d21c45d80018d73e2e4026e2a6772999e47bdee3d2),(sv 23 (2^33) 0x53c35853e416727a1a3a70fd690d9ea5419dc3de7061e14b9474c115acb10a8d3fe87bab698c47f6725dc022eaa5660c93def8083147222e94fdd0e),(sv 23 (2^33) 0x3b8487c2a32f57f90ea890ab259e518a44b5d65439e91cf2fc9603f1a3b1dda751e164f5d50cd3d2e19fcd44c4afea37db1d2a4ea9f6ae1d7c82942),(sv 23 (2^33) 0x2bb065d01c439579f283fad710d541f95df44940b9e31cb06d3538a5d6c2d1617d255707ce04dcfca6a0aa35efec73ee1a4c6ce6fd42520132c5632),(sv 23 (2^33) 0x20cf4bc3dd7a81c9c62ba76d32bbb8c1cd5d1b4db5febb9b34e75a9b5ba7bb563427d8a725ec7d21a968b5c9eef3738295162bd66f2bf618d9e084e),(sv 23 (2^32) 0x7e4dd3269d9eda89dbfca67bcc3436f1100fe466bdc56bc7c4558e63518a58c48851210bf2d33c456acf86fd177b64241d625278ff90b12a6fee)] (dv 10 (2^5) 0x262d10e210ca) (dv 10 (2^1) 0x8c) (sv 10 (2^2) 0x505)
 (.infeasible (sv 10 (2^9) 0x2459b94e3d4)))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b23r3ok : b23r3.Valid t23 3 := by decide +kernel
def b23r5 : LengthCase 23 18 := .normal 9
 {base := (sv 18 (2^4) 0x2a2a5554a4d551525), step := (dv 18 (2^3) 0x149924a2c92492), boundG := (sv 18 (2^5) 0x1144995291949320), var := ![5,7,8,9,11,13,14,15,16],
  numConst := 12105052515015505052105, numCoef := ![(10^17),(3*10^15),(10^11),(2*10^10),(10^7),100000,3000,20000000000200,20],
  rows := (sr 23 9 (2^6) 0x518283050c141925335ca5b2f62d1a2854a912a50a9a2a5ecd52866c99a000b162897b25c9512248b152a44a962a468542648911a25491428402aa4a549552526549162a4cb122c4eb152454991aa48a1222245091114a950a952254a1520012446850a24282910032348951a14a9122248889112444400001214142890a0a00), right := (denseAt (2^5) 0x63c49019816010600800200000000) }
 (.full 5354228880 ![(dv 9 (2^29) 0x453642f54a079034cb0f02cbb07bf751df7f150748050a089818dfe900af03abf),(dv 9 (2^30) 0xf379ab021da5400cd3943f11760500c0b781f904c0f001fe18ff1fa60581eb79260),(dv 9 (2^30) 0x3df9ca71b31e13da007cef745eeb00572d61f9d413c80730ca803782be00d95511f),(dv 9 (2^30) 0xb051e18033548c27d08a4f1588148148e5e40557366816a53fa00f172c7c42daaff),(dv 9 (2^30) 0x993f568091ce7bce49c8cf8b0b90fc1c56b000c2ad57c12e601f79f024803047600),(dv 9 (2^30) 0x54efabf12d085fcc77a9001af16bfcf8aaf1fc5aa34fcc6fd4a01b4670fc4675bbf),(dv 9 (2^30) 0x2ef432a029774380d9b78bf2953330064b0a3f49445900da0515f3722087c6999ac0),(dv 9 (2^29) 0xe0b1fb829f989835300f43d068000e08dfa08baa7e0288c8e82a9e8d401211640),(dv 9 (2^30) 0x2b7f61788e3aac173d60ef14d7d97cb401cbf16fde0fc0af03bf0bbf5a7c36aed40)] (dm 9 9 (2^6) 0x77891801c718120e28e30521209800000700714d20d24e4554063081491c21c96011011c538268b1032cd39300730d0c70422c430090420e34939214d) ![(sv 23 (2^33) 0x34811a29afa0d5245ed26e4783308b0bb2cba5a21ce79dd1525085efeb5eaa835bb32fe4fdfa077f0030cff182b6a9a2f9f1ba1631afc92),(sv 23 (2^33) 0x937124e85aaa50e42b0e8169a4b53bfbf0c19af0ebb8cb052e2028e9d25506d461347d7f2a2a94b7b7b4524cc17a29b93af756366cdd276),(sv 23 (2^33) 0x41331f24e683329cb2a26568c9d0f94ae36ab20cdc271764fa5885b2174f73e73651444b951a5613b4fac803532fda5b1796fa1c209e042),(sv 23 (2^33) 0x140e68276d4f041cae450d0e9096d8a9a5aa03781c957f55a66ad224344495dc0fd2adc3ff062446f36b424d1fef9b3b94235a17aa8b5fe),(sv 23 (2^33) 0xe7bcfe0e54cc71d21d45512c7b5d2c8638d1cd8585b0f4c7638d375c8cbdb2e3d11aaca9e0e1f70e7ebcceeab1bc926fd16c601433744a),(sv 23 (2^33) 0x1523522848b70ae44bf0a833a2422708ea5cc0041bcd97ba62705688b2d0dae8fc908383e08e35594818536d2e2b389042dfa63a0916e62),(sv 23 (2^32) 0x1fae19e304e4b80b184b26c7bb3c944b0d0502eae3c5fb33c9c4d897bfdfa51eba580ee71e99f6fc458ed29cfa3ac0c4ec100bbc1852),(sv 23 (2^33) 0x56b9de095fef4453c5819fac81653c130c2f6db2c7c08dc06445733c7cb1c018e1157424b423ac439d3cb2f3282cc8d88195e1c36344de),(sv 23 (2^33) 0x1067a5e1eebd40e4e315d3b6989ff5192d9c3e7498790e8896024390b5ce1c20229085f564662266b0c1517c1f6d2c173de1162215b2f26)] (dv 9 (2^5) 0x919d8750d16) (dv 9 (2^1) 0x6) (dv 9 (2^1) 0x2)
 (.infeasible (sv 9 (2^4) 0x2274)))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b23r5ok : b23r5.Valid t23 5 := by decide +kernel
def b23r7 : LengthCase 23 18 := .normal 10
 {base := (dv 18 (2^4) 0xe022020e202e024622), step := (dv 18 (2^4) 0x24462c224262222222), boundG := (sv 18 (2^5) 0x2289328b291949320), var := ![5,7,8,9,11,12,13,14,15,16],
  numConst := 11321071717017701071107, numCoef := ![(10^17),(3*10^15),(10^11),(2*10^10),(10^7),6000000,100000,3000,20000000000200,20],
  rows := (sr 23 10 (2^6) 0x28c14141430506494cd6ae52d97b168d142a4ca912a50a9a2a5ecd32a50cd9334000b162894af64b92a2449162a4a44a962a4685426469122344a922850802aa4a4a4aa92932a48b132a4cb122c4eb15244ca9323549142444445091114a950a932a44a942a40012446853214485052200323489532342952244491111112444400000485050512141400), right := (denseAt (2^6) 0x8110980694508518088400088208000080) }
 (.full 5354228880 ![(dv 10 (2^30) 0x4f050c3c15861df38337601d28ea1f37bad87d30c8ebf2a618f82d3837df2adf7cfc773f080),(dv 10 (2^30) 0x47be431d9c255b029a732bc993779f94468dfc0cb5b60a749effc14f15402b655ffdb4ca51f),(dv 10 (2^30) 0x6fcd0e29bf55d01161aec3c102de00794aefc10357e03b023380aa280003072647c1878d80),(dv 10 (2^30) 0x85c8dc1c971462f37c623c0a52a89f3ac54aff29a6f002b5f047da28701f16da167d6534ce0),(dv 10 (2^30) 0x3ee5a3cf48309f02ec6afcfa128e00b5e77fc7c73060d02dd8fc7b84dbf4d0642fc688df00),(dv 10 (2^30) 0x1382e1e6aac9af777cb4bd3eb447f4d7e3b7d1c59b60269c0880d311fc05894ec7c8b9ae7f),(dv 10 (2^30) 0xed007881a2253bf129f827d338211f2becaafc6ba7d8054176480e1fadbf4e8d76806332380),(dv 10 (2^30) 0x3f5849d475138f36b1fcbcb5055401bd7ee000e9e9df311f5c824caf79f8eca3d0048d0aa0),(dv 10 (2^30) 0xadfd85e238eab05cf583bc535f65f5d250500b401cbf16fde0fc0af03bf0bbf5a7c36aed40),(dv 10 (2^29) 0x13d13fde3c2737f02df5a0097b670261c2341b9627406abc4c029c6ee7c22fca3fa50369f)] (dm 10 10 (2^5) 0x200c0728493dc8e99d84094aa395aa18c078028600c6801c2019e222810258907021016a5a0198031c000238861b8e24152202061688a142c002042933de1) ![(sv 23 (2^33) 0x478c37c2e2cdf5f9bf33349908d3b398c96317c07431adee5c5976f646ca796e522062ab4c84e28147419174f21ceb1040afab09b0b99e4fa42e042),(sv 23 (2^33) 0x10612fe4cd7da1ffa1c48aa410ca94561c8c7fd287566ff818d1819ee1fae126a2365ff6114847fca16f68319237ee6c524f80b914229223fa60995e),(sv 23 (2^33) 0xeaee7c6d411f889fb33313d39fd9747521f8d49f1ac6bf94d21d07eeecd856aaba4305f3864a3d3a84eaf429e54e1816869ac48a47ebe3970938b2),(sv 23 (2^33) 0xd652e1cabbd37f497c66f58d48d62725c4123ae5d5c5c4a1f474b51fc8c6a16d6569137901f51ea7025d940dd5f92aa9c1657c17de2db6257adbe02),(sv 23 (2^33) 0x3ebb8fc2cdd3947825c38c297a424440c2361fe4f235ae95dccafcb45bc5f0747ea94fd8af4d3d21c45d80018d73e2e4026e2a6772999e47bdee3d2),(sv 23 (2^33) 0x53c35853e416727a1a3a70fd690d9ea5419dc3de7061e14b9474c115acb10a8d3fe87bab698c47f6725dc022eaa5660c93def8083147222e94fdd0e),(sv 23 (2^33) 0x3b8487c2a32f57f90ea890ab259e518a44b5d65439e91cf2fc9603f1a3b1dda751e164f5d50cd3d2e19fcd44c4afea37db1d2a4ea9f6ae1d7c82942),(sv 23 (2^33) 0x2bb065d01c439579f283fad710d541f95df44940b9e31cb06d3538a5d6c2d1617d255707ce04dcfca6a0aa35efec73ee1a4c6ce6fd42520132c5632),(sv 23 (2^33) 0x20cf4bc3dd7a81c9c62ba76d32bbb8c1cd5d1b4db5febb9b34e75a9b5ba7bb563427d8a725ec7d21a968b5c9eef3738295162bd66f2bf618d9e084e),(sv 23 (2^32) 0x7e4dd3269d9eda89dbfca67bcc3436f1100fe466bdc56bc7c4558e63518a58c48851210bf2d33c456acf86fd177b64241d625278ff90b12a6fee)] (dv 10 (2^4) 0x251e749eea) (dv 10 (2^1) 0x10) (dv 10 (2^2) 0x122)
 (.infeasible (sv 10 (2^4) 0x2a1e)))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b23r7ok : b23r7.Valid t23 7 := by decide +kernel
def b23r9 : LengthCase 23 18 := .normal 11
 {base := (sv 18 (2^5) 0x942868514146a2285), step := ![1,1,1,1,1,1,1,3,1,2,8,1,6,1,3,2,2,1], boundG := (sv 18 (2^5) 0x451365165151949320), var := ![5,7,8,9,10,11,12,13,14,15,16],
  numConst := 10143010919019103090109, numCoef := ![(10^17),(3*10^15),(10^11),(2*10^10),(8*10^8),(10^7),6000000,100000,3000,20000000000200,20],
  rows := (sr 23 11 (2^6) 0x51828282850c141925335ab98296cbd8b468a152654a112a50a9a2a5ecd32a44a19b2668000b162894af46c9725448922c5494a112a58a91a150991a452911a2549142842102aa4a4a4a95525265491626548932c48b13ac549132a4e991aa48a122222285091114a950a932a508952854800124468532150890a0a4400323489532344852a44889222222244911100000048505051224282800), right := (denseAt (2^5) 0x2140a00c8a2288c2000120c800040) }
 (.gap 5354228880 (dv 11 (2^30) 0x2b7f61788e3aac173d60ef14d7d97d74941402d0072fd3d4829016fde0fc0af03bf0bbf5a7c36aed40) (dv 11 (2^4) 0x61ac7610c72) (sv 23 (2^32) 0x1067a5e3dd7a81cb56ff989b36a5282982a9e56298eac70cd168142693adf773f969ef7116a095a4a8b02a8e5ed04bd1c0a569599ab2c597c412) 1)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b23r9ok : b23r9.Valid t23 9 := by decide +kernel
def cs23 : Fin 5 → LengthCase 23 18 := ![b23r1,b23r3,b23r5,b23r7,b23r9]
theorem classify23 (n : ℕ) (h : RemData n 23) : (n : ℤ) ∈ allowed266181 := by
 apply classify_table t23 t23ok cs23 ?_ n h
 intro i
 fin_cases i
 · exact b23r1ok
 · exact b23r3ok
 · exact b23r5ok
 · exact b23r7ok
 · exact b23r9ok
end D7Digit266181

namespace D7Digit266181
def t25 : GroupTable 25 20 := {
 trees := ![(.atom 2),(.atom 3),(.atom 4),(.atom 5),(.atom 6),(.atom 7),(.atom 8),(.atom 9),(.atom 14),(.atom 15),(.atom 16),(.atom 17),(.atom 18),(.atom 19),(.atom 21),(.join (.atom 11) (.atom 22)),(.atom 23),(.join (.atom 12) (.atom 24)),(.atom 25),(.join (.atom 20) (.join (.atom 13) (.last)))]
 mapping := ![0,1,2,3,4,5,6,7,19,15,17,19,8,9,10,11,12,13,19,14,15,16,17,18,19]
 reps := ![2,3,4,5,6,7,8,9,14,15,16,17,18,19,21,11,23,12,25,10]
 main := 19
 tens := 18
 coefficients := ![(10^24),(10^23),(10^22),(10^21),(10^20),(10^19),(10^18),(10^17),(10^12),(10^11),(10^10),(10^9),(10^8),(10^7),100000,1000000000010000,1000,100000000000100,10,10010000001000001]
}
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem t25ok : t25.Valid := by decide +kernel
def b25r1 : LengthCase 25 20 := .normal 15
 {base := (sv 20 (2^4) 0x2e4a28514a51452945), step := (dv 20 (2^4) 0x2282422428a428242222), boundG := (dv 20 (2^5) 0x9244a48910488098400080), var := ![1,4,5,6,7,8,9,10,11,12,13,14,15,16,17],
  numConst := 1011101011111110101010161, numCoef := ![(10^23),(2*10^20),(10^19),(4*10^18),(10^17),(2*10^12),(5*10^11),(4*10^10),(10^9),(2*10^8),(10^7),100000,2000000000020000,1000,400000000000400],
  rows := (sr 25 15 (2^6) 0x14589122a64b1634449122a64910000460c183050c182850c183050c15aa535c91a32648d8ad6a9952854d152a44a922644a922a44a912d5ac952b5ac15a2669152b66800042c528d72f64c56ae449152a46a152454a92922e44a922a44a93ae5e992af4ca17a954a57284a90818802aa54a952554a91552a54955224c9962a48991244c48a922c4eb1224549562c4e892245495224489122450912285091224509142a52a95225491322549152254800042148850a242912a24442890a000881264c951a44c892224a911244a8922448911244889124489111000000004850a142890a144890a142890000), right := (denseAt (2^6) 0xca10a2850019c800288310480200184000080) }
 (.constant 26771144400 (sv 25 (2^2) 0x2800000) 21416915520)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b25r1ok : b25r1.Valid t25 1 := by decide +kernel
def b25r3 : LengthCase 25 20 := .normal 15
 {base := (sv 20 (2^5) 0x6c2685051a68a3429a685), step := (dv 20 (2^4) 0x2282422428a428242222), boundG := (dv 20 (2^5) 0x5244a48908488098400080), var := ![1,4,5,6,7,8,9,10,11,12,13,14,15,16,17],
  numConst := 1033103031331330103010383, numCoef := ![(10^23),(2*10^20),(10^19),(4*10^18),(10^17),(2*10^12),(5*10^11),(4*10^10),(10^9),(2*10^8),(10^7),100000,2000000000020000,1000,400000000000400],
  rows := (sr 25 15 (2^6) 0x14589122a64b1634449122a64910000460c183050c182850c183050c15aa535c91a32648d8ad6a9952854d152a44a922644a922a44a912d5ac952b5ac15a2669152b66800042c528d72f64c56ae449152a46a152454a92922e44a922a44a93ae5e992af4ca17a954a57284a90818802aa54a952554a91552a54955224c9962a48991244c48a922c4eb1224549562c4e892245495224489122450912285091224509142a52a95225491322549152254800042148850a242912a24442890a000881264c951a44c892224a911244a8922448911244889124489111000000004850a142890a144890a142890000), right := (denseAt (2^5) 0xc021581021062284620407204400040) }
 (.full 26771144400 ![(dv 15 (2^33) 0x10bf4cd40ee63bc0055dfa480b593de500f5256bfcd3e78efe5fff51402aabb4c000be9f38147c485401ca501ff28ff130f85be45d81370a6a8067861020),(dv 15 (2^33) 0x5220ed411fdc61ff03af9a200460db0f96f4b3efdb0ea6a818eac441fc0b12b30078fded00f1fbda00b1272f1f55bea66795b2a37fc804f633ea3d6043f),(dv 15 (2^32) 0xccd7dfd0a2a344201232660066ba53df42cd44ff07b29b00267d0700382626cf5ffaba4047fe045f9652d640c07f24ef58a54c6032b9bdffa82cd500),(dv 15 (2^33) 0x2c35abd3ce8c84c1eda70ff0064dd5e4fb439019fc2ab5f5c050f35d3f8ceef0fc31bf7170217a625bef093737f1877498f9a6801b827e08d0fe3bd86f40),(dv 15 (2^33) 0x3659b36bd00457e4028042720289113b0793d5e67caf7d2bbee622db1f5a777c202185b2d808f0c1dfe185fbbe02c3bc6b81acc299015061f0c038422f60),(dv 15 (2^33) 0x1331948fc80371ebedff58220340f67a033835da024e486d40b679066052a17aa00f73d687c71666b803043fb3f09d45ab810351d6fca1ad73fe049eef40),(dv 15 (2^33) 0x2c71c8e429040d79e7adbc520174f638fc04051880ef846e402fd2f1bf348e487c1d4869400193b4d40896b429f00419da79cd093e7c33432b3e321e45ff),(dv 15 (2^33) 0x37d3e9afc1772903e6e6cc640a9ec1c1fb7c8a487c90ce2440c92b703f3bae79d828934c70052a71500aae01dbf27ceb5181543d388224d3d43e1601d360),(dv 15 (2^33) 0xff39800bfca795f4d1a128012b5d9901a4ad4f7d5aff1a8070dd2d1f12eaed741281582813fa6d5becd8d75bf2130e7cf8f7ffbe80ff781f3e27ecb3ff),(dv 15 (2^33) 0x98d92cc12edf315f1f5f6e7f80926c2f95dd5cffc9f976b806af540002b2c5223a520c837c1ba972001139b77f0a1662a00c9bfb4806e1746be87cd2940),(dv 15 (2^33) 0x19ac8793c31dc0ffebea70e3f7152bc6f90b798900ecad4e7f1c5ea2008429885f9c2bf4efc0a533cc053a7cbc04d6cac3027cab99024fd83b405e651fe0),(dv 15 (2^33) 0x6676afdbd0a87c33e63571da01e0706201a537d5fc05a6d9c0d750c07f694a2b3006cecc3fc56171640056387601320655804961027dadd97abe139f5a1f),(dv 15 (2^33) 0x1eab7f33c0c71e9c0573af1df3ae3b53f96f06ca00d3a251fe4bd09b2020748f678362986fc6c530dfe38d372df68918cb049b8d23016a155bfe62bbf09f),(dv 15 (2^33) 0x11e2d98bc161370c0d7cd7bbf066d09afc2a079d003bb9f100034e34201bc10f4fa87d5a77c4fe8d5fe2a23737f2bb8c79002562437cea0a998001eae7e0),(dv 15 (2^32) 0x8e8e915f5a98da4f4d32895f12d85100b4d5dc2034144360ef898240856ad1973cf148203c2b7dbf2e71db1f54cea1df0fefe2000ecd09c02e101a1f)] (sm 15 15 (2^5) 0x1e1a64912477450d72453c744b159257065a61497490c72451448a2924ca39e7a649248e78e38aa8e48ea8e3b298a78a3c51472551493d324f4450e286247243a268669ef963963468e8871491cf5594c91c34495c324d14b3a2928922aa245194510d44033cd1d90c964735134d0514b2e8b25a658e58089a78d327ba6416112c92e89ab83452c2ab8e699) ![(sv 25 (2^35) 0x12065eb08a64aa20bca07f36a9a3701c13a6e9902ed5f5850c8f4bd17e9f759f156b3ae0119b13dc217deb0f6057cc9a63bf6e634f45d416fa36991aea94a13b3b4eeb67a26d77ef4846c0f98782c4283e96),(sv 25 (2^35) 0xec6f3bb0730cd5357e3e9fc759f859a0136e2d78ae47d64bc1489f0cb388eb9af6b108718deeb65c5389e5698140aab2125016ce7a8f84e365b2b5e770be25937813e92844d2bb988124b5b40945da55e66),(sv 25 (2^35) 0xd4044a0a003c25bd3532d87f5eccad436866a55e764b1d67a0bd999f7159498153e57f9a8f226bb30096e2ef78696ead8b58461158faebffd0794617c0286a93353c62cd6c2375e9c119aa398c58abe9be),(sv 25 (2^35) 0x8d701b86af08b03f83289645fa263c77e34ec34c6632d8cc767d93369d8cbd16088702554404a8c513a3952821a55ea7f2133ba1cdfbbce492eeb52efac710b0d051eecb03097741cafac5b5998e46354ea),(sv 25 (2^35) 0xee3d4652aefb9c91c6cc2749c2364583244ec186c75d766d57e367b36c7914994f50f08f5abf8ce9f56ffcdc5b20d6c407f701dd00ed95983c0bf3427ff5c49790f392a8ce7cea4bae80dc43c8e7e5f8aca),(sv 25 (2^35) 0x4052bb07f727af843259073f602a933b122a43df8c599ac50e4b77585f0e787acc79b5f13a5ed70233571f2c41b865d5effb950b33778efde664d1b830cdfeda182b72ac8564b24b967db588d93c442a6da),(sv 25 (2^35) 0x88d50b07678bea9deef4190be5f57e5a6c32143306db39978b55c33713d929f5523a5925680f1c93b3ea4db015588bd49ff0f8dcffcb6780ce31d588ac794ad16e5862196d25b208ce9f32f878ae78dc6f6),(sv 25 (2^35) 0x7a52b162e953229d0a7c7a848438777c84bebfa11ea9fa7209d2af8159d84cdbbf3bc0f74890410850b329e373ae83916777ed7db2f78cf0fa1b50c4b0d9148ce5a491ddd05fd63ce2f0489858ab3249f06),(sv 25 (2^35) 0xcf5a973236fbdecbc2e65e328829a0139bc21c83d8e13503b419d11a9852bc3526df4acd924b5c32d16777e3f7402eeae6f0125eb485622400e33632d9961caed2576acb3de4f60de38c119e69170b791ae),(sv 25 (2^35) 0xed086af961c4cf1e02b669d905e65529e74a5ebda2fb365bca27edbc216bfb7c310da1bb1c6ef4d2d5a9f10b471e500be8373211832d84e327bfd03bdf18828b024905bc279a5deecbcfbbaf1962e9e37ce),(sv 25 (2^35) 0xab54a8b2a220b96766d540faede7862c1e061f25225b1a03f316e76c294ce57844bc44f10ed9e2e79c15afaaffb1cee4c551b6d121fb32dca5ee93f018be979dad522138b94585b695406c292938c36c7ae),(sv 25 (2^35) 0x179158915acd157d7071fb371b9e4a569f89a637224b496544990ff3e52d2265b3c0ab0b16d5cd319b1c82cc681982653461242bd32c9446d0421b432d1f133b1fe2ca39b7eae6de6aa067322590cba0e822),(sv 25 (2^35) 0xeafcc4c6c9abe8fdb37d1bf362218580b3a68191516328eee41698ed1d01591c377ce192629b10eb893c43b5f350e63bcb5e2807f459835806ab0aa9a1d79a4325a2b7d53ef6b35be4e36d269884267806),(sv 25 (2^35) 0x9b064f4078a9894e464e9ab0662aaa72122a5fca6b3c7b03e37eb35b1c5668923c017b9f0ccd49f0991bd94a3f1ce0a87556d8fffa5b7f0a3bd313cd1f4184d0dabb7d4961f329abb5682eccd8c3b7088e2),(sv 25 (2^35) 0x776e2e8fe89a5813b70a6c404837d3cbe6f6c50d3f7df17f57e41f8961937910d58d443dba5a69a87283b296b97037e466364b72978108bbf564350ce71d87b4318f8d4941fcfc1cc4d48f5928959577fea)] (dv 15 (2^4) 0x1a0a84822476344) (dv 15 (2^2) 0x1455d5cd) (dv 15 (2^2) 0x22aaaaa)
 (.split 1 (-1) (.split 11 (-1) (.infeasible (sv 15 (2^23) 0x245a16cd4b79c1699841814e40214021380be32128a0c00fe08061208557906e371298e07068007)) (.split 13 (-1) (.infeasible (sv 15 (2^23) 0x14990d5004e7e46757fdfd242d94ad299299e346ef2f9596e0861eed6d7de235faf995a31364a0f)) (.infeasible (sv 15 (2^19) 0x67d2291a84472b3c9f9b216c393ecb91429942a9f6e207122cf4398138d8f)))) (.split 5 (-1) (.split 3 (-1) (.infeasible (sv 15 (2^20) 0x35af7c594a904501334899046928cd6258b1be1cab2947a7ec8fe1)) (.split 10 (-1) (.infeasible (sv 15 (2^18) 0x1966ac373843d872f00c41872b29072c882770e49ab691a28a1099)) (.split 13 (-1) (.infeasible (sv 15 (2^19) 0x73933234b38053cd9748a9104880f45a5bfc5573c36eba0272e267c9)) (.infeasible (sv 15 (2^16) 0x394c0a82d5f12d8c8d69b302d0e9a427f245e50c248134cec7647dd))))) (.split 0 0 (.split 4 (-1) (.split 5 0 (.split 7 (-1) (.infeasible (sv 15 (2^16) 0x5c3ac3c35c0b52a63a47c1e03b7001dc25325861)) (.split 0 (-1) (.split 3 (-1) (.infeasible (sv 15 (2^19) 0x5c6cc9aad5c4ad04acd746555c3e13b027f12ace922319)) (.split 2 0 (.infeasible (sv 15 (2^13) 0x5a926d04241a06f9ce1a2bd71108c7801)) (.infeasible (sv 15 (2^11) 0x24ac20e87289e0a28578ea2559197)))) (.infeasible (sv 15 (2^18) 0x559c716f4e284577970237d42b65aec436591b2990f89316f)))) (.infeasible (sv 15 (2^19) 0x4dfdb94a48e8ba871b5490e537032513a62b1f4d12d3a109adf))) (.split 6 (-1) (.infeasible (sv 15 (2^24) 0x55547a53bf20f0a99cf0ee5547608dfe91e065b34b60467f5be0fbc109975f225ecea1)) (.split 7 (-1) (.infeasible (sv 15 (2^11) 0x79d827f83ecc7db640beedf3d1)) (.split 2 0 (.infeasible (sv 15 (2^22) 0x915219a884545e8408c2c611c51ed7bac623d339b99dfa2fec1)) (.split 0 (-1) (.infeasible (sv 15 (2^13) 0x737815268feca2d8fc371964f020898309d9)) (.infeasible (sv 15 (2^14) 0x1342d217c778e2525d8db0271e48829f227f))))))) (.split 9 (-1) (.infeasible (sv 15 (2^16) 0x5c9cd9aee57fb87f84e22595d8bc3d259e3a3128a48cd1e)) (.infeasible (sv 15 (2^22) 0x246f7f017b5276c33ed14d8466f6466c56060e7b79976c14006821e287cee887abc06f)))))))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b25r3ok : b25r3.Valid t25 3 := by decide +kernel
def b25r5 : LengthCase 25 20 := .normal 15
 {base := (sv 20 (2^4) 0xa8a285145145145), step := (dv 20 (2^4) 0x2282422428a428242222), boundG := (dv 20 (2^5) 0x9244a48910488098400080), var := ![1,4,5,6,7,8,9,10,11,12,13,14,15,16,17],
  numConst := 1010101051151010105010105, numCoef := ![(10^23),(2*10^20),(10^19),(4*10^18),(10^17),(2*10^12),(5*10^11),(4*10^10),(10^9),(2*10^8),(10^7),100000,2000000000020000,1000,400000000000400],
  rows := (sr 25 15 (2^6) 0x14589122a64b1634449122a64910000460c183050c182850c183050c15aa535c91a32648d8ad6a9952854d152a44a922644a922a44a912d5ac952b5ac15a2669152b66800042c528d72f64c56ae449152a46a152454a92922e44a922a44a93ae5e992af4ca17a954a57284a90818802aa54a952554a91552a54955224c9962a48991244c48a922c4eb1224549562c4e892245495224489122450912285091224509142a52a95225491322549152254800042148850a242912a24442890a000881264c951a44c892224a911244a8922448911244889124489111000000004850a142890a144890a142890000), right := (denseAt (2^6) 0xa0028888058c710288000200280180000100) }
 (.constant 26771144400 (sv 25 (2^2) 0x2800000) 21416915520)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b25r5ok : b25r5.Valid t25 5 := by decide +kernel
def b25r7 : LengthCase 25 20 := .normal 15
 {base := (sv 20 (2^4) 0xea5a28535253454b45), step := (dv 20 (2^4) 0x2282422428a428242222), boundG := (dv 20 (2^5) 0x5244a48908488098400080), var := ![1,4,5,6,7,8,9,10,11,12,13,14,15,16,17],
  numConst := 1032103071371230107010327, numCoef := ![(10^23),(2*10^20),(10^19),(4*10^18),(10^17),(2*10^12),(5*10^11),(4*10^10),(10^9),(2*10^8),(10^7),100000,2000000000020000,1000,400000000000400],
  rows := (sr 25 15 (2^6) 0x14589122a64b1634449122a64910000460c183050c182850c183050c15aa535c91a32648d8ad6a9952854d152a44a922644a922a44a912d5ac952b5ac15a2669152b66800042c528d72f64c56ae449152a46a152454a92922e44a922a44a93ae5e992af4ca17a954a57284a90818802aa54a952554a91552a54955224c9962a48991244c48a922c4eb1224549562c4e892245495224489122450912285091224509142a52a95225491322549152254800042148850a242912a24442890a000881264c951a44c892224a911244a8922448911244889124489111000000004850a142890a144890a142890000), right := (denseAt (2^6) 0x286a4400800218504010380408080000100) }
 (.full 26771144400 ![(dv 15 (2^33) 0x10bf4cd40ee63bc0055dfa480b593de500f5256bfcd3e78efe5fff51402aabb4c000be9f38147c485401ca501ff28ff130f85be45d81370a6a8067861020),(dv 15 (2^33) 0x5220ed411fdc61ff03af9a200460db0f96f4b3efdb0ea6a818eac441fc0b12b30078fded00f1fbda00b1272f1f55bea66795b2a37fc804f633ea3d6043f),(dv 15 (2^32) 0xccd7dfd0a2a344201232660066ba53df42cd44ff07b29b00267d0700382626cf5ffaba4047fe045f9652d640c07f24ef58a54c6032b9bdffa82cd500),(dv 15 (2^33) 0x2c35abd3ce8c84c1eda70ff0064dd5e4fb439019fc2ab5f5c050f35d3f8ceef0fc31bf7170217a625bef093737f1877498f9a6801b827e08d0fe3bd86f40),(dv 15 (2^33) 0x3659b36bd00457e4028042720289113b0793d5e67caf7d2bbee622db1f5a777c202185b2d808f0c1dfe185fbbe02c3bc6b81acc299015061f0c038422f60),(dv 15 (2^33) 0x1331948fc80371ebedff58220340f67a033835da024e486d40b679066052a17aa00f73d687c71666b803043fb3f09d45ab810351d6fca1ad73fe049eef40),(dv 15 (2^33) 0x2c71c8e429040d79e7adbc520174f638fc04051880ef846e402fd2f1bf348e487c1d4869400193b4d40896b429f00419da79cd093e7c33432b3e321e45ff),(dv 15 (2^33) 0x37d3e9afc1772903e6e6cc640a9ec1c1fb7c8a487c90ce2440c92b703f3bae79d828934c70052a71500aae01dbf27ceb5181543d388224d3d43e1601d360),(dv 15 (2^33) 0xff39800bfca795f4d1a128012b5d9901a4ad4f7d5aff1a8070dd2d1f12eaed741281582813fa6d5becd8d75bf2130e7cf8f7ffbe80ff781f3e27ecb3ff),(dv 15 (2^33) 0x98d92cc12edf315f1f5f6e7f80926c2f95dd5cffc9f976b806af540002b2c5223a520c837c1ba972001139b77f0a1662a00c9bfb4806e1746be87cd2940),(dv 15 (2^33) 0x19ac8793c31dc0ffebea70e3f7152bc6f90b798900ecad4e7f1c5ea2008429885f9c2bf4efc0a533cc053a7cbc04d6cac3027cab99024fd83b405e651fe0),(dv 15 (2^33) 0x6676afdbd0a87c33e63571da01e0706201a537d5fc05a6d9c0d750c07f694a2b3006cecc3fc56171640056387601320655804961027dadd97abe139f5a1f),(dv 15 (2^33) 0x1eab7f33c0c71e9c0573af1df3ae3b53f96f06ca00d3a251fe4bd09b2020748f678362986fc6c530dfe38d372df68918cb049b8d23016a155bfe62bbf09f),(dv 15 (2^33) 0x11e2d98bc161370c0d7cd7bbf066d09afc2a079d003bb9f100034e34201bc10f4fa87d5a77c4fe8d5fe2a23737f2bb8c79002562437cea0a998001eae7e0),(dv 15 (2^32) 0x8e8e915f5a98da4f4d32895f12d85100b4d5dc2034144360ef898240856ad1973cf148203c2b7dbf2e71db1f54cea1df0fefe2000ecd09c02e101a1f)] (sm 15 15 (2^5) 0x1e1a64912477450d72453c744b159257065a61497490c72451448a2924ca39e7a649248e78e38aa8e48ea8e3b298a78a3c51472551493d324f4450e286247243a268669ef963963468e8871491cf5594c91c34495c324d14b3a2928922aa245194510d44033cd1d90c964735134d0514b2e8b25a658e58089a78d327ba6416112c92e89ab83452c2ab8e699) ![(sv 25 (2^35) 0x12065eb08a64aa20bca07f36a9a3701c13a6e9902ed5f5850c8f4bd17e9f759f156b3ae0119b13dc217deb0f6057cc9a63bf6e634f45d416fa36991aea94a13b3b4eeb67a26d77ef4846c0f98782c4283e96),(sv 25 (2^35) 0xec6f3bb0730cd5357e3e9fc759f859a0136e2d78ae47d64bc1489f0cb388eb9af6b108718deeb65c5389e5698140aab2125016ce7a8f84e365b2b5e770be25937813e92844d2bb988124b5b40945da55e66),(sv 25 (2^35) 0xd4044a0a003c25bd3532d87f5eccad436866a55e764b1d67a0bd999f7159498153e57f9a8f226bb30096e2ef78696ead8b58461158faebffd0794617c0286a93353c62cd6c2375e9c119aa398c58abe9be),(sv 25 (2^35) 0x8d701b86af08b03f83289645fa263c77e34ec34c6632d8cc767d93369d8cbd16088702554404a8c513a3952821a55ea7f2133ba1cdfbbce492eeb52efac710b0d051eecb03097741cafac5b5998e46354ea),(sv 25 (2^35) 0xee3d4652aefb9c91c6cc2749c2364583244ec186c75d766d57e367b36c7914994f50f08f5abf8ce9f56ffcdc5b20d6c407f701dd00ed95983c0bf3427ff5c49790f392a8ce7cea4bae80dc43c8e7e5f8aca),(sv 25 (2^35) 0x4052bb07f727af843259073f602a933b122a43df8c599ac50e4b77585f0e787acc79b5f13a5ed70233571f2c41b865d5effb950b33778efde664d1b830cdfeda182b72ac8564b24b967db588d93c442a6da),(sv 25 (2^35) 0x88d50b07678bea9deef4190be5f57e5a6c32143306db39978b55c33713d929f5523a5925680f1c93b3ea4db015588bd49ff0f8dcffcb6780ce31d588ac794ad16e5862196d25b208ce9f32f878ae78dc6f6),(sv 25 (2^35) 0x7a52b162e953229d0a7c7a848438777c84bebfa11ea9fa7209d2af8159d84cdbbf3bc0f74890410850b329e373ae83916777ed7db2f78cf0fa1b50c4b0d9148ce5a491ddd05fd63ce2f0489858ab3249f06),(sv 25 (2^35) 0xcf5a973236fbdecbc2e65e328829a0139bc21c83d8e13503b419d11a9852bc3526df4acd924b5c32d16777e3f7402eeae6f0125eb485622400e33632d9961caed2576acb3de4f60de38c119e69170b791ae),(sv 25 (2^35) 0xed086af961c4cf1e02b669d905e65529e74a5ebda2fb365bca27edbc216bfb7c310da1bb1c6ef4d2d5a9f10b471e500be8373211832d84e327bfd03bdf18828b024905bc279a5deecbcfbbaf1962e9e37ce),(sv 25 (2^35) 0xab54a8b2a220b96766d540faede7862c1e061f25225b1a03f316e76c294ce57844bc44f10ed9e2e79c15afaaffb1cee4c551b6d121fb32dca5ee93f018be979dad522138b94585b695406c292938c36c7ae),(sv 25 (2^35) 0x179158915acd157d7071fb371b9e4a569f89a637224b496544990ff3e52d2265b3c0ab0b16d5cd319b1c82cc681982653461242bd32c9446d0421b432d1f133b1fe2ca39b7eae6de6aa067322590cba0e822),(sv 25 (2^35) 0xeafcc4c6c9abe8fdb37d1bf362218580b3a68191516328eee41698ed1d01591c377ce192629b10eb893c43b5f350e63bcb5e2807f459835806ab0aa9a1d79a4325a2b7d53ef6b35be4e36d269884267806),(sv 25 (2^35) 0x9b064f4078a9894e464e9ab0662aaa72122a5fca6b3c7b03e37eb35b1c5668923c017b9f0ccd49f0991bd94a3f1ce0a87556d8fffa5b7f0a3bd313cd1f4184d0dabb7d4961f329abb5682eccd8c3b7088e2),(sv 25 (2^35) 0x776e2e8fe89a5813b70a6c404837d3cbe6f6c50d3f7df17f57e41f8961937910d58d443dba5a69a87283b296b97037e466364b72978108bbf564350ce71d87b4318f8d4941fcfc1cc4d48f5928959577fea)] (dv 15 (2^5) 0x18446110e0903210466) (dv 15 (2^1) 0x47ff) (dv 15 (2^3) 0x12482894422)
 (.split 1 0 (.split 7 (-1) (.infeasible (sv 15 (2^13) 0x1879093950114fe9a09c829678dc60b5c5e7)) (.split 8 (-1) (.split 4 0 (.split 5 (-1) (.infeasible (sv 15 (2^23) 0xbc28beb3d3ca16870b4bc8a41f926677e304460d24b2909e27a0f61b377e11049f)) (.infeasible (sv 15 (2^20) 0x4e8cd471929162ddc7f2359f10060486eb0df74854b9b33c4cc262317df))) (.infeasible (sv 15 (2^22) 0x1a1215ffa104a9e2924f02ee89dd1da1dbbcd35cf7bf44e872646db1a79cc3c7))) (.split 5 (-1) (.infeasible (sv 15 (2^21) 0x9b8b231a7c626e794faaf28b84fbd311227698ce8f37093f6465ab7)) (.split 0 0 (.split 4 0 (.infeasible (sv 15 (2^15) 0x98ad052e096f287a29a825f7b197fa5d143cf)) (.infeasible (sv 15 (2^15) 0x28084099fc2eae0ff2804202e301e61ebf1c69))) (.split 4 0 (.infeasible (sv 15 (2^21) 0x58ace977cf848b208a80b53130c4480ddc4b14f935b85139ff)) (.split 9 (-1) (.infeasible (sv 15 (2^19) 0xe64a2d118f7663ef64be12278d91f3c2fac46674e091de15691)) (.infeasible (sv 15 (2^12) 0x2342e98f1720b1dc456e2758b0cc07)))))))) (.split 11 0 (.split 10 (-1) (.infeasible (sv 15 (2^21) 0xa30a5c9e9b70c3f9e142df923ebe027f34750ef0e65846628134e90486d910e32c428081)) (.split 7 0 (.infeasible (sv 15 (2^41) 0x244e24bcabf01bed89c33e1f20544a5dc4fb81b7c3701ab0022d5e5430c01eb08c42fd2989e221a76e25b420431010c18965e01849c5bf9d8add9)) (.split 6 (-1) (.infeasible (sv 15 (2^147) 0x360a852d46ac9f25a2e9cbf43af5e172d3aefc098b04df1d6fcc778c845b8a49d4b08ba87381f8c9b4a3c20de04082b93723cb3583c11608eb838d0031962cdb31f58f16fdcfdb590f54424b74d74617201dd4ad18c78a16448ca096bc28f86e30e648c6161e3befb36d27c0c2534421a41b4006f1562e98bbc3046f95b9d93219ea0edf609c62cad30603043dcc489ed4fb78cbe38e4d166d18ce6aeb1562b183c538f0156f411515c492e33ae47fb15e2dc986abed107b48f4fd713a86f0fd8827bed0ae3e8c3818fb676f154d2b73a7cf54bd8e0ad7e49438df1bb8ba1)) (.split 9 (-1) (.infeasible (sv 15 (2^20) 0x4671be25daecfc8f520588001512989ec9ffbc33cc28dab10be13c91f5e3dd31)) (.split 5 (-1) (.infeasible (sv 15 (2^38) 0x1e523ca7b2cee73ec7044ffa04d518aa7908855ea7a010536992b6f83b02be79fe182c8bd7e5536864366837ea1eef4b989901acacf41)) (.split 2 (-1) (.infeasible (sv 15 (2^12) 0x1aa83b61034c76f198b18cf4dfea49)) (.infeasible (sv 15 (2^90) 0x180c455256c6c064e6cf9a1c03695f75ffb40991fc375bd790302d1cab02e29cc8d7e90b7549a07fdb763b148283808933c0cea7f56534298fb91b80802d4f203942f3b31f08e35265147a592dfd8e3f266ddf68e591cc4c0be64be21aaaceffa9aa46da6bd059c219019d4f62972e8497a8f97813979a7781aba7861baf)))))))) (.split 10 (-1) (.split 14 (-1) (.infeasible (sv 15 (2^15) 0x728102b192cd9b1fb2ca69792184631daa7fe826519d9)) (.infeasible (sv 15 (2^19) 0x6aaf2a50bc8f23f8fe8385d37c75d84ec7ec5427c1c024464a26fde90a229))) (.infeasible (sv 15 (2^117) 0xcd587a166bc4da4ef6b86ab6dc0e44f864476abdb87207e0295349c033102d62e226c0fbade97409039f3f50108fd6b93e0eb50d756929d116d2e05037bcd99ce22f14916e53b72888d13b5ea1ff81ef3dfd0f086230950fbcaacdf1a40c78ef1be9045c91f21410fcc0d8c0f7d74afedc8ef14a55ebc1dbc4acae9881d2dc4464453e048f2c75adac03a51eb77bd80cfe036dfc234c1568337978bed347cf36b6cb3331764b6ed15b12dc752ef2b082944084b49084df9579c5bc93f5665dff))))))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b25r7ok : b25r7.Valid t25 7 := by decide +kernel
def b25r9 : LengthCase 25 20 := .normal 15
 {base := (sv 20 (2^5) 0x12a2285050a88a142a2285), step := (dv 20 (2^4) 0x2282422428a428242222), boundG := (dv 20 (2^5) 0x9244a48910488098400080), var := ![1,4,5,6,7,8,9,10,11,12,13,14,15,16,17],
  numConst := 1014101091191410109010149, numCoef := ![(10^23),(2*10^20),(10^19),(4*10^18),(10^17),(2*10^12),(5*10^11),(4*10^10),(10^9),(2*10^8),(10^7),100000,2000000000020000,1000,400000000000400],
  rows := (sr 25 15 (2^6) 0x14589122a64b1634449122a64910000460c183050c182850c183050c15aa535c91a32648d8ad6a9952854d152a44a922644a922a44a912d5ac952b5ac15a2669152b66800042c528d72f64c56ae449152a46a152454a92922e44a922a44a93ae5e992af4ca17a954a57284a90818802aa54a952554a91552a54955224c9962a48991244c48a922c4eb1224549562c4e892245495224489122450912285091224509142a52a95225491322549152254800042148850a242912a24442890a000881264c951a44c892224a911244a8922448911244889124489111000000004850a142890a144890a142890000), right := (denseAt (2^6) 0x2c2a8a9080089c198294490400208104000080) }
 (.constant 26771144400 (sv 25 (2^2) 0x2800000) 5354228880)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b25r9ok : b25r9.Valid t25 9 := by decide +kernel
def cs25 : Fin 5 → LengthCase 25 20 := ![b25r1,b25r3,b25r5,b25r7,b25r9]
theorem classify25 (n : ℕ) (h : RemData n 25) : (n : ℤ) ∈ allowed266181 := by
 apply classify_table t25 t25ok cs25 ?_ n h
 intro i
 fin_cases i
 · exact b25r1ok
 · exact b25r3ok
 · exact b25r5ok
 · exact b25r7ok
 · exact b25r9ok
end D7Digit266181

namespace D7Digit266181
def t27 : GroupTable 27 21 := {
 trees := ![(.atom 2),(.atom 3),(.atom 4),(.atom 5),(.atom 6),(.atom 7),(.atom 8),(.atom 9),(.atom 15),(.atom 16),(.atom 17),(.atom 18),(.atom 19),(.atom 21),(.join (.atom 11) (.atom 22)),(.atom 23),(.join (.atom 12) (.atom 24)),(.atom 25),(.join (.atom 13) (.atom 26)),(.atom 27),(.join (.atom 20) (.join (.atom 14) (.last)))]
 mapping := ![0,1,2,3,4,5,6,7,20,14,16,18,20,8,9,10,11,12,20,13,14,15,16,17,18,19,20]
 reps := ![2,3,4,5,6,7,8,9,15,16,17,18,19,21,11,23,12,25,13,27,10]
 main := 20
 tens := 19
 coefficients := ![(10^26),(10^25),(10^24),(10^23),(10^22),(10^21),(10^20),(10^19),(10^13),(10^12),(10^11),(10^10),(10^9),(10^7),100000000001000000,100000,10000000000010000,1000,1000000000000100,10,1000100000100000001]
}
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem t27ok : t27.Valid := by decide +kernel
def b27r1 : LengthCase 27 21 := .normal 16
 {base := (dv 21 (2^2) 0x22a288a2aa2), step := (dv 21 (2^4) 0x244a824e2428a28242222), boundG := (dv 21 (2^5) 0x4204492052448828080400080), var := ![1,4,6,7,8,9,10,11,12,13,14,15,16,17,18,19],
  numConst := 101111101111111010111011101, numCoef := ![(10^25),(2*10^22),(4*10^20),(10^19),(5*10^13),(4*10^12),(10^11),(2*10^10),(10^9),70000000,200000000002000000,100000,40000000000040000,5000,2000000000000200,20],
  rows := (sr 27 16 (2^6) 0xa30609162c5450b122870a143864b52ba66b582168cd23754d9a2a68b943848a992c4c9123854a932a68a880028c142460c183050c182860c1430688d4b3648cd14b64c99aac44ada232854d122a44a9226549112a68c112b66cd3543348a152150a900000a746891a754c592e52a152158bd1245ca152460a92922e549112a468d1234c910a748890a45cc10a748a14201880aa92a554a952a4aa95252a4aa9322449162c4650b122854a142a4e8542b48a92ac4c9122b54a932a5091424489122450912284891424528ca152948a912a489952444a900001244aa10a44e8512148951112148800110c891244a95190a548851a1428d1244489224489112448892244440000000048512242850a144850a24285120000), right := (denseAt (2^6) 0x287a40084a06804a048850c288280308308000000) }
 (.full 80313433200 ![(dv 16 (2^35) 0xb1463c80c77faec7cc1886e1020390d9df14f74bbbf4d575937c0b5b949fa1c76cd1f4669d1c3ebbe1f7afd3c1db1583695d87df10c90c24092105c240f53ac8c01f9cb9b1f),(dv 16 (2^34) 0x1b2d11c3dffb446e01ff888a01c8d45ecf0f04b5501ea20697f022b5b180c3f2f9e08c08731fceb0cb79fb7d364b017ed1ce7f382fb3582484b61df7b19acc7dd12a115f),(dv 16 (2^35) 0x78fcfb7ef05eeeee41cd1c99f810c6e862f4421a16c17a0504f823f8e90dfa0829da6016546d13ec716d5600579ea4240c3e2f9000968647002d383c67d091623d00cad929a0),(dv 16 (2^35) 0x43e65309edd5307b80f2adf7cf8b81109f023661750066b2750812d76df2fa28ebc7408f655767eb670fc8fc5d5a04f783bbc620065f731f802dda1e340c9d9f01fb1b11129f),(dv 16 (2^35) 0x23b6ab3de020a92e7c4c986f5f9f942904f2149cd400155452f7c2445efffa147a005f40711c8bf1c9b712fc2853b97024b8222df23cab52003e135927caf2e27a015902345f),(dv 16 (2^34) 0x2222f43028564e2df644ab257dcefbe84f84a4094fc4d2c143f756ebe801882974ff472eea67d294cba5f7c82141009d55101f6efa37a00cbdb11109aab77100df3b6c9f),(dv 16 (2^35) 0x33bd1850e0956e45c1a680b3880d175409f1f2f9f0811bc760200a448706f9d12e5d602b2c94f0018ff943006320624c13a49147f0e0234c004c12f31bd73054320335bd4880),(dv 16 (2^35) 0x2210d6e70148e0b34265c3dec786b0aa1700121fac40cd6b7127c31a8ebd010b149b805126955beaa1ac3dfca2600a5b948c0e9c00010a03fe7fc7313c00c5544f01b064acff),(dv 16 (2^34) 0x341c7b8e0c83a4b709172888bc2e6e0770d50b29000b16cc9dfaa0e537fd075a3cbf47023b57e5eb0287f5cee35f221b7302df4b40195fcc18505901977e75007d28b8ff),(dv 16 (2^34) 0xf4d88fbc9fd3c89fc6f403002121b9e00809b72580b3239e804d0148c8039252fe075c26f803555e99000f8e3d840140f9b9fa0adcc57cb1abc9ffaca38138261848600),(dv 16 (2^35) 0x25b6a146157c1adafca19f334004f30520f1b9c8b440804a97e7c1990cfe009d60709f2878f0c802ce9bb88043a58c2f85f7b71df2c0ad0bbe421032a7cdf96ce5f8c13fcd3f),(dv 16 (2^34) 0xd4ea6edcc416fb102eca58a3ca86e1a60cf57f717cc0945aa0254d5037c5bf244dfaa24c72821b67fcff4f06475ddb4e7fc607a4474680755345af811e57b8107d8721f),(dv 16 (2^34) 0x65dc0701c9b7cb4b0658ac11c044ba28af9a8dcaf7e9d901e20a6cef2afcadc20e3fa8edb26feafced21f381beca600d018a803b864be80322c07dfaab13cf805bd2305f),(dv 16 (2^34) 0x3da207be0c237beaf7b18d3d3c4d88b01023a7503038f7f4f7f126f5c3fd4d922a3f642a29bfd7696c04014656a39e6ce2ef9f0e88b657cc5dda33f4fcb9a67c1631c33f),(dv 16 (2^34) 0x8bab7093deada14bf62fd47300d72bb28f6a97aa3014348b18000e387a7de2b3d9bf320012c00fb82f67fa000a2a8015b38ac0014cc3800cffa3000ce3079c82b41a1ce0),(dv 16 (2^34) 0xd6d479f81c23fce5f3157d28fc15fc908035cd7e10099b311ff809e1ad0190e4105f7b2001e00671c215f18de6ea41bd99fca0400aec0008cd2f230a49d948820813db20)] (dm 16 16 (2^5) 0x708c130423180285044478c6411423105082006a184a409ce31a06351c4a30486388a358c462940628066094a260040314c502c00200a40000601c050804e201020884119549300a6118a03054528805184a701c2c1846838d0410c210803010c292044a015200a8c202105000cb090493090708da11948308c4e3084208041708230080b204a102066000c500800014060058602c0010901014221002322841) ![(sv 27 (2^37) 0x252bd0cb492c3581586a9d00b0b2ca9339d738af2b5b96a48e9dabf7b23f1fc86af4835830bab3e85a672153212b17b9929365f92d6b6e4d111599a27ad7426fe1f4798dc0e8a134f4a7e9d30840ed88f5a00250d8ce9f9514777e478672414e),(sv 27 (2^37) 0x211096f55079adb3982e37c87af986b3bf78f23e2ef179b83ad923cc625e92c790c6ebba094791299a46fe074c5be0f4d7962e4441ced89ffd7da4f2f1fc6c8bb48113b0df982346585ebd5ec76b29b00ea79f83c47b261c626863622956292),(sv 27 (2^37) 0xa6c1dddf112dc5cec8f0f142735e9359cf7b97046c3985d854f70e0d249558f274ce8490c58b6a2d969d1cac14a0715378fee072631d45d70f08601aef65ff006e39139d494942c79547caa1aeb9b01912cc3980ad4bcbf3b4a8e3aaffeee46),(sv 27 (2^37) 0x139961c46d26b6776bae7305ef1de8348c92baaf90c7366e90c036a906493276341c7e07d76397c1d193755bfaea1a0991b7383b748421ba3330227862c74a2da269ad0bdb16a09cfdb06b6fc97072eeabafecf79b7b9611157712249690c29e),(sv 27 (2^36) 0x26e2a7919221e831073e3eb11fbf4827543df37f226e325bb895ce9ea5513e73b38908b235d0c6f7ce7ce44ccef6ff8b4706fd30e99dd79f1935643f7eede3aba4e691f4062eeb0bddf5ac52b66297e75e81aaabbd3bea44110bb4bb212),(sv 27 (2^37) 0x124e2ca01532044c83c27e567c1be82121c379ea969b08009f2f2e440a49c8527aac4e1a35973856d71eacd5429efeff090734b6d45c7e7d47d5aa1a8580de5a6fbdad40e2f906f48a4e1ca3fb1dba7562713f702f00941edf7cca242001cb06),(sv 27 (2^37) 0x3a055f8ff23ba90c3ded1df48314a58984cc6a72c76a132b83dcec98e75b66470c629a2884971d28dff17510fbb5a6d019a02f8560eac93fd321c75be95d8ffc9e9456a07769c343cd4ae9c4c03599712ae5f10e5b98d6ecbef120c3722c876),(sv 27 (2^37) 0xa80714887220f525dfa5532f4c85a61b3e5372f9e60d83982fe847866610855402cc4fdcb04784f4433b5d81696d69b5e33a6379dd4afd2ba934dbb7f985da76097378b2dedc9448ee7d436ab62068321a9d34b54a9b4e02b0ed22c2fafc26e),(sv 27 (2^37) 0x2e9bc41c930a1db6afac5e1094419fc253d01b0764c3a0e9f38a5e24230c275e4fc2c2d97d0f72ca2120fc9a2a166f5331a5190f4249e2725b17ebbe01bd5b442d46757120aca3d249f309e880a6e202cad4ffe17d983966282ee2fd79f7212),(sv 27 (2^37) 0x240adaf885055e81ec3e18abc68b095de638c7e7c2ac18f9b354e4de967c3ec03c0c4023eecaf09bf67f78cb02bbd8c71b3a8f4394c173a078d93e4a5649448277af077dd6727ca475511c943a200a9a8d2c42c3da8399c9d75a0238be17db26),(sv 27 (2^37) 0x7c930f07508e96aa2271fa9f6035a21ad3842609b4de042ae8b6bb4ce1fd9c47184e1805105f1ad1749f4c9bf6205e1493423f0fc7fa7e11f17e703f0734b233f827f2445f2afac9ef1a0244a9178e7d42fdd091f5db34a325162260565e03e),(sv 27 (2^37) 0x756f0abf35d9d44952d9f40038bc364e513b665518a4e1a4f4324c42544221e4aced8c94da511eb5083b5a18549a856a6ccdb7f629b9afe09450fc68895bd17ef2456c3d6a8ac4b11325f30ca6833f2b6c368f8e459f12fd3bea24c2ca5a72),(sv 27 (2^37) 0xce2f8334b1714bed2ba9026931ce8a0e2c03ee184050fbd9b64b731e6058fb837663bbe87e4b5d6fca41cdd6617551d379841726453565bb4d2e49c6316e49948b425946cdf598c00cc6b9828c2e9b77e2f3c411fad8f5668ad360ec9bf8bce),(sv 27 (2^37) 0x23ab748f8f19f79004e2a4fcc9d658810be70ee49cf68b288e6802b4da1fb4e6aafe022122b1d63e17200562527b079d6174c621dc1d8f931b55757e8d2eca7d64b99f244070613c24d0df76aae58b788e2f7bc45ffca72a109f6628e75d61aa),(sv 27 (2^37) 0xc4745d1ab217f520f5a3477c484ab22079d6c2678af5b19989a4caf16680738e964a990a29797399564cb563400629f0d2b37178de04c3a38956f449786580a2b91f987074f7074f76deea1f859509617e52c70c40599364276ce28174526a2),(sv 27 (2^37) 0x2436f0b2b543cbba51c700c5ee8638d30e8795a7444a8f47ac46435bde692b16406c68ee98a050a98eeea7de9af53d974e9bfb438d2fd73890911e7142705b2ceda6cf3a5c47873cf17cc246192d726a45a101b6cf2e87eb271b9a1bbf6c333a)] (dv 16 (2^4) 0x20a63428a580236) (dv 16 (2^1) 0xae81) (dv 16 (2^3) 0x84412114994)
 (.split 13 (-1) (.split 7 (-1) (.infeasible (sv 16 (2^23) 0x18595688b9d3cd7a5b89013cac847bc360104314e7d90adbc5ac19649ce5e102229263c1f24c1ff)) (.split 2 1 (.split 5 0 (.infeasible (sv 16 (2^21) 0x7521c2dc02c33bb79feb0e6d2b3a980ef3895492163b1228391c0a2918bf83266f)) (.split 0 0 (.infeasible (sv 16 (2^21) 0xc30fe891f042eb2f316c84fb12f4569fc478af06c17549763c6d41f0cbbb4)) (.infeasible (sv 16 (2^20) 0x13ba68005a4d46ce2eef10df988538df4610444f64e72e1f2e670cec49e5f5a1)))) (.split 6 1 (.infeasible (sv 16 (2^19) 0x33ca211ca106a19102478727dc9cae215d3b5012e22dd2a8a9661059)) (.infeasible (sv 16 (2^21) 0xf471a2d73e45773506a9ddc92ef54aacec0bdc48bfa5946ddcc5b9dc1cd7e))))) (.split 8 0 (.split 2 1 (.split 15 (-1) (.infeasible (sv 16 (2^17) 0x577ead098b25de1ee6c77c21158b27ce08fbc03b622dfa43137)) (.split 1 0 (.infeasible (sv 16 (2^41) 0x135effc094d8ccd2bb0ea61709a5037f0c035583af924dc7b047f47aafb2f495222b63b56ef30b3fbdf9504c781d0da4ee0fe3b26d83bd64c77af)) (.split 9 (-1) (.infeasible (sv 16 (2^18) 0x3191b03316927d1f3869933420e83a52ced9e9708e8c0667)) (.infeasible (sv 16 (2^14) 0xb864fe669397915ac1e6be362994514f690a1f))))) (.infeasible (sv 16 (2^23) 0x16681688d1bb8ee28381665b860360224cd41a4d11f300d2d1e46510aebef26f25101a311227b7f))) (.split 10 (-1) (.split 5 0 (.infeasible (sv 16 (2^18) 0x4984fe86f6b9426f32d073f8a9995721258582243310849b13697)) (.infeasible (sv 16 (2^17) 0x6f4d178e6f2090c738d2442f2808d0d3e7184b8ebbba5e))) (.split 0 0 (.infeasible (sv 16 (2^21) 0x1865bcebefc9aadd76fbfb8f3cef195408106da4ec9a1721824f4f7571a6643de79)) (.split 5 0 (.infeasible (sv 16 (2^18) 0xa4c2b46df81a9146f512882201266a5e191cb6238f3c84d085b91)) (.infeasible (sv 16 (2^21) 0x2835a92327fceb07d052d1214cf8a21fd224c68ebae08859bd239d868a7dc1))))))))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b27r1ok : b27r1.Valid t27 1 := by decide +kernel
def b27r3 : LengthCase 27 21 := .normal 15
 {base := (dv 21 (2^3) 0x60b60b04361b2d82), step := (dv 21 (2^4) 0x244a82422428a28242222), boundG := (sv 21 (2^5) 0x2288a2ca8a54651458451212), var := ![1,4,6,7,8,9,10,11,12,14,15,16,17,18,19],
  numConst := 103313303131333010331033103, numCoef := ![(10^25),(2*10^22),(4*10^20),(10^19),(5*10^13),(4*10^12),(10^11),(2*10^10),(10^9),200000000002000000,100000,40000000000040000,5000,2000000000000200,20],
  rows := (sr 27 15 (2^6) 0x5183048b163450b122870a143864b52ba66b50b46691baa6cd15345ca1c2454b132448e152a4ca9a2a2001460a123060c143060a183050c1a2352cd92a296c9933558895b44650a9a2a44a9226549112a68c112b66cd6a8669142a42a152000029d1a2469d8b25ca542a42b17a248b942a48a92922e549112a468d1234c913a4448522e60853a450a101880aa92a554a952554a929525549912248b162650b122854a142a4e8542b48a962648915aa549952848a1224489142448a122450914a32854a5522549132a48895200004912a842910a242912a22242910004432244912a54c852a4428d0a14689222449122444912224891110000000048512242850a2428512142890000), right := (denseAt (2^6) 0x3070802841088050c488294210400288180000100) }
 (.full 80313433200 ![(dv 15 (2^35) 0x9b5939a401d36713f823ae113f4d863fd7e1dbba6d011c94c0afaef0230e05916ff03e3dc4a0cfd0bfe939845af70e002bcedd1402f540e280363834cf821b80b20),(dv 15 (2^34) 0x11950d0881d4bcf2bc2fe180f072515d97ec371d5bfb7aa2eb022bb8c22022d5d347c36348ce00e11a28e1ed51af5f89b1dda01346aeb5f85fd9ed805d9840ff),(dv 15 (2^34) 0x2728576f79579bc8420edca6d054e5cbf411daa5effe16225c82e8eae9df7ca6a1181c00c383f8294ea8a0fc92fbff478e1f100fcdc629f1e9bacd024432c620),(dv 15 (2^35) 0x1d53d92dc9d0c8cd81ca9438d00d7a300c0036f3c601a26aaab026e611d1f82b7db440746b457fcbe2fe7841af4bf03f1792cdc406cbac143d28d7392002b6381e0),(dv 15 (2^34) 0x1f5ec0fd0271a829fc7593343f7b71c00bd0e2c325f4f9d8bc82040ed3e0bf299a8fc770778e03fed2300004f2586001f1b61013711ca0064d7c007e754b541f),(dv 15 (2^34) 0x33ae40e4758acd804086c02e2f563e70dc0c56bbeff59f6647821c9153bf449d1b3013d4640df280a4041c07657e5f6de3c4081f61242df6ad8b750080a2bfdf),(dv 15 (2^34) 0x5c7b4a3829ac7c6bc479f9a105d49fc480e897df3f5ea15078138ab78204fa46f102554f125f5ede523dd634a235f0a0ee3182064664bf5fb2f01fc54317780),(dv 15 (2^34) 0x2608aba5890472ea3d550c22cf9aa568abcff90e3e02f45d01000d700d1f72c688e80a7ee5e6073d576e9fddf791402fc08237cc1ca3ddf1cd92737cfbdd903f),(dv 15 (2^34) 0x12973cdd097aa7637d3af27e7f75f29bebc36f63a1f2930c7480732ac380440998afc0feb578058cb91a41c28c5500c7f5e867dc3e4bc303fc5d48006d3778ff),(dv 15 (2^34) 0x1a373f24031cdaad7e1ceb32a0676cfb07da4cb6cdf4d6da31016ecf45801c67bcd817288913f60262ce80146708e0d79512581c3e63b003fd885a8024d08f80),(dv 15 (2^34) 0x7a00247065dccb60357ddb1200e85a0e416dd532bf243cdbc80fba48200a98134efd8273e8bf075a9b441ae254c1f95987048000017ed00012b128092080880),(dv 15 (2^34) 0x16235804f0a269197e515467003b4a10c3cd328b080773ef0e0051cfc95f491fef1fc9466d51f872234041a7e671dfcb3461f8043273dd02992e5400ac0641c0),(dv 15 (2^34) 0xd2bca1aff2a2c928124843f80eeb037b00169d4840672c60c0013cd0e1f2b041bffcabfc8d5f2814b43c1857baa7f70a6b0b003c3e59df2ccc3bf80ed3ec400),(dv 15 (2^35) 0x1544f7dec12f54ec6f93af27e7f3af94df5e0dbd8e87c52618e900732ac3802204cc57e03fad5e00b19723481c28c550020fe5108070f92f0c07f8ba90006d3778ff),(dv 15 (2^34) 0x5af86880651ee487e67c2a600dae4232c0f381a260191e3727cb12d7ebf25edc590007aa60c00641ee241e4f71c5f18910f381447f247f42ff2b37c2bfef6c0)] (sm 15 15 (2^5) 0x135592c31544d1e2d90d7036cb2c59a1a34caacb22473489a2cb1cba5114b1c32cd1469a4ba5861a6b9ed8b0cd1639a69e4590669b28b2cf34d15134b2c33573590a8d64522bb201d31a49a8c72c2cd2cb1cd2c33cb3c334d0cd5c48392185442f19a8925a238d3cd2cb2cd5c1b24f2289a1d7641878a89d245cd34282cd06c9a5c) ![(sv 27 (2^37) 0x18fc80fa7b376d07138728147c35fbad081e6f6da03d13bb9e6ef1f8ca628555c5bc51f7d4b2b19a22275b44a87e16a78483bf06cda51e4b6c72bf987d82e3c1093ed70904a12f6522680b6d08237b8bdd20ce4225c8bfcef2e22a08898d947a),(sv 27 (2^37) 0x2334514245122fe87deb0cef87ad3a2b54107cf25c028c709f0ec42b721327e3fff4d717e938534235c80b6452a66bfd5e235c087d9bc1f1cad3b84d1764d4559fde810d33b7c01c66c7c3e35b67be2e0c25f78fdfc99bce1e2ac227ccbe5f5a),(sv 27 (2^37) 0xe3557f67730bcc25c42ed3ad6fb68453a198ca16d5d648cb635db8d821cbc2999dc34b8bb7636ac16285ac9d7baae355e258549356c0443e79686ba7b86c91f220ec351367adcb51e1a134d99fa04a385293c0b9023ace4148c4e466fcee72a),(sv 27 (2^37) 0xd9260aa95372d81ac8e92bd05570bf68ff389a6a468abcbbed1f8db96356d62b2c53cbb1fb8570924e459576b3f05757ae01edf7d8079592c11680ea675c5a392d5d7938c7b27fd1b2f654efa27a6776aa711231a2bc5fefff95e0ac1b52ba6),(sv 27 (2^37) 0xdebc1e0fd40f54b2256bf30b132ebf76d0d2ea822c94a7ca4f5c2e77e89ae9f341cae655e7ed7a92c003ad031479edf84da26423451d508137437b0cf5055ff10e9f7938749177c0cd615049c32778bd7e8e584d805c514d380e2288fb37c26),(sv 27 (2^37) 0xeda07b5472f96e6031e216d18b8dc4e6eb6b6a2e10894338c7f0b9c5271288d1d4da46b74b011ebe8317de4c8db0c1d0d6eb8fb0c6c68752b775e8c9c625d99da8647941ba238fc758f6b38ec71c320ce25372f3f8cc4a15ea2f63d36400ffe),(sv 27 (2^37) 0x137ce575db10f73c9da24123991709b9dd049323f0259b47a36fba864e6b79260714377c4b38d94a7f4a57c41783eb3583bc3bb19dcf56aa44f2255e2262465e07ac211658521d0c29e98925589e03d5c2ec73f06109be3020fa7a215620f6da),(sv 27 (2^36) 0x2bab0dd00ae21f22e8befd0b1c08f9479869af1ef2bcd5f85707ffe59b8840b3e3a5d095b6fdcd79f0db9be2c602ce8793be4aa5edd9376da262bc670efe797f177130bedf62796d006bae90dc4dfbe8135208e7acbbb5a9f36961487a2),(sv 27 (2^37) 0xa2999a85329984ed6a68e8ffddfe827d2e80de71f242a90c0ca9f4b6a2cda3bea740cf7738f38e044cc42d55dedc9a948d4f1159c080a94afd2e6b72f97c4d568bccb42d55ffe14e0a2aad3b8d5cbca0c65b7ab996a8eb0a6c13e38200a383a),(sv 27 (2^37) 0x986492fd31b89c93f06f4b58a49fc847378eaeb76aaa8e49ff6f2d8ca4042d926f540fcd0623175eec515451fffa4f13f00189c953641bde8144fec72a7d041e7064f7131e8e5b429801fb0aa9da7f985e2f3e1f4649ef59193ce0480a799fe),(sv 27 (2^37) 0xe60ddc32942ab21471f14c3e498982f84c060e4292a291facc6d8e51633d4bcc8462fbc280f9245cb9dbb4cf3c5c9792c46e2666de60f13715230c2ceb550f58b42337485cf56850ef50278db46b0a19b6792399f0bacaa02c74e104f112d96),(sv 27 (2^37) 0x1b51c8b6c91f2c916c42691d8f67d99da7dfffe7d72cfda38756b1390e5dadac8a152b8818e711421be02ed6773e4bb98ef5ce51fe492dbe0d93694e2158c1a450981960aad621a51d697983fa9b1427a06eae179383b61844de4a13c13d492a),(sv 27 (2^37) 0x1de27b58a50a599cf1be9b7dc40d7b99a7f6a2ebd4511584c7a4fbde963a9d1bdcad1c60a49958af77661059679577e94309fdeb961191721ff216f553a444bc2b6fa13c06b9ad5ceb1c5751d90855e76de7b556ea5e8782dceefe12e1090e8e),(sv 27 (2^37) 0x13d06b56c1365a4c2a7a4925f79e19783f5218e306e5c667a8d4970d7a50b553338e32122f0376d7d8010b55f068d1c927d8128275cc6a0c79354ca80fdd44e6611f41678ffae3c4f036223d78fb6b7c45adb4562f42a5e2dc2b8a1e77a26f0e),(sv 27 (2^37) 0x1da872bea91c892e3a5706987504ab2476a5983062495d6bb971487b7e6c9f8ce055b4fa11d3586101ab9ddeba915d1759ebfebd54586010aeb197f4aad8e1695f592d766f1d0294bd84ad09b8a187b977f073677573832d5eec9e143613172e)] (sv 15 (2^4) 0xa6b5d8e6b9366) (dv 15 (2^1) 0x195) (dv 15 (2^3) 0x24900908a0)
 (.split 0 (-1) (.split 3 0 (.infeasible (sv 15 (2^20) 0x10d2e2a2019277744004a49e4f1e287ca8f21933b84c3bb07)) (.split 1 0 (.infeasible (sv 15 (2^130) 0x38bf06fe389b7dc4b7c7fb4e38a23cbf0a2fa3ef91bbea57e43a4febc90d21eea14194d4fee9aecd79574873fc0a6384fc649cc0952da59b933887256d6ad8955fbceca1a69d904ca050e117fb28177fd8173aa112a2bf5ba168a16de6a1b771003e4352c126d7e8fe37d2d17d0a687b5c8841aa432ed9554a16410a1a51838c9227093aa1e0697fe6b17d114553b8696804dfc150a95830698ecb7e50da29b3c75d3ff83580c9576afa2d2a24971eadaf1d55ff)) (.split 10 0 (.infeasible (sv 15 (2^15) 0x1b030fb23afa24d73b7fb0f8c24041d8514be)) (.split 11 0 (.infeasible (sv 15 (2^8) 0x4df63d1bc54066726d6681621)) (.split 9 0 (.infeasible (sv 15 (2^14) 0x1b2380556a97a1f3a49248fea6d105b7)) (.infeasible (sv 15 (2^18) 0x20c9f338894dede7dcae38b0b1378492a8c4857817bf))))))) (.split 10 0 (.infeasible (sv 15 (2^15) 0x30a240c93215365f5e39473f0d2ee877c46043482)) (.split 6 0 (.split 7 (-1) (.infeasible (sv 15 (2^21) 0x1b413d6386116f5792d9b9d412694b5d161073b96ab5b248e3c5ccd7)) (.infeasible (sv 15 (2^11) 0x28bc1ce105a89e5bd3a1131))) (.infeasible (sv 15 (2^20) 0x258f11096254d80f51eac4b398a8988f3a2155c2b82339bf))))))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b27r3ok : b27r3.Valid t27 3 := by decide +kernel
def b27r5 : LengthCase 27 21 := .normal 15
 {base := (sv 21 (2^4) 0x1514516a28a16a5145), step := (dv 21 (2^4) 0x244a82422428a28242222), boundG := (sv 21 (2^5) 0x2288a4ca8a54652458451212), var := ![1,4,6,7,8,9,10,11,12,14,15,16,17,18,19],
  numConst := 101015105111501010551010105, numCoef := ![(10^25),(2*10^22),(4*10^20),(10^19),(5*10^13),(4*10^12),(10^11),(2*10^10),(10^9),200000000002000000,100000,40000000000040000,5000,2000000000000200,20],
  rows := (sr 27 15 (2^6) 0x5183048b163450b122870a143864b52ba66b50b46691baa6cd15345ca1c2454b132448e152a4ca9a2a2001460a123060c143060a183050c1a2352cd92a296c9933558895b44650a9a2a44a9226549112a68c112b66cd6a8669142a42a152000029d1a2469d8b25ca542a42b17a248b942a48a92922e549112a468d1234c913a4448522e60853a450a101880aa92a554a952554a929525549912248b162650b122854a142a4e8542b48a962648915aa549952848a1224489142448a122450914a32854a5522549132a48895200004912a842910a242912a22242910004432244912a54c852a4428d0a14689222449122444912224891110000000048512242850a2428512142890000), right := (denseAt (2^6) 0x2818ca201a0a0088829000c308280180308000000) }
 (.full 80313433200 ![(dv 15 (2^35) 0x9b5939a401d36713f823ae113f4d863fd7e1dbba6d011c94c0afaef0230e05916ff03e3dc4a0cfd0bfe939845af70e002bcedd1402f540e280363834cf821b80b20),(dv 15 (2^34) 0x11950d0881d4bcf2bc2fe180f072515d97ec371d5bfb7aa2eb022bb8c22022d5d347c36348ce00e11a28e1ed51af5f89b1dda01346aeb5f85fd9ed805d9840ff),(dv 15 (2^34) 0x2728576f79579bc8420edca6d054e5cbf411daa5effe16225c82e8eae9df7ca6a1181c00c383f8294ea8a0fc92fbff478e1f100fcdc629f1e9bacd024432c620),(dv 15 (2^35) 0x1d53d92dc9d0c8cd81ca9438d00d7a300c0036f3c601a26aaab026e611d1f82b7db440746b457fcbe2fe7841af4bf03f1792cdc406cbac143d28d7392002b6381e0),(dv 15 (2^34) 0x1f5ec0fd0271a829fc7593343f7b71c00bd0e2c325f4f9d8bc82040ed3e0bf299a8fc770778e03fed2300004f2586001f1b61013711ca0064d7c007e754b541f),(dv 15 (2^34) 0x33ae40e4758acd804086c02e2f563e70dc0c56bbeff59f6647821c9153bf449d1b3013d4640df280a4041c07657e5f6de3c4081f61242df6ad8b750080a2bfdf),(dv 15 (2^34) 0x5c7b4a3829ac7c6bc479f9a105d49fc480e897df3f5ea15078138ab78204fa46f102554f125f5ede523dd634a235f0a0ee3182064664bf5fb2f01fc54317780),(dv 15 (2^34) 0x2608aba5890472ea3d550c22cf9aa568abcff90e3e02f45d01000d700d1f72c688e80a7ee5e6073d576e9fddf791402fc08237cc1ca3ddf1cd92737cfbdd903f),(dv 15 (2^34) 0x12973cdd097aa7637d3af27e7f75f29bebc36f63a1f2930c7480732ac380440998afc0feb578058cb91a41c28c5500c7f5e867dc3e4bc303fc5d48006d3778ff),(dv 15 (2^34) 0x1a373f24031cdaad7e1ceb32a0676cfb07da4cb6cdf4d6da31016ecf45801c67bcd817288913f60262ce80146708e0d79512581c3e63b003fd885a8024d08f80),(dv 15 (2^34) 0x7a00247065dccb60357ddb1200e85a0e416dd532bf243cdbc80fba48200a98134efd8273e8bf075a9b441ae254c1f95987048000017ed00012b128092080880),(dv 15 (2^34) 0x16235804f0a269197e515467003b4a10c3cd328b080773ef0e0051cfc95f491fef1fc9466d51f872234041a7e671dfcb3461f8043273dd02992e5400ac0641c0),(dv 15 (2^34) 0xd2bca1aff2a2c928124843f80eeb037b00169d4840672c60c0013cd0e1f2b041bffcabfc8d5f2814b43c1857baa7f70a6b0b003c3e59df2ccc3bf80ed3ec400),(dv 15 (2^35) 0x1544f7dec12f54ec6f93af27e7f3af94df5e0dbd8e87c52618e900732ac3802204cc57e03fad5e00b19723481c28c550020fe5108070f92f0c07f8ba90006d3778ff),(dv 15 (2^34) 0x5af86880651ee487e67c2a600dae4232c0f381a260191e3727cb12d7ebf25edc590007aa60c00641ee241e4f71c5f18910f381447f247f42ff2b37c2bfef6c0)] (sm 15 15 (2^5) 0x135592c31544d1e2d90d7036cb2c59a1a34caacb22473489a2cb1cba5114b1c32cd1469a4ba5861a6b9ed8b0cd1639a69e4590669b28b2cf34d15134b2c33573590a8d64522bb201d31a49a8c72c2cd2cb1cd2c33cb3c334d0cd5c48392185442f19a8925a238d3cd2cb2cd5c1b24f2289a1d7641878a89d245cd34282cd06c9a5c) ![(sv 27 (2^37) 0x18fc80fa7b376d07138728147c35fbad081e6f6da03d13bb9e6ef1f8ca628555c5bc51f7d4b2b19a22275b44a87e16a78483bf06cda51e4b6c72bf987d82e3c1093ed70904a12f6522680b6d08237b8bdd20ce4225c8bfcef2e22a08898d947a),(sv 27 (2^37) 0x2334514245122fe87deb0cef87ad3a2b54107cf25c028c709f0ec42b721327e3fff4d717e938534235c80b6452a66bfd5e235c087d9bc1f1cad3b84d1764d4559fde810d33b7c01c66c7c3e35b67be2e0c25f78fdfc99bce1e2ac227ccbe5f5a),(sv 27 (2^37) 0xe3557f67730bcc25c42ed3ad6fb68453a198ca16d5d648cb635db8d821cbc2999dc34b8bb7636ac16285ac9d7baae355e258549356c0443e79686ba7b86c91f220ec351367adcb51e1a134d99fa04a385293c0b9023ace4148c4e466fcee72a),(sv 27 (2^37) 0xd9260aa95372d81ac8e92bd05570bf68ff389a6a468abcbbed1f8db96356d62b2c53cbb1fb8570924e459576b3f05757ae01edf7d8079592c11680ea675c5a392d5d7938c7b27fd1b2f654efa27a6776aa711231a2bc5fefff95e0ac1b52ba6),(sv 27 (2^37) 0xdebc1e0fd40f54b2256bf30b132ebf76d0d2ea822c94a7ca4f5c2e77e89ae9f341cae655e7ed7a92c003ad031479edf84da26423451d508137437b0cf5055ff10e9f7938749177c0cd615049c32778bd7e8e584d805c514d380e2288fb37c26),(sv 27 (2^37) 0xeda07b5472f96e6031e216d18b8dc4e6eb6b6a2e10894338c7f0b9c5271288d1d4da46b74b011ebe8317de4c8db0c1d0d6eb8fb0c6c68752b775e8c9c625d99da8647941ba238fc758f6b38ec71c320ce25372f3f8cc4a15ea2f63d36400ffe),(sv 27 (2^37) 0x137ce575db10f73c9da24123991709b9dd049323f0259b47a36fba864e6b79260714377c4b38d94a7f4a57c41783eb3583bc3bb19dcf56aa44f2255e2262465e07ac211658521d0c29e98925589e03d5c2ec73f06109be3020fa7a215620f6da),(sv 27 (2^36) 0x2bab0dd00ae21f22e8befd0b1c08f9479869af1ef2bcd5f85707ffe59b8840b3e3a5d095b6fdcd79f0db9be2c602ce8793be4aa5edd9376da262bc670efe797f177130bedf62796d006bae90dc4dfbe8135208e7acbbb5a9f36961487a2),(sv 27 (2^37) 0xa2999a85329984ed6a68e8ffddfe827d2e80de71f242a90c0ca9f4b6a2cda3bea740cf7738f38e044cc42d55dedc9a948d4f1159c080a94afd2e6b72f97c4d568bccb42d55ffe14e0a2aad3b8d5cbca0c65b7ab996a8eb0a6c13e38200a383a),(sv 27 (2^37) 0x986492fd31b89c93f06f4b58a49fc847378eaeb76aaa8e49ff6f2d8ca4042d926f540fcd0623175eec515451fffa4f13f00189c953641bde8144fec72a7d041e7064f7131e8e5b429801fb0aa9da7f985e2f3e1f4649ef59193ce0480a799fe),(sv 27 (2^37) 0xe60ddc32942ab21471f14c3e498982f84c060e4292a291facc6d8e51633d4bcc8462fbc280f9245cb9dbb4cf3c5c9792c46e2666de60f13715230c2ceb550f58b42337485cf56850ef50278db46b0a19b6792399f0bacaa02c74e104f112d96),(sv 27 (2^37) 0x1b51c8b6c91f2c916c42691d8f67d99da7dfffe7d72cfda38756b1390e5dadac8a152b8818e711421be02ed6773e4bb98ef5ce51fe492dbe0d93694e2158c1a450981960aad621a51d697983fa9b1427a06eae179383b61844de4a13c13d492a),(sv 27 (2^37) 0x1de27b58a50a599cf1be9b7dc40d7b99a7f6a2ebd4511584c7a4fbde963a9d1bdcad1c60a49958af77661059679577e94309fdeb961191721ff216f553a444bc2b6fa13c06b9ad5ceb1c5751d90855e76de7b556ea5e8782dceefe12e1090e8e),(sv 27 (2^37) 0x13d06b56c1365a4c2a7a4925f79e19783f5218e306e5c667a8d4970d7a50b553338e32122f0376d7d8010b55f068d1c927d8128275cc6a0c79354ca80fdd44e6611f41678ffae3c4f036223d78fb6b7c45adb4562f42a5e2dc2b8a1e77a26f0e),(sv 27 (2^37) 0x1da872bea91c892e3a5706987504ab2476a5983062495d6bb971487b7e6c9f8ce055b4fa11d3586101ab9ddeba915d1759ebfebd54586010aeb197f4aad8e1695f592d766f1d0294bd84ad09b8a187b977f073677573832d5eec9e143613172e)] (dv 15 (2^5) 0x2084440c40916881141) (dv 15 (2^1) 0x3eaf) (dv 15 (2^2) 0xa02aa)
 (.split 2 (-1) (.infeasible (sv 15 (2^62) 0x62c6bdf13859e1e2c7d0c4fe42637064e44bf1f8c50edc18c023a5236f9a2377288203a8eb7f912af0a458ffe26f87c7697733c2d9b574aacc5736e78e76e883f8902b8eb6d133ab50982bf05c38a545464a6f7e559ec1)) (.split 8 0 (.split 7 (-1) (.infeasible (sv 15 (2^18) 0x2012f89c762b38204e040cf08c5e243a294ba2083037)) (.split 12 (-1) (.infeasible (sv 15 (2^18) 0x3ce2f0aa49bad498858818777057e00e9dd11e8c4745d6f493441)) (.infeasible (sv 15 (2^15) 0x4f935bdf1b61404b2e6791c7017b90bce095f3c77022f)))) (.infeasible (sv 15 (2^23) 0x3560c481ac1b820723c4de2bc2e5cc23324e318d4678e06912407d30f84f708d091)))))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b27r5ok : b27r5.Valid t27 5 := by decide +kernel
def b27r7 : LengthCase 27 21 := .normal 16
 {base := (sv 21 (2^4) 0x1d152d1429a93454b45), step := (dv 21 (2^4) 0x244a824e2428a28242222), boundG := (dv 21 (2^5) 0x4204292052448428080400080), var := ![1,4,6,7,8,9,10,11,12,13,14,15,16,17,18,19],
  numConst := 103210307131723010701032107, numCoef := ![(10^25),(2*10^22),(4*10^20),(10^19),(5*10^13),(4*10^12),(10^11),(2*10^10),(10^9),70000000,200000000002000000,100000,40000000000040000,5000,2000000000000200,20],
  rows := (sr 27 16 (2^6) 0xa30609162c5450b122870a143864b52ba66b582168cd23754d9a2a68b943848a992c4c9123854a932a68a880028c142460c183050c182860c1430688d4b3648cd14b64c99aac44ada232854d122a44a9226549112a68c112b66cd3543348a152150a900000a746891a754c592e52a152158bd1245ca152460a92922e549112a468d1234c910a748890a45cc10a748a14201880aa92a554a952a4aa95252a4aa9322449162c4650b122854a142a4e8542b48a92ac4c9122b54a932a5091424489122450912284891424528ca152948a912a489952444a900001244aa10a44e8512148951112148800110c891244a95190a548851a1428d1244489224489112448892244440000000048512242850a144850a24285120000), right := (denseAt (2^6) 0x30ca0a205a0500890710014188280380184000080) }
 (.full 80313433200 ![(dv 16 (2^35) 0xb1463c80c77faec7cc1886e1020390d9df14f74bbbf4d575937c0b5b949fa1c76cd1f4669d1c3ebbe1f7afd3c1db1583695d87df10c90c24092105c240f53ac8c01f9cb9b1f),(dv 16 (2^34) 0x1b2d11c3dffb446e01ff888a01c8d45ecf0f04b5501ea20697f022b5b180c3f2f9e08c08731fceb0cb79fb7d364b017ed1ce7f382fb3582484b61df7b19acc7dd12a115f),(dv 16 (2^35) 0x78fcfb7ef05eeeee41cd1c99f810c6e862f4421a16c17a0504f823f8e90dfa0829da6016546d13ec716d5600579ea4240c3e2f9000968647002d383c67d091623d00cad929a0),(dv 16 (2^35) 0x43e65309edd5307b80f2adf7cf8b81109f023661750066b2750812d76df2fa28ebc7408f655767eb670fc8fc5d5a04f783bbc620065f731f802dda1e340c9d9f01fb1b11129f),(dv 16 (2^35) 0x23b6ab3de020a92e7c4c986f5f9f942904f2149cd400155452f7c2445efffa147a005f40711c8bf1c9b712fc2853b97024b8222df23cab52003e135927caf2e27a015902345f),(dv 16 (2^34) 0x2222f43028564e2df644ab257dcefbe84f84a4094fc4d2c143f756ebe801882974ff472eea67d294cba5f7c82141009d55101f6efa37a00cbdb11109aab77100df3b6c9f),(dv 16 (2^35) 0x33bd1850e0956e45c1a680b3880d175409f1f2f9f0811bc760200a448706f9d12e5d602b2c94f0018ff943006320624c13a49147f0e0234c004c12f31bd73054320335bd4880),(dv 16 (2^35) 0x2210d6e70148e0b34265c3dec786b0aa1700121fac40cd6b7127c31a8ebd010b149b805126955beaa1ac3dfca2600a5b948c0e9c00010a03fe7fc7313c00c5544f01b064acff),(dv 16 (2^34) 0x341c7b8e0c83a4b709172888bc2e6e0770d50b29000b16cc9dfaa0e537fd075a3cbf47023b57e5eb0287f5cee35f221b7302df4b40195fcc18505901977e75007d28b8ff),(dv 16 (2^34) 0xf4d88fbc9fd3c89fc6f403002121b9e00809b72580b3239e804d0148c8039252fe075c26f803555e99000f8e3d840140f9b9fa0adcc57cb1abc9ffaca38138261848600),(dv 16 (2^35) 0x25b6a146157c1adafca19f334004f30520f1b9c8b440804a97e7c1990cfe009d60709f2878f0c802ce9bb88043a58c2f85f7b71df2c0ad0bbe421032a7cdf96ce5f8c13fcd3f),(dv 16 (2^34) 0xd4ea6edcc416fb102eca58a3ca86e1a60cf57f717cc0945aa0254d5037c5bf244dfaa24c72821b67fcff4f06475ddb4e7fc607a4474680755345af811e57b8107d8721f),(dv 16 (2^34) 0x65dc0701c9b7cb4b0658ac11c044ba28af9a8dcaf7e9d901e20a6cef2afcadc20e3fa8edb26feafced21f381beca600d018a803b864be80322c07dfaab13cf805bd2305f),(dv 16 (2^34) 0x3da207be0c237beaf7b18d3d3c4d88b01023a7503038f7f4f7f126f5c3fd4d922a3f642a29bfd7696c04014656a39e6ce2ef9f0e88b657cc5dda33f4fcb9a67c1631c33f),(dv 16 (2^34) 0x8bab7093deada14bf62fd47300d72bb28f6a97aa3014348b18000e387a7de2b3d9bf320012c00fb82f67fa000a2a8015b38ac0014cc3800cffa3000ce3079c82b41a1ce0),(dv 16 (2^34) 0xd6d479f81c23fce5f3157d28fc15fc908035cd7e10099b311ff809e1ad0190e4105f7b2001e00671c215f18de6ea41bd99fca0400aec0008cd2f230a49d948820813db20)] (dm 16 16 (2^5) 0x708c130423180285044478c6411423105082006a184a409ce31a06351c4a30486388a358c462940628066094a260040314c502c00200a40000601c050804e201020884119549300a6118a03054528805184a701c2c1846838d0410c210803010c292044a015200a8c202105000cb090493090708da11948308c4e3084208041708230080b204a102066000c500800014060058602c0010901014221002322841) ![(sv 27 (2^37) 0x252bd0cb492c3581586a9d00b0b2ca9339d738af2b5b96a48e9dabf7b23f1fc86af4835830bab3e85a672153212b17b9929365f92d6b6e4d111599a27ad7426fe1f4798dc0e8a134f4a7e9d30840ed88f5a00250d8ce9f9514777e478672414e),(sv 27 (2^37) 0x211096f55079adb3982e37c87af986b3bf78f23e2ef179b83ad923cc625e92c790c6ebba094791299a46fe074c5be0f4d7962e4441ced89ffd7da4f2f1fc6c8bb48113b0df982346585ebd5ec76b29b00ea79f83c47b261c626863622956292),(sv 27 (2^37) 0xa6c1dddf112dc5cec8f0f142735e9359cf7b97046c3985d854f70e0d249558f274ce8490c58b6a2d969d1cac14a0715378fee072631d45d70f08601aef65ff006e39139d494942c79547caa1aeb9b01912cc3980ad4bcbf3b4a8e3aaffeee46),(sv 27 (2^37) 0x139961c46d26b6776bae7305ef1de8348c92baaf90c7366e90c036a906493276341c7e07d76397c1d193755bfaea1a0991b7383b748421ba3330227862c74a2da269ad0bdb16a09cfdb06b6fc97072eeabafecf79b7b9611157712249690c29e),(sv 27 (2^36) 0x26e2a7919221e831073e3eb11fbf4827543df37f226e325bb895ce9ea5513e73b38908b235d0c6f7ce7ce44ccef6ff8b4706fd30e99dd79f1935643f7eede3aba4e691f4062eeb0bddf5ac52b66297e75e81aaabbd3bea44110bb4bb212),(sv 27 (2^37) 0x124e2ca01532044c83c27e567c1be82121c379ea969b08009f2f2e440a49c8527aac4e1a35973856d71eacd5429efeff090734b6d45c7e7d47d5aa1a8580de5a6fbdad40e2f906f48a4e1ca3fb1dba7562713f702f00941edf7cca242001cb06),(sv 27 (2^37) 0x3a055f8ff23ba90c3ded1df48314a58984cc6a72c76a132b83dcec98e75b66470c629a2884971d28dff17510fbb5a6d019a02f8560eac93fd321c75be95d8ffc9e9456a07769c343cd4ae9c4c03599712ae5f10e5b98d6ecbef120c3722c876),(sv 27 (2^37) 0xa80714887220f525dfa5532f4c85a61b3e5372f9e60d83982fe847866610855402cc4fdcb04784f4433b5d81696d69b5e33a6379dd4afd2ba934dbb7f985da76097378b2dedc9448ee7d436ab62068321a9d34b54a9b4e02b0ed22c2fafc26e),(sv 27 (2^37) 0x2e9bc41c930a1db6afac5e1094419fc253d01b0764c3a0e9f38a5e24230c275e4fc2c2d97d0f72ca2120fc9a2a166f5331a5190f4249e2725b17ebbe01bd5b442d46757120aca3d249f309e880a6e202cad4ffe17d983966282ee2fd79f7212),(sv 27 (2^37) 0x240adaf885055e81ec3e18abc68b095de638c7e7c2ac18f9b354e4de967c3ec03c0c4023eecaf09bf67f78cb02bbd8c71b3a8f4394c173a078d93e4a5649448277af077dd6727ca475511c943a200a9a8d2c42c3da8399c9d75a0238be17db26),(sv 27 (2^37) 0x7c930f07508e96aa2271fa9f6035a21ad3842609b4de042ae8b6bb4ce1fd9c47184e1805105f1ad1749f4c9bf6205e1493423f0fc7fa7e11f17e703f0734b233f827f2445f2afac9ef1a0244a9178e7d42fdd091f5db34a325162260565e03e),(sv 27 (2^37) 0x756f0abf35d9d44952d9f40038bc364e513b665518a4e1a4f4324c42544221e4aced8c94da511eb5083b5a18549a856a6ccdb7f629b9afe09450fc68895bd17ef2456c3d6a8ac4b11325f30ca6833f2b6c368f8e459f12fd3bea24c2ca5a72),(sv 27 (2^37) 0xce2f8334b1714bed2ba9026931ce8a0e2c03ee184050fbd9b64b731e6058fb837663bbe87e4b5d6fca41cdd6617551d379841726453565bb4d2e49c6316e49948b425946cdf598c00cc6b9828c2e9b77e2f3c411fad8f5668ad360ec9bf8bce),(sv 27 (2^37) 0x23ab748f8f19f79004e2a4fcc9d658810be70ee49cf68b288e6802b4da1fb4e6aafe022122b1d63e17200562527b079d6174c621dc1d8f931b55757e8d2eca7d64b99f244070613c24d0df76aae58b788e2f7bc45ffca72a109f6628e75d61aa),(sv 27 (2^37) 0xc4745d1ab217f520f5a3477c484ab22079d6c2678af5b19989a4caf16680738e964a990a29797399564cb563400629f0d2b37178de04c3a38956f449786580a2b91f987074f7074f76deea1f859509617e52c70c40599364276ce28174526a2),(sv 27 (2^37) 0x2436f0b2b543cbba51c700c5ee8638d30e8795a7444a8f47ac46435bde692b16406c68ee98a050a98eeea7de9af53d974e9bfb438d2fd73890911e7142705b2ceda6cf3a5c47873cf17cc246192d726a45a101b6cf2e87eb271b9a1bbf6c333a)] (dv 16 (2^5) 0x1b0c4900282208650024) (dv 16 (2^3) 0x41009041749) (dv 16 (2^3) 0x412490422402)
 (.split 12 (-1) (.split 15 0 (.infeasible (sv 16 (2^229) 0x31093774115959ddb9f9f6c7926b41b292e91af5ffd450fd91acd5f9f10f08a593492d3788688219ad03aef95badb7917283fe48077c39e5e7d00e7fb1ef40b161975ed550600819e019319b77ad193418b9b25e932117dd47f5e6347d64193d1d127ba41b06041c0c97186be25c8b3b219afc87ff41bcadfb0548f66fbeaa0b92ccaf2336dfa870c1a12d6e3ca16a09b9541e46e0bc2177e050c0abfefecf84840ff788c1c9bed4232926bfe43df6148f4cd3000f4794a26673c39f79ca2a21240e9e29bbb9387e4fc284d1775a693b41b368c1c9ac4276b64294b4810ab1fde348308d613e65354b89b60843218d543cd6b16266c06dcc21a84cbbab3a0a906e41fa03468ffd7d26088693097c7664e02f8f17c5deccbaf57b94b689cb0c223702e781715422d49652be34f1fd660865e9316a1a7ccb287eec4141828c5de1dc7adea11e21e39a22ccc1c70fc9d1ceac8fd6636fd769a1014d5901863f1e04d8b031cbba3798ae29a917b8765ca0b4ef3b520d9ac48c71b0747c8ab97b71247eaf28f2b1b3c01acffdae059d1f3978f49c1)) (.infeasible (sv 16 (2^25) 0xff8cf70bfb6250c8fd9174dd6c7a2128a54af8e9548fdc63d7ff3271114c7bb3f187ff3c0466690b3b324031c67))) (.split 2 (-1) (.split 5 0 (.infeasible (sv 16 (2^59) 0x7c45ff98df768c794708517bf77b9f9db76eb87ab87db2357c402c0025b8474e142ebdae2a1c9cb62908ff071a141b329217f41a1f4359cb29fa8c669588a16d6a092ded52c3460611a58a1600e8e403d23f4f)) (.split 7 0 (.split 11 0 (.split 1 (-1) (.split 15 0 (.infeasible (sv 16 (2^18) 0x42dae8bc65f389278b04ec11418e591a26691a2075d01bcd5d332ce1e)) (.infeasible (sv 16 (2^18) 0x20e2badae115cff23d2f0ff0e805243343a8bb3c8dece0d67b19e7))) (.infeasible (sv 16 (2^16) 0x2886bb9fee01100e0e6f199394bce8780d9035bd5c85c4d20871))) (.split 4 (-1) (.infeasible (sv 16 (2^16) 0x6ecb9fdfdebd28d031a40a6c527cebaa7ae1238ce3ce4d09)) (.split 14 (-1) (.infeasible (sv 16 (2^14) 0x5b1f1edc78b871d92422992277ecce14affa5e6ecceba9)) (.split 0 0 (.infeasible (sv 16 (2^12) 0x31b29cf02da18d3db98aad430ed99e44565f7)) (.split 6 (-1) (.infeasible (sv 16 (2^19) 0x5438a42de2165bf173d10c36bc80d89a48f8b50dd37b1c0171c1a66c)) (.infeasible (sv 16 (2^20) 0x54209480265706e6afe119938882d7206e9f8c73f6f223914d3388c734b52be))))))) (.split 8 (-1) (.infeasible (sv 16 (2^200) 0xe747395b9d7ebd3944bc65330e00207d33fde3e2cb4af1b00553b1bdd72b4cc6f3c55d19f2158e0b9fb9c72474876a36d80213660741c99bec9ef7604222d6bb578e7ece183fedba3792ff8ca4540bf6a6c1fb15a06255926e8acade70587de0305a45e0afdbc8a81adee5f2ba55a9004881a1ab1ccd0bbd05ede182706271482ede33e913f036ee83833b9b2ad6e407a39045f0fdcfea7ee5e0c047aac3d3d02e810ba850a1670c3ef54bc20a524ff30e3e41c3e3bcd713e98819baa3d652207b2da400bdff8af009b6f98974f6032b883ce0ae4d1ec931ed22b0ef116275e75e7b28239737b11b975f773d64f7fd820fa22b948089c70fd7eeff312092165259dd57bb8e39cdbd1ae20f93f4b9aeff01f132bf98a833df9b90dcccfda10f8741ab0d74e5d044b7939883951fc46d5a8f682a54b0d61c71dc36feb3a0a8de3d625fe91af1f81)) (.split 3 (-1) (.infeasible (sv 16 (2^24) 0x63f43996a8e66f031f21b67634cf0fe4e1acce17d6e44abfb5a710c9f55a9b09f4cfcc852dbe0e8d77)) (.split 11 0 (.infeasible (sv 16 (2^23) 0x18ac5900c4e101a81f0cd10502ad8c855f13929287c2cbd8811ce1e1992cb1693b109a309)) (.infeasible (sv 16 (2^57) 0x53b206b87fc3e795faa02004741ff71df2ea997e4b09e4ef2d3a30361e52972f5814a1604d2a36ec95a3bc1286831d247df08128e5aa2b695ecc4ab79f3abfdbe5f035be40fbe728ace0635f89483eff6893f35d3c0b1fd0cbbc9974f9be1))))))) (.split 5 0 (.infeasible (sv 16 (2^16) 0x76af241ccc8ed10f25f7f1ec21b46b715f0852464f1)) (.infeasible (sv 16 (2^16) 0x33fa9d522b39513562a9bc86d1ca36699173067a66cd4f9f3159))))))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b27r7ok : b27r7.Valid t27 7 := by decide +kernel
def b27r9 : LengthCase 27 21 := .normal 16
 {base := (sv 21 (2^5) 0x942a228524285442922a2285), step := (dv 21 (2^4) 0x244a824e2428a28242222), boundG := (dv 21 (2^5) 0x4204492052448828080400080), var := ![1,4,6,7,8,9,10,11,12,13,14,15,16,17,18,19],
  numConst := 101412109111941010921014109, numCoef := ![(10^25),(2*10^22),(4*10^20),(10^19),(5*10^13),(4*10^12),(10^11),(2*10^10),(10^9),70000000,200000000002000000,100000,40000000000040000,5000,2000000000000200,20],
  rows := (sr 27 16 (2^6) 0xa30609162c5450b122870a143864b52ba66b582168cd23754d9a2a68b943848a992c4c9123854a932a68a880028c142460c183050c182860c1430688d4b3648cd14b64c99aac44ada232854d122a44a9226549112a68c112b66cd3543348a152150a900000a746891a754c592e52a152158bd1245ca152460a92922e549112a468d1234c910a748890a45cc10a748a14201880aa92a554a952a4aa95252a4aa9322449162c4650b122854a142a4e8542b48a92ac4c9122b54a932a5091424489122450912284891424528ca152948a912a489952444a900001244aa10a44e8512148951112148800110c891244a95190a548851a1428d1244489224489112448892244440000000048512242850a144850a24285120000), right := (denseAt (2^6) 0x28d24a1850c68088068800c280300408300000100) }
 (.full 80313433200 ![(dv 16 (2^35) 0xb1463c80c77faec7cc1886e1020390d9df14f74bbbf4d575937c0b5b949fa1c76cd1f4669d1c3ebbe1f7afd3c1db1583695d87df10c90c24092105c240f53ac8c01f9cb9b1f),(dv 16 (2^34) 0x1b2d11c3dffb446e01ff888a01c8d45ecf0f04b5501ea20697f022b5b180c3f2f9e08c08731fceb0cb79fb7d364b017ed1ce7f382fb3582484b61df7b19acc7dd12a115f),(dv 16 (2^35) 0x78fcfb7ef05eeeee41cd1c99f810c6e862f4421a16c17a0504f823f8e90dfa0829da6016546d13ec716d5600579ea4240c3e2f9000968647002d383c67d091623d00cad929a0),(dv 16 (2^35) 0x43e65309edd5307b80f2adf7cf8b81109f023661750066b2750812d76df2fa28ebc7408f655767eb670fc8fc5d5a04f783bbc620065f731f802dda1e340c9d9f01fb1b11129f),(dv 16 (2^35) 0x23b6ab3de020a92e7c4c986f5f9f942904f2149cd400155452f7c2445efffa147a005f40711c8bf1c9b712fc2853b97024b8222df23cab52003e135927caf2e27a015902345f),(dv 16 (2^34) 0x2222f43028564e2df644ab257dcefbe84f84a4094fc4d2c143f756ebe801882974ff472eea67d294cba5f7c82141009d55101f6efa37a00cbdb11109aab77100df3b6c9f),(dv 16 (2^35) 0x33bd1850e0956e45c1a680b3880d175409f1f2f9f0811bc760200a448706f9d12e5d602b2c94f0018ff943006320624c13a49147f0e0234c004c12f31bd73054320335bd4880),(dv 16 (2^35) 0x2210d6e70148e0b34265c3dec786b0aa1700121fac40cd6b7127c31a8ebd010b149b805126955beaa1ac3dfca2600a5b948c0e9c00010a03fe7fc7313c00c5544f01b064acff),(dv 16 (2^34) 0x341c7b8e0c83a4b709172888bc2e6e0770d50b29000b16cc9dfaa0e537fd075a3cbf47023b57e5eb0287f5cee35f221b7302df4b40195fcc18505901977e75007d28b8ff),(dv 16 (2^34) 0xf4d88fbc9fd3c89fc6f403002121b9e00809b72580b3239e804d0148c8039252fe075c26f803555e99000f8e3d840140f9b9fa0adcc57cb1abc9ffaca38138261848600),(dv 16 (2^35) 0x25b6a146157c1adafca19f334004f30520f1b9c8b440804a97e7c1990cfe009d60709f2878f0c802ce9bb88043a58c2f85f7b71df2c0ad0bbe421032a7cdf96ce5f8c13fcd3f),(dv 16 (2^34) 0xd4ea6edcc416fb102eca58a3ca86e1a60cf57f717cc0945aa0254d5037c5bf244dfaa24c72821b67fcff4f06475ddb4e7fc607a4474680755345af811e57b8107d8721f),(dv 16 (2^34) 0x65dc0701c9b7cb4b0658ac11c044ba28af9a8dcaf7e9d901e20a6cef2afcadc20e3fa8edb26feafced21f381beca600d018a803b864be80322c07dfaab13cf805bd2305f),(dv 16 (2^34) 0x3da207be0c237beaf7b18d3d3c4d88b01023a7503038f7f4f7f126f5c3fd4d922a3f642a29bfd7696c04014656a39e6ce2ef9f0e88b657cc5dda33f4fcb9a67c1631c33f),(dv 16 (2^34) 0x8bab7093deada14bf62fd47300d72bb28f6a97aa3014348b18000e387a7de2b3d9bf320012c00fb82f67fa000a2a8015b38ac0014cc3800cffa3000ce3079c82b41a1ce0),(dv 16 (2^34) 0xd6d479f81c23fce5f3157d28fc15fc908035cd7e10099b311ff809e1ad0190e4105f7b2001e00671c215f18de6ea41bd99fca0400aec0008cd2f230a49d948820813db20)] (dm 16 16 (2^5) 0x708c130423180285044478c6411423105082006a184a409ce31a06351c4a30486388a358c462940628066094a260040314c502c00200a40000601c050804e201020884119549300a6118a03054528805184a701c2c1846838d0410c210803010c292044a015200a8c202105000cb090493090708da11948308c4e3084208041708230080b204a102066000c500800014060058602c0010901014221002322841) ![(sv 27 (2^37) 0x252bd0cb492c3581586a9d00b0b2ca9339d738af2b5b96a48e9dabf7b23f1fc86af4835830bab3e85a672153212b17b9929365f92d6b6e4d111599a27ad7426fe1f4798dc0e8a134f4a7e9d30840ed88f5a00250d8ce9f9514777e478672414e),(sv 27 (2^37) 0x211096f55079adb3982e37c87af986b3bf78f23e2ef179b83ad923cc625e92c790c6ebba094791299a46fe074c5be0f4d7962e4441ced89ffd7da4f2f1fc6c8bb48113b0df982346585ebd5ec76b29b00ea79f83c47b261c626863622956292),(sv 27 (2^37) 0xa6c1dddf112dc5cec8f0f142735e9359cf7b97046c3985d854f70e0d249558f274ce8490c58b6a2d969d1cac14a0715378fee072631d45d70f08601aef65ff006e39139d494942c79547caa1aeb9b01912cc3980ad4bcbf3b4a8e3aaffeee46),(sv 27 (2^37) 0x139961c46d26b6776bae7305ef1de8348c92baaf90c7366e90c036a906493276341c7e07d76397c1d193755bfaea1a0991b7383b748421ba3330227862c74a2da269ad0bdb16a09cfdb06b6fc97072eeabafecf79b7b9611157712249690c29e),(sv 27 (2^36) 0x26e2a7919221e831073e3eb11fbf4827543df37f226e325bb895ce9ea5513e73b38908b235d0c6f7ce7ce44ccef6ff8b4706fd30e99dd79f1935643f7eede3aba4e691f4062eeb0bddf5ac52b66297e75e81aaabbd3bea44110bb4bb212),(sv 27 (2^37) 0x124e2ca01532044c83c27e567c1be82121c379ea969b08009f2f2e440a49c8527aac4e1a35973856d71eacd5429efeff090734b6d45c7e7d47d5aa1a8580de5a6fbdad40e2f906f48a4e1ca3fb1dba7562713f702f00941edf7cca242001cb06),(sv 27 (2^37) 0x3a055f8ff23ba90c3ded1df48314a58984cc6a72c76a132b83dcec98e75b66470c629a2884971d28dff17510fbb5a6d019a02f8560eac93fd321c75be95d8ffc9e9456a07769c343cd4ae9c4c03599712ae5f10e5b98d6ecbef120c3722c876),(sv 27 (2^37) 0xa80714887220f525dfa5532f4c85a61b3e5372f9e60d83982fe847866610855402cc4fdcb04784f4433b5d81696d69b5e33a6379dd4afd2ba934dbb7f985da76097378b2dedc9448ee7d436ab62068321a9d34b54a9b4e02b0ed22c2fafc26e),(sv 27 (2^37) 0x2e9bc41c930a1db6afac5e1094419fc253d01b0764c3a0e9f38a5e24230c275e4fc2c2d97d0f72ca2120fc9a2a166f5331a5190f4249e2725b17ebbe01bd5b442d46757120aca3d249f309e880a6e202cad4ffe17d983966282ee2fd79f7212),(sv 27 (2^37) 0x240adaf885055e81ec3e18abc68b095de638c7e7c2ac18f9b354e4de967c3ec03c0c4023eecaf09bf67f78cb02bbd8c71b3a8f4394c173a078d93e4a5649448277af077dd6727ca475511c943a200a9a8d2c42c3da8399c9d75a0238be17db26),(sv 27 (2^37) 0x7c930f07508e96aa2271fa9f6035a21ad3842609b4de042ae8b6bb4ce1fd9c47184e1805105f1ad1749f4c9bf6205e1493423f0fc7fa7e11f17e703f0734b233f827f2445f2afac9ef1a0244a9178e7d42fdd091f5db34a325162260565e03e),(sv 27 (2^37) 0x756f0abf35d9d44952d9f40038bc364e513b665518a4e1a4f4324c42544221e4aced8c94da511eb5083b5a18549a856a6ccdb7f629b9afe09450fc68895bd17ef2456c3d6a8ac4b11325f30ca6833f2b6c368f8e459f12fd3bea24c2ca5a72),(sv 27 (2^37) 0xce2f8334b1714bed2ba9026931ce8a0e2c03ee184050fbd9b64b731e6058fb837663bbe87e4b5d6fca41cdd6617551d379841726453565bb4d2e49c6316e49948b425946cdf598c00cc6b9828c2e9b77e2f3c411fad8f5668ad360ec9bf8bce),(sv 27 (2^37) 0x23ab748f8f19f79004e2a4fcc9d658810be70ee49cf68b288e6802b4da1fb4e6aafe022122b1d63e17200562527b079d6174c621dc1d8f931b55757e8d2eca7d64b99f244070613c24d0df76aae58b788e2f7bc45ffca72a109f6628e75d61aa),(sv 27 (2^37) 0xc4745d1ab217f520f5a3477c484ab22079d6c2678af5b19989a4caf16680738e964a990a29797399564cb563400629f0d2b37178de04c3a38956f449786580a2b91f987074f7074f76deea1f859509617e52c70c40599364276ce28174526a2),(sv 27 (2^37) 0x2436f0b2b543cbba51c700c5ee8638d30e8795a7444a8f47ac46435bde692b16406c68ee98a050a98eeea7de9af53d974e9bfb438d2fd73890911e7142705b2ceda6cf3a5c47873cf17cc246192d726a45a101b6cf2e87eb271b9a1bbf6c333a)] (dv 16 (2^4) 0x1a4062146c06e3c2) (dv 16 (2^3) 0x243608049341) (dv 16 (2^2) 0x82a8a8a)
 (.split 10 0 (.split 0 (-1) (.infeasible (sv 16 (2^42) 0xb8ff116c63c12a2d2a15def90b53b6ca0470b889af406ebae555f03b778f32de530ccdb16bc1e57a78384a843474f6dfc51cd8a72bf81c3f1a84d91aeb5ea987f)) (.split 6 (-1) (.split 5 0 (.infeasible (sv 16 (2^17) 0x5b2b089b960e24c71805270225c3c50800ee1319c3ddf87d4e)) (.infeasible (sv 16 (2^21) 0x134bdd49514b5cf2a97158ada22f1f9e644f0d93c0e8664fc8bef25e9e1d7c4d80e))) (.split 3 0 (.infeasible (sv 16 (2^15) 0x251a1eee7c4e78020960804fc9947158209d7c2ff950f)) (.split 1 0 (.infeasible (sv 16 (2^15) 0x8094364736b3a3e885d19387121ff7763b2076e6f)) (.infeasible (sv 16 (2^19) 0x132becb473c4e5bce2fa881ba45cb1ce3cfc94ac5eade70b3022877f789ca225d7)))))) (.split 3 (-1) (.split 5 (-1) (.infeasible (sv 16 (2^15) 0xe8fb4477037248304bbd654f262e08b7a2c132350ddfbad7)) (.split 2 (-2) (.split 7 0 (.infeasible (sv 16 (2^20) 0x3173c9dbcde418d39b5e69a1c5ea1ce9475d58af6df5f0912a2d369407a)) (.infeasible (sv 16 (2^17) 0x75d3d473c8f61ab34cc8f331aa79c06f0b99fa78a5809bf365f1b77))) (.split 0 0 (.infeasible (sv 16 (2^15) 0x7b5515df752200ef8f1dfbaf6771233434eb2455e)) (.infeasible (sv 16 (2^21) 0x129f9bd6ac92a4ad244139487142267163ecab46e2c98a34b32a729e9edeee))))) (.split 9 0 (.split 5 (-1) (.infeasible (sv 16 (2^100) 0x727a6789bdde7efe1e26e5df8776b0ef962c06c78a3c016d9e33f0a05c0168de31d3bc0407f3ba64a84421a68453648fa26b93dc63301d02ab5e3c04f99c4553d1701a658ae609f430dd4e252839f83d86bf8252492643df229d15c5693116dbea3b1ccc595b6a4b4a93f7959fa5027f07221eb3225669a9808d88ee84ef307cb1580b52cf39e5454735892f13d9c1c1ccaff16f9a98126a7f3ce0bfcf42cc580791f0e22db6c758ac273db5d556bd301)) (.split 7 0 (.split 6 (-1) (.infeasible (sv 16 (2^118) 0x7b5eeaf00c146995b8be814e17ca2976d71d570e4885b5388c4d1c588d18f13e845c4cde5d05643bc8de07ebe3ac32e2a4999d64d6a905b86238b7c1d770114c7a7733cfcf8dc99c51042f208fd60dfc357505c29e1c4e55f84c80b85c3bd65b14c6741e20b0a11fc3ef65c54872253e895fd4444f525b8e9d6cd30be4474758a15ccddfba412dfd305ebe89c1a28ab476db79ae0ea7b9b705d997b36187e9dbe9679a47ffd445262a94146f288092d64f4ecd37277f21c76bea5971764df567d31)) (.infeasible (sv 16 (2^16) 0xe12ff6251cce8f7101cc207a56a1911a22446f1))) (.split 4 (-1) (.infeasible (sv 16 (2^17) 0xf4f85a12b332d20c43c84ded2b8998d7b86c31e9bc18e7)) (.split 12 (-1) (.split 8 0 (.infeasible (sv 16 (2^205) 0x73dd362d84ff8f72ba8bc17a5ad74ae8e11ab3b3ba97809664f83c2e9aa4c57e877135009cee380a51ef64abffb97b254d0b12354a68cea0be2230c53c58c2d368a8958de036ce1b83150bf360891517a92088eb4b538d275d06eca732e1a0eca0665958db5aae9d1ecee84ce07eb4091fee12fc6215ad6d9322db564e4e955905be3a7fc9adb34c8f3d83c0e1fd4e8a3865a62efb37e84ec0a6f449cc1ead0d2ff3b83827c4b0ee2ac47acd6fad624a4a7d9f4fc44baa00b35d7a4f162d8323cbb612cfe6fdfffcf5a74a69b0f92b14b1f5b9023355bc258e1b38535161b5ec5dd36ba671bedc1a9c2ce147d9666a20218dc013301a7665e519f5bfea0804eb827901fa9107feb2cda720d75d94008f44eff185ab1a32772f95acf3a490a77eb717eecdc5957abbb70b5048225b3e6ce013a004684ae97b5014245f42aa3dbae7298d190715541af417b02ea815d9)) (.split 9 (-1) (.infeasible (sv 16 (2^19) 0x5de71547a51b89481bcae0d6520a24686e5259bfec23a156ac1)) (.infeasible (sv 16 (2^15) 0xf9321aacb2e390d24763638d24793840713c9)))) (.infeasible (sv 16 (2^16) 0x15c7e91e4a0de0cb7200288e104aa2a35e730989db54681236d9)))))) (.infeasible (sv 16 (2^41) 0x4a4e0198648781b21dceb82c40a44e1dda88c161b3072acb356b684e45654f9a7c100555d2221e60d8b341f3033db75000ae5d138c132d46fb8d07f676a1acca5acc33c81))))))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b27r9ok : b27r9.Valid t27 9 := by decide +kernel
def cs27 : Fin 5 → LengthCase 27 21 := ![b27r1,b27r3,b27r5,b27r7,b27r9]
theorem classify27 (n : ℕ) (h : RemData n 27) : (n : ℤ) ∈ allowed266181 := by
 apply classify_table t27 t27ok cs27 ?_ n h
 intro i
 fin_cases i
 · exact b27r1ok
 · exact b27r3ok
 · exact b27r5ok
 · exact b27r7ok
 · exact b27r9ok
end D7Digit266181

namespace D7Digit266181
def t29 : GroupTable 29 21 := {
 trees := ![(.atom 2),(.atom 3),(.atom 4),(.atom 5),(.atom 6),(.atom 7),(.atom 8),(.atom 9),(.atom 16),(.atom 17),(.atom 18),(.atom 19),(.atom 21),(.join (.atom 11) (.atom 22)),(.atom 23),(.atom 25),(.join (.atom 13) (.atom 26)),(.atom 27),(.join (.atom 14) (.atom 28)),(.atom 29),(.join (.join (.atom 12) (.atom 24)) (.join (.atom 20) (.join (.atom 15) (.last))))]
 mapping := ![0,1,2,3,4,5,6,7,20,13,20,16,18,20,8,9,10,11,20,12,13,14,20,15,16,17,18,19,20]
 reps := ![2,3,4,5,6,7,8,9,16,17,18,19,21,11,23,25,13,27,14,29,10]
 main := 20
 tens := 19
 coefficients := ![(10^28),(10^27),(10^26),(10^25),(10^24),(10^23),(10^22),(10^21),(10^14),(10^13),(10^12),(10^11),(10^9),(100000000001*10^8),(10^7),100000,100000000000010000,1000,10000000000000100,10,101001000010001000001]
}
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem t29ok : t29.Valid := by decide +kernel
def b29r1 : LengthCase 29 21 := .normal 14
 {base := (dv 21 (2^2) 0x22a8a22a2aa), step := (dv 21 (2^5) 0x2220c450886130503084210842), boundG := (sv 21 (2^5) 0x11249445951265165149320), var := ![5,7,8,9,10,11,12,13,14,15,16,17,18,19],
  numConst := 11111011111111101011101111101, numCoef := ![(10^23),(3*10^21),(8*10^14),(10^13),(6*10^12),(10^11),(3*10^9),(200000000002*10^8),(10^7),500000,200000000000020000,3000,40000000000000400,20],
  rows := (sr 29 14 (2^6) 0xa344a68a952525344a649ad15b14ae512474d53ab68d122448e1c2458d1c3048b1a28445ca9223669953146cda3654b1a2a58a922654d1524688a200a285050c1828282850688952146b539b295e91aaa68a14232a68a152654a142a68c592456a952f669952264cd00002c58b05ebd8305a916ae628d128589172a48b15252858a91ad50ad6a552911aa54b50a5489080210a95292aa5494949529326489122a5491626548922c4ea552c4ea962a4899527549142844509122222284452a14232a52a152654a142a400012846912a1488d0a642a10522000323489122346912a64689224448911124488888891100000001224144850a0a0a2414000), right := (denseAt (2^6) 0x14388208008a8c200288708508208300208188000080) }
 (.full 2329089562800 ![(dv 14 (2^39) 0x217e211bd84aefd90a0018e55732010ff1a21000d03b27bd02d4884aaff17d63b1e3e1146e03ffcda3044fb0261ae88b0029f3f5d5804d7a5f5100f1663f2c04ebc6acf5f),(dv 14 (2^40) 0xa8119226f178f98386028d17773c0092320cc00167ca71d8015cff30a3f737b38889f1d8d9c855f1cc9a448a01744e7acff11ed6cf8001ea36fe5c093fce6fc402bc581e980),(dv 14 (2^39) 0x1f4c818e0ba23c824840c26021f5206d2a04dc018fb7867c0261e9925bf70123b9bfe465da7d97e0fe9800c027ad9e44c04b8d207781209e0bcebd3513687b00355ca405f),(dv 14 (2^39) 0xb8f5a5cb79f0dff9bff674ff7c90040a977287dd917490af83d9b33edf2779e25f3e27b0bbf2fc7b85f003f8d1ac0cbff2961e3fc80f1606b9e82220d9c6e036711a2e60),(dv 14 (2^39) 0x77460492f9d2ade6ec00183f386fea5d38159fc120a4e4002d19c3a0000a0ee4ecbeca4db4b280112d86e4fd077f4a2a01b36b74c000fee1cba803c6cd48203a1adbe43f),(dv 14 (2^39) 0x83c242d87d15f2f8540aa388a7b8000c1409b7d2bfff50b033a304141f293da49dbe76e4e32a0061e41684fb1315367ff5b37733d80ce7dbd5efda0a8e916f9fc3612a9f),(dv 14 (2^38) 0xd7814b57e305086a0804fa2102742f2c606ac060b2a2ea00bf02d39c005c09cde0189ddf9700cff594f27e4efb980bf08f309e882c4e4745cfd7b5e7dc7db3d19f0c0),(dv 14 (2^39) 0xdd918d2c400e227919f2b971ecd5f0db186cf8036629de7029a724164007341e177ea0c349c2814313eb2601f76640f5f4140d515c095f4bd683d45bdfc85f8e763bb43f),(dv 14 (2^39) 0x1a849135a409f158439f781378236100cf5ddb00a24f98bb01c89632680a32d1734bec0adac5cfc47b813e2046fc9a6cff50abf13dbe1442083e3d06f2547500b0b433620),(dv 14 (2^39) 0x12f4f9c205f07d7b5c0a1c1406ebe28722afdfc36c0085afb3beb87300d090a749800ff983c57ceea42285f91cd823aa01efce5374091c8cc05fe08409e7ffb23b13411f),(dv 14 (2^40) 0x8134a28ba8359afd347f2dc99ce12f0e5fab94bf00e0f3288040bab27fa047023ed2a0045d9e6cc00ed9ec13df0337692d2033593fcd1f0715753bb01d9c521f202de65dbfff),(dv 14 (2^39) 0x9cd926a3b45d4e78bf4cbbab1d1e61c14cce81051da172027c5f843e0ad25a3e44013e74da7fc006a054ef8febe1abe07bf545c60037e66359c1fc3889b7f801967551f),(dv 14 (2^39) 0xee18a2ebfad3322e0602f1de3c00067d25dd0fcafa5567200eb80a1a600e4c5c580093f0e08b00a4254d5200d5564cf001a710581bf6ad2359b01ffe396fc001d5025b7f),(dv 14 (2^39) 0xeb188016fc221ddc07f30227e3a3ea59435d6009352de4ef88ee6ee7802354c58c3e579815c57c8e3b5625f8132f2e7ff756a5d35fe9d7273067ceb08d1940132e0ea23f)] (dm 14 14 (2^5) 0x5942c1048668c63524e421902528835a08219c04710454818600d03214405104301d411a8202a0c900c43204024000e3bc411a125000664900e71c8310084128c0129aa18c5018c8520c443bd0123c0110c0c6892a308670018699100181003000250802505481a48800163500a03958360082028670042611805) ![(sv 29 (2^42) 0x1f7e911fb9df554edd15afa5d4a8d912472adb6c8286581dff4f23992560cafd8c2b6e0430802a7b459728efdb568a996d73ba83d529266f990cbc795b1904fe4923468cb7e8e4d83d301e88ab1433b12bf29c9e7f358186c4d59ce2718c70903c6bdd40c48de),(sv 29 (2^41) 0x4608cfdc2eba7351165e90ba437b2580685fb496dca5be07e00ba890edc6d32e128560bd9963d6452bd2b87096020f3d0d568ca1073032a6bdc09d7125ac6b5d619f61aee960799ee35bc2754c771dcf30a05dd298268f2acefb17bbe4b5e46401521192),(sv 29 (2^42) 0x1558419b975dbea207e84998ea26e145e1209410221fb3d39edec96ba8cb67c9dbcb2de058acf6e263c3ae13e3365818578699da0e8b85d6412146dc444411a5c2db91c409990f37466ee81acd9cb88687962863e554415930d74a3a3a1b2a42c4f0bf9a10a2),(sv 29 (2^42) 0x15c6d745c9382247c6c8a7de3159f6167c073dd142094d926b41e9dc6d1ab3c4ac678a44d18995843558d88812581235036311e0a47054a68318bcf49830096bc86d385168e8285875d1a2975c43cfaadb42244c66752d33843edc70b4c617173417f96974fbe),(sv 29 (2^41) 0x5cf7c639e4320a40fcb66951bf2ad50ec37c761fcccc159dfbabee3bee70d3f2d4f3d832b84bc6ee485f0787a5b19c031eed1eafa15f0c8b2bdc5bd8175d2adf8c42b7aed4a1cc7d7bd73f3fe7ec8d987c032ef38612c11abea9e9dbc5f862b6da3c5496),(sv 29 (2^42) 0xcb48d443a13d8e81e79819f322dbaf4dba2da663632013ed8492d8ade7756fdbe95f9316688219db4dd28d792d076b572fd44105566dd51b051a4658941fc08471ef8e2cd0976a5289cfc955cd9b5ebfbddabe224af312d6116a4e9df5420da7431e5217d3f2),(sv 29 (2^42) 0xae53d93883a6cc2997bbf2551f765106e0ef4a79e4215f123ec2fe5c5c2f5856cda3f3205970c0283ad096a15ef9f697f91bf0c23634e420a4fd47288177508606f24ff1678bf0b9fd5c59a484fc65428cad77d0b293616ceca7a696ed752ff7472c992087ba),(sv 29 (2^42) 0x5c8e4ae78ad8e1f868ab56a22e09754631f256a4e6ac404c4b6603cf0f7fca55f37763613861277c5c3888cbb71bcc90aa5f7a5716206f0446ff4a0540285b6e19b0e3d17f959a2bfab369332ce4394d8645d8f18813eb59730c32f5911d68a3c3eed89214da),(sv 29 (2^41) 0x11ab9ebd2df71f9049bd9cb258784f9e93d19674c1370f16593a4fe022ad5f3e44ce5d6f840a78a0ee149a738a35f5b57f9227ab51465c9272c49e148761c99b6fb3df5e72fc6a957fd974923e2e48c79494330b0d4070097dc77b468dd0a584f1db5786),(sv 29 (2^41) 0x505e8534eac4fd9eddad8d3a17f59d2c0a1179cbcedccbc2751df11b9c5a6f6f6e3baa2b868048705df2357fc168bef04eba504dc9ea002ab1c9361c82ad2e085d1a226e697dad2cdec2d019d831a9172907899b6a6ef399eeb2e4405d6fe622ab8cc66e),(sv 29 (2^42) 0x125c257ff8626d346f00b0f80c0086922feb3058ee12b8a02f2b6894c9371484c5a93d6f518745d997e139ea12ba288d40e203537de117fb129a543571c33645e0a38fe3dd89151adfebf582cd5204195aacd8bda33b4c9a81ea4aa15230aab69c1f5765a7efa),(sv 29 (2^42) 0xa2955380bd6f0ab9da9ea6711c092d899a1e53e6cc6632a1db07116e2fa7cf5f4710b4f959df964d0e809825cdbcf846f625c94a2b395d0a22c42cf2a65a9d9a1abeab7f9895325e8658ed3e634599803957f86e90f36e3a63fe9fada45fb846c11cb04d6a),(sv 29 (2^41) 0x2ee6a2be8667489627760ca27596dcadd3d96fe42398fb7d808ee7e8313d37b1ede78fc8acc42388498d8f8b11595c2869c39c7f664a8653a58b957102b197a9c80606a6ce712b13b42a3d20fc889f0dd20d4bb4ebc986e63e49628aaa426b564b59ab2),(sv 29 (2^42) 0x7ac05da7966421e543fb90717a2f8d39b6bb7d62a69aab7134e2b5bbc73321c2b0a4267aca0235419329a52bd73910b83d966e0852dedb87d4b642a0a24fc18d843819644a9e2420bec7883726ff795784077ca180d7f4b83cf7b2b2a439b6d047078f581282)] (dv 14 (2^4) 0x15012a07604156) (sv 14 (2^2) 0x74c00) (dv 14 (2^2) 0x228882a)
 (.infeasible (sv 14 (2^21) 0x1361650fcc5c6626fc97b2f9a236702e905308e3a3e6ee)))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b29r1ok : b29r1.Valid t29 1 := by decide +kernel
def b29r3 : LengthCase 29 21 := .normal 13
 {base := (sv 21 (2^3) 0x1ad2e94d6b5bba5), step := (dv 21 (2^4) 0x24864a2462c2262222222), boundG := (sv 21 (2^5) 0x88a6a22ca89b28b289320), var := ![5,7,9,10,11,12,13,14,15,16,17,18,19],
  numConst := 10333030313133303030103310303, numCoef := ![(10^23),(3*10^21),(10^13),(6*10^12),(10^11),(3*10^9),(200000000002*10^8),(10^7),500000,200000000000020000,3000,40000000000000400,20],
  rows := (sr 29 13 (2^6) 0x51a253454a9292929926b456c52b94491d2756d1a244891c3848b1a3848b1a28445ca9223669952366d1b2a58d152c549132a5491a22880514282860c1414141a2254851ad4e6ca57b554d14284654d142a4ca942a68c592456a952f66995326680002c58b05ebd8305a916b1468942c48b952458a92962a46b542b5a954a446a95214a9121000a95292aa5494949499324489152a48b132a48b13a954b13aa58a922654a92285088a122444444452a14232a52a152654a15200012846912a1488d0a6428291000323489122346912a6469122244888922444444440000001224144850a0a0a0a000), right := (denseAt (2^6) 0x14790b0800888c9808a0408510208300208288000080) }
 (.full 2329089562800 ![(dv 13 (2^39) 0x2617abbef8125f28597fe2a6c6e6402a26b756ff2476903209059a4f57f1f752116fe43f1d56b01b208f0b2086c0f989803436b620024043f06afaa9a706cdf),(dv 13 (2^39) 0x4ccefc11b836ad7afaff66c8e98ec0dc9c554ef86723f5ac07763b47efe5a7f9b210310aa802b008b903193f84fad849410999dbbbfd2fd63a63f9a7b5898ff),(dv 13 (2^39) 0x2d5ba7c45f031717f87f304318f27d5809d819fa05769b3bf78fe7ff2c019b7d602fe11b3ec4bfb0d59251bf71cf6598be66a99da70059a33cc5fca1bdbd340),(dv 13 (2^39) 0x3737d293708f02279c16417d6ebc0c110e9ee01ede1a336008abe154c0adc4ee48fdb3c1d7b1030d117fb402399e71b4076abad05819a240b34f9dd47d45a0),(dv 13 (2^39) 0x450c86822728289c6080080b828bbd36658262f9248212b404719601340358e3c37002d38a7d3fb00ff790605cfb5df67f39dd0cd60052f59995fb249f63760),(dv 13 (2^39) 0x1629a713f4fb1d423bf5d0a4d06808aad680ef821d1ba84068127b0c7ebbf56ac9fcb5a67ce9f8c160f13bf47dbe59c00290c0ddd825449a5aafae1fbb5560),(dv 13 (2^38) 0x1dc3145d80b4cc8b817d78ef1dfff67d25dd1015f4aace3f3ae028697c7262e2bff93f0e08afd484a9aa3f3555933bfcd3882c0e0fff1cb7dfc1d5025b80),(dv 13 (2^39) 0x2dd46cd475104f08481108720343d9a7172bbf9ba0d9447f78e643fe40002ca77e7c6f2e3ef6021c66d2e40132f52ae805c4de07c8177daf56b0008863c25f),(dv 13 (2^38) 0x30b89f2b38deff281bfc716c1ec702865c4238088b366d0046fa3349fe6545ef4a056e3ecdf7c3c27f98dfa33273e3009fa0322df611d6ef3ff379d38f40),(dv 13 (2^39) 0x4f1968ef304b683a7ebe8988d1d0014e764cfbf858d279c3f3ce00397c0393deb51fc1b0e503b0172d7b8ebf034e81fb3e7c70e4cb7ca52c36c9fb34075f9df),(dv 13 (2^38) 0x2e1ea5d448b65f325cffd80287c70576c3f0481f12b96b409ad54936ff3c30ceedfc12a8cac803413674201409916f024b41ecfc01b17dd59020740f385f),(dv 13 (2^39) 0xc0b79c51716af33a6ff0d7f3926404eca700801de2230c801eb2bcbe3e13f1225afd256d2a6f023ec1e0adf8dc09696c025e071e47d3b6e20e8fb9927821df),(dv 13 (2^39) 0x626f9685085c1b1f208068507f004014c2e948f80223a9ea058f63de23e111b4ee180dc68d35f01e488ccb9f5f6143c6804f085269fc981337fdf9f1be7951f)] (dm 13 13 (2^5) 0xc918410986903002384840a9026b9813912210c6352c32709016144e12c85180e83808c428a0610ca00d6748924548c0080af224a032026aa460525e93b4c811000121201d0223c865218d01c8a810065500070a8c7754610b86529ca7250252948002cb419c0401ca0) ![(sv 29 (2^41) 0x442a4d7aefb70eebaaed3377bbc88781003f2de147f9cfd8c5ba54522add039b94ce8c8385e769cf54f26949fe26ccf10497294f93d8c62e50c9c36f51fd7ced64b892c6e29e9feb4cc781b2d30138e0d62548a6671c0dc0d3f74c30d2f166f29e1ccea6),(sv 29 (2^42) 0xa97bd09f89de98f500295810b273bf6a896341006652df296caa6634a1c440550f47b5c04928b586eff496e672d790d227680912af06bd45747146378fbf2abcf1b3d9341e873d251b6cf9f06f0a40bf810d6e0324f200981062ee87343ac8bec58010ea5bae),(sv 29 (2^42) 0x1da4be5489b8390c6c29c2b020086bb745b8a7a77a7823cf1678e4b95340447c1f5ffdfb899876239b88581ed7d5b257810b2ddbb66dae83f08bfc319eecaf65d23fc020f6b82fb2cba9d084c13d71cf5bbdbad79a791c0b09c7f1e7b82b63997c3232c031f06),(sv 29 (2^42) 0xbee9882481dce181a7ca761738052f7ba98a2d342230e0c3a1eb04ed07086fcfed19fd3c7a0aafe58f70b21a7c0db7d274eeb1314279ee8c2b434a1005d1a78479dc9e2cdc827f9ea75148bd378e7b1a9967b5c4c77054cd761fa645d64884d447b5ab64eada),(sv 29 (2^41) 0x507656bf225d9285af0e73ddc916dfa003dca81b48fa39981dfe2229bcf3837837757866a47e136192752a7c977ce5d6f13d2e3d5ccdde10935998a6d312feb7392954562e02faea034a02ce5f6e7e9d7ef6525ad8d787b5af8c2d0dded262a21df0e0fe),(sv 29 (2^41) 0x49cc5eef2a0f5dba4877b3fcad0655797895687e5db848c639a85e1a008b3fa7fb359fedbd6d38a22db6ddc1be8e4e1a0f35bcb513c7b55c6bce096ad8647efbf70c382aa82df0b6b4dbf1d882ee5903610473b34ce4869aeaa87f2207a1a665123eb3d6),(sv 29 (2^42) 0xbb9a8b08dc3cc44c9bae1e1cb2007712c12dcab634f2a8475e267af4fa20fc6778f6966a90470af613ca65cfa2a0611a9cf90e12eb50ab1ae31c643c3b5bf44c4ecf20e3581fd5088c74880d99ac6eea9b9ab792a526c794dd2ef03dee18a80c251d8dae432),(sv 29 (2^42) 0x368e4db9a7263ec056a0bf47692636f02edd871e25ea813380ad9ce3a1f8860f009695ff89c546e44848b04f986ccb34ca481eaa260cf044d64c3404239882541a436a1e68276e71b1499d9f46615afb6cfc4cde0b549c896fe4683f5ac1eb5416407935896),(sv 29 (2^42) 0x1497216c8846da37cdd38fe246a97277d650477b5e81ce22f18ae3138f1755fc51851794328f4391cf3eeac32f4a4f337ee62c3816a401a97ba74c0b1859ca2a5ad5d7c88849750551a4159a0565e8f93ba23cb39cf52fb08b2eb4682105b71cfc451167fc28e),(sv 29 (2^42) 0x14802f30b87ce0fd2a37b20c58cdac17cee74f18be0a6cf87df66ec1357661fd8e72e2a9b48a4dd9ba626bcb7eb5ff218514bbc82a255e35835404249f03537e4a7dfbd9a9188a71367360983304ce596b6a33de63c53fecc4a124add297d7e41c3a45c2c5856),(sv 29 (2^41) 0x33ece526ee193f3d6d15d705173a8113cbeb533d41d02ef539fc32931516fe75118509f39b0fff1ca352ba2e566e06d09f4d445f76fb68f520d13f3611ec8e6a615441cef2ff85a3ba5ef7e38a9b3f1a57bb4ad2406fdc7eff844f3524c26411a1f4c546),(sv 29 (2^42) 0x17076340b8a9688bbd2fc06952959e702fbb7bd8d26617b74bdea62d40051704323705deae851e4be3228a0158d7a52307d582967fef538120d80cdaab50faf9c43aef40b2284bb2403bb190bc387eb94a7ddacf2569243c4ba736eedd556dd5243e6c6c1cef6),(sv 29 (2^42) 0xc718fd5397ab1e752aea88f1fcf7ed12b480e9e622cdf9ecd83a38756b02384bf8c7f61898a7e7a6e6d389123a1f84b787421b123b0785f6d63940daf200ad04c49a9475608dc2126523d80e7b91b1f7a1a6b59e9d56529a0bf1fead77fec46f432ccfe4b81a)] (dv 13 (2^4) 0x11552e2462a61) (dv 13 (2^1) 0x94) (dv 13 (2^2) 0x220088a)
 (.split 3 0 (.infeasible (sv 13 (2^20) 0x1aeb9dd5fbfd97fe4627025ba11079450b9791eebc81)) (.infeasible (sv 13 (2^19) 0x4f1570cc1f4bb4de34754a5dcc4efedfb8e46ef0d))))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b29r3ok : b29r3.Valid t29 3 := by decide +kernel
def b29r5 : LengthCase 29 21 := .normal 12
 {base := (sv 21 (2^4) 0x1515250a95554d551525), step := (dv 21 (2^4) 0x24864a246222262222222), boundG := (sv 21 (2^5) 0x44925116544995289320), var := ![5,7,9,11,12,13,14,15,16,17,18,19],
  numConst := 12105052515115505052105012105, numCoef := ![(10^23),(3*10^21),(10^13),(10^11),(3*10^9),(200000000002*10^8),(10^7),500000,200000000000020000,3000,40000000000000400,20],
  rows := (sr 29 12 (2^6) 0x28d129a2a5494a929926b456c52b944e93ab68d122448e1c2458e122c68a11172a488d9aa46cda3654b1a2a58a922a5491a22880a285050c18283050688952146b539b2f6aa9a28508ca9a2854a942a68c592456a952f66a993340002c58b05ebd8305ab58a344a16245ca922c54a962a46b542b5a954a446a90a54890800a95292aa5494a929326489122a549162a48b13a954b13aa58a922a5491428445091222244452a14232a52a152a50a900012846912a1488d0a14148800323489122346912a34891122444491222244440000004890512142828505000), right := (denseAt (2^6) 0x2831089ca28a28100284798290090480408004000100) }
 (.gap 2329089562800 (dv 12 (2^38) 0x4e0c6bb51c84b8e58c01ba701ce41363d0bb206dc8dbd901e37968f20333eb13481650b5295f2469397280a6335e900350d74a3027eccf007f) (dv 12 (2^5) 0x534421207243850) (sv 29 (2^42) 0x3fe14b33e080142c0536826fdb6cf9cbae0bfc9e396a506897ca8ed5365e4f38de95869935859408d69a180f408033362d203d6b52cf42e15e297dbed9e4fd9c9914895294881d362dc1afa95f472ada7180b1a4ebeaa1858957dec1c28b20abca) 1)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b29r5ok : b29r5.Valid t29 5 := by decide +kernel
def b29r7 : LengthCase 29 21 := .normal 13
 {base := (dv 21 (2^4) 0xe06224022020e2e024622), step := (dv 21 (2^4) 0x24864a2462c2262222222), boundG := (sv 21 (2^5) 0x88a4a22ca89328b289320), var := ![5,7,9,10,11,12,13,14,15,16,17,18,19],
  numConst := 11321071717137701071107211307, numCoef := ![(10^23),(3*10^21),(10^13),(6*10^12),(10^11),(3*10^9),(200000000002*10^8),(10^7),500000,200000000000020000,3000,40000000000000400,20],
  rows := (sr 29 13 (2^6) 0x51a253454a9292929926b456c52b94491d2756d1a244891c3848b1a3848b1a28445ca9223669952366d1b2a58d152c549132a5491a22880514282860c1414141a2254851ad4e6ca57b554d14284654d142a4ca942a68c592456a952f66995326680002c58b05ebd8305a916b1468942c48b952458a92962a46b542b5a954a446a95214a9121000a95292aa5494949499324489152a48b132a48b13a954b13aa58a922654a92285088a122444444452a14232a52a152654a15200012846912a1488d0a6428291000323489122346912a6469122244888922444444440000001224144850a0a0a0a000), right := (denseAt (2^6) 0x285b0a00a28214400584698294010500108004000100) }
 (.full 2329089562800 ![(dv 13 (2^39) 0x2617abbef8125f28597fe2a6c6e6402a26b756ff2476903209059a4f57f1f752116fe43f1d56b01b208f0b2086c0f989803436b620024043f06afaa9a706cdf),(dv 13 (2^39) 0x4ccefc11b836ad7afaff66c8e98ec0dc9c554ef86723f5ac07763b47efe5a7f9b210310aa802b008b903193f84fad849410999dbbbfd2fd63a63f9a7b5898ff),(dv 13 (2^39) 0x2d5ba7c45f031717f87f304318f27d5809d819fa05769b3bf78fe7ff2c019b7d602fe11b3ec4bfb0d59251bf71cf6598be66a99da70059a33cc5fca1bdbd340),(dv 13 (2^39) 0x3737d293708f02279c16417d6ebc0c110e9ee01ede1a336008abe154c0adc4ee48fdb3c1d7b1030d117fb402399e71b4076abad05819a240b34f9dd47d45a0),(dv 13 (2^39) 0x450c86822728289c6080080b828bbd36658262f9248212b404719601340358e3c37002d38a7d3fb00ff790605cfb5df67f39dd0cd60052f59995fb249f63760),(dv 13 (2^39) 0x1629a713f4fb1d423bf5d0a4d06808aad680ef821d1ba84068127b0c7ebbf56ac9fcb5a67ce9f8c160f13bf47dbe59c00290c0ddd825449a5aafae1fbb5560),(dv 13 (2^38) 0x1dc3145d80b4cc8b817d78ef1dfff67d25dd1015f4aace3f3ae028697c7262e2bff93f0e08afd484a9aa3f3555933bfcd3882c0e0fff1cb7dfc1d5025b80),(dv 13 (2^39) 0x2dd46cd475104f08481108720343d9a7172bbf9ba0d9447f78e643fe40002ca77e7c6f2e3ef6021c66d2e40132f52ae805c4de07c8177daf56b0008863c25f),(dv 13 (2^38) 0x30b89f2b38deff281bfc716c1ec702865c4238088b366d0046fa3349fe6545ef4a056e3ecdf7c3c27f98dfa33273e3009fa0322df611d6ef3ff379d38f40),(dv 13 (2^39) 0x4f1968ef304b683a7ebe8988d1d0014e764cfbf858d279c3f3ce00397c0393deb51fc1b0e503b0172d7b8ebf034e81fb3e7c70e4cb7ca52c36c9fb34075f9df),(dv 13 (2^38) 0x2e1ea5d448b65f325cffd80287c70576c3f0481f12b96b409ad54936ff3c30ceedfc12a8cac803413674201409916f024b41ecfc01b17dd59020740f385f),(dv 13 (2^39) 0xc0b79c51716af33a6ff0d7f3926404eca700801de2230c801eb2bcbe3e13f1225afd256d2a6f023ec1e0adf8dc09696c025e071e47d3b6e20e8fb9927821df),(dv 13 (2^39) 0x626f9685085c1b1f208068507f004014c2e948f80223a9ea058f63de23e111b4ee180dc68d35f01e488ccb9f5f6143c6804f085269fc981337fdf9f1be7951f)] (dm 13 13 (2^5) 0xc918410986903002384840a9026b9813912210c6352c32709016144e12c85180e83808c428a0610ca00d6748924548c0080af224a032026aa460525e93b4c811000121201d0223c865218d01c8a810065500070a8c7754610b86529ca7250252948002cb419c0401ca0) ![(sv 29 (2^41) 0x442a4d7aefb70eebaaed3377bbc88781003f2de147f9cfd8c5ba54522add039b94ce8c8385e769cf54f26949fe26ccf10497294f93d8c62e50c9c36f51fd7ced64b892c6e29e9feb4cc781b2d30138e0d62548a6671c0dc0d3f74c30d2f166f29e1ccea6),(sv 29 (2^42) 0xa97bd09f89de98f500295810b273bf6a896341006652df296caa6634a1c440550f47b5c04928b586eff496e672d790d227680912af06bd45747146378fbf2abcf1b3d9341e873d251b6cf9f06f0a40bf810d6e0324f200981062ee87343ac8bec58010ea5bae),(sv 29 (2^42) 0x1da4be5489b8390c6c29c2b020086bb745b8a7a77a7823cf1678e4b95340447c1f5ffdfb899876239b88581ed7d5b257810b2ddbb66dae83f08bfc319eecaf65d23fc020f6b82fb2cba9d084c13d71cf5bbdbad79a791c0b09c7f1e7b82b63997c3232c031f06),(sv 29 (2^42) 0xbee9882481dce181a7ca761738052f7ba98a2d342230e0c3a1eb04ed07086fcfed19fd3c7a0aafe58f70b21a7c0db7d274eeb1314279ee8c2b434a1005d1a78479dc9e2cdc827f9ea75148bd378e7b1a9967b5c4c77054cd761fa645d64884d447b5ab64eada),(sv 29 (2^41) 0x507656bf225d9285af0e73ddc916dfa003dca81b48fa39981dfe2229bcf3837837757866a47e136192752a7c977ce5d6f13d2e3d5ccdde10935998a6d312feb7392954562e02faea034a02ce5f6e7e9d7ef6525ad8d787b5af8c2d0dded262a21df0e0fe),(sv 29 (2^41) 0x49cc5eef2a0f5dba4877b3fcad0655797895687e5db848c639a85e1a008b3fa7fb359fedbd6d38a22db6ddc1be8e4e1a0f35bcb513c7b55c6bce096ad8647efbf70c382aa82df0b6b4dbf1d882ee5903610473b34ce4869aeaa87f2207a1a665123eb3d6),(sv 29 (2^42) 0xbb9a8b08dc3cc44c9bae1e1cb2007712c12dcab634f2a8475e267af4fa20fc6778f6966a90470af613ca65cfa2a0611a9cf90e12eb50ab1ae31c643c3b5bf44c4ecf20e3581fd5088c74880d99ac6eea9b9ab792a526c794dd2ef03dee18a80c251d8dae432),(sv 29 (2^42) 0x368e4db9a7263ec056a0bf47692636f02edd871e25ea813380ad9ce3a1f8860f009695ff89c546e44848b04f986ccb34ca481eaa260cf044d64c3404239882541a436a1e68276e71b1499d9f46615afb6cfc4cde0b549c896fe4683f5ac1eb5416407935896),(sv 29 (2^42) 0x1497216c8846da37cdd38fe246a97277d650477b5e81ce22f18ae3138f1755fc51851794328f4391cf3eeac32f4a4f337ee62c3816a401a97ba74c0b1859ca2a5ad5d7c88849750551a4159a0565e8f93ba23cb39cf52fb08b2eb4682105b71cfc451167fc28e),(sv 29 (2^42) 0x14802f30b87ce0fd2a37b20c58cdac17cee74f18be0a6cf87df66ec1357661fd8e72e2a9b48a4dd9ba626bcb7eb5ff218514bbc82a255e35835404249f03537e4a7dfbd9a9188a71367360983304ce596b6a33de63c53fecc4a124add297d7e41c3a45c2c5856),(sv 29 (2^41) 0x33ece526ee193f3d6d15d705173a8113cbeb533d41d02ef539fc32931516fe75118509f39b0fff1ca352ba2e566e06d09f4d445f76fb68f520d13f3611ec8e6a615441cef2ff85a3ba5ef7e38a9b3f1a57bb4ad2406fdc7eff844f3524c26411a1f4c546),(sv 29 (2^42) 0x17076340b8a9688bbd2fc06952959e702fbb7bd8d26617b74bdea62d40051704323705deae851e4be3228a0158d7a52307d582967fef538120d80cdaab50faf9c43aef40b2284bb2403bb190bc387eb94a7ddacf2569243c4ba736eedd556dd5243e6c6c1cef6),(sv 29 (2^42) 0xc718fd5397ab1e752aea88f1fcf7ed12b480e9e622cdf9ecd83a38756b02384bf8c7f61898a7e7a6e6d389123a1f84b787421b123b0785f6d63940daf200ad04c49a9475608dc2126523d80e7b91b1f7a1a6b59e9d56529a0bf1fead77fec46f432ccfe4b81a)] (dv 13 (2^5) 0x612cc682c8662000) (dv 13 (2^1) 0x285) (dv 13 (2^2) 0xa28)
 (.infeasible (sv 13 (2^14) 0x3115850147384b97871c8e1ca17d)))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b29r7ok : b29r7.Valid t29 7 := by decide +kernel
def b29r9 : LengthCase 29 21 := .normal 14
 {base := (sv 21 (2^5) 0x12850a8850d0a146a2285), step := (dv 21 (2^5) 0x2220c450886130503084210842), boundG := (sv 21 (2^5) 0x1124d445951365165149320), var := ![5,7,8,9,10,11,12,13,14,15,16,17,18,19],
  numConst := 10143010919119103090109410109, numCoef := ![(10^23),(3*10^21),(8*10^14),(10^13),(6*10^12),(10^11),(3*10^9),(200000000002*10^8),(10^7),500000,200000000000020000,3000,40000000000000400,20],
  rows := (sr 29 14 (2^6) 0xa344a68a952525344a649ad15b14ae512474d53ab68d122448e1c2458d1c3048b1a28445ca9223669953146cda3654b1a2a58a922654d1524688a200a285050c1828282850688952146b539b295e91aaa68a14232a68a152654a142a68c592456a952f669952264cd00002c58b05ebd8305a916ae628d128589172a48b15252858a91ad50ad6a552911aa54b50a5489080210a95292aa5494949529326489122a5491626548922c4ea552c4ea962a4899527549142844509122222284452a14232a52a152654a142a400012846912a1488d0a642a10522000323489122346912a64689224448911124488888891100000001224144850a0a0a2414000), right := (denseAt (2^6) 0xaa81b0a188a060090c58800c580280188280000000) }
 (.full 2329089562800 ![(dv 14 (2^39) 0x217e211bd84aefd90a0018e55732010ff1a21000d03b27bd02d4884aaff17d63b1e3e1146e03ffcda3044fb0261ae88b0029f3f5d5804d7a5f5100f1663f2c04ebc6acf5f),(dv 14 (2^40) 0xa8119226f178f98386028d17773c0092320cc00167ca71d8015cff30a3f737b38889f1d8d9c855f1cc9a448a01744e7acff11ed6cf8001ea36fe5c093fce6fc402bc581e980),(dv 14 (2^39) 0x1f4c818e0ba23c824840c26021f5206d2a04dc018fb7867c0261e9925bf70123b9bfe465da7d97e0fe9800c027ad9e44c04b8d207781209e0bcebd3513687b00355ca405f),(dv 14 (2^39) 0xb8f5a5cb79f0dff9bff674ff7c90040a977287dd917490af83d9b33edf2779e25f3e27b0bbf2fc7b85f003f8d1ac0cbff2961e3fc80f1606b9e82220d9c6e036711a2e60),(dv 14 (2^39) 0x77460492f9d2ade6ec00183f386fea5d38159fc120a4e4002d19c3a0000a0ee4ecbeca4db4b280112d86e4fd077f4a2a01b36b74c000fee1cba803c6cd48203a1adbe43f),(dv 14 (2^39) 0x83c242d87d15f2f8540aa388a7b8000c1409b7d2bfff50b033a304141f293da49dbe76e4e32a0061e41684fb1315367ff5b37733d80ce7dbd5efda0a8e916f9fc3612a9f),(dv 14 (2^38) 0xd7814b57e305086a0804fa2102742f2c606ac060b2a2ea00bf02d39c005c09cde0189ddf9700cff594f27e4efb980bf08f309e882c4e4745cfd7b5e7dc7db3d19f0c0),(dv 14 (2^39) 0xdd918d2c400e227919f2b971ecd5f0db186cf8036629de7029a724164007341e177ea0c349c2814313eb2601f76640f5f4140d515c095f4bd683d45bdfc85f8e763bb43f),(dv 14 (2^39) 0x1a849135a409f158439f781378236100cf5ddb00a24f98bb01c89632680a32d1734bec0adac5cfc47b813e2046fc9a6cff50abf13dbe1442083e3d06f2547500b0b433620),(dv 14 (2^39) 0x12f4f9c205f07d7b5c0a1c1406ebe28722afdfc36c0085afb3beb87300d090a749800ff983c57ceea42285f91cd823aa01efce5374091c8cc05fe08409e7ffb23b13411f),(dv 14 (2^40) 0x8134a28ba8359afd347f2dc99ce12f0e5fab94bf00e0f3288040bab27fa047023ed2a0045d9e6cc00ed9ec13df0337692d2033593fcd1f0715753bb01d9c521f202de65dbfff),(dv 14 (2^39) 0x9cd926a3b45d4e78bf4cbbab1d1e61c14cce81051da172027c5f843e0ad25a3e44013e74da7fc006a054ef8febe1abe07bf545c60037e66359c1fc3889b7f801967551f),(dv 14 (2^39) 0xee18a2ebfad3322e0602f1de3c00067d25dd0fcafa5567200eb80a1a600e4c5c580093f0e08b00a4254d5200d5564cf001a710581bf6ad2359b01ffe396fc001d5025b7f),(dv 14 (2^39) 0xeb188016fc221ddc07f30227e3a3ea59435d6009352de4ef88ee6ee7802354c58c3e579815c57c8e3b5625f8132f2e7ff756a5d35fe9d7273067ceb08d1940132e0ea23f)] (dm 14 14 (2^5) 0x5942c1048668c63524e421902528835a08219c04710454818600d03214405104301d411a8202a0c900c43204024000e3bc411a125000664900e71c8310084128c0129aa18c5018c8520c443bd0123c0110c0c6892a308670018699100181003000250802505481a48800163500a03958360082028670042611805) ![(sv 29 (2^42) 0x1f7e911fb9df554edd15afa5d4a8d912472adb6c8286581dff4f23992560cafd8c2b6e0430802a7b459728efdb568a996d73ba83d529266f990cbc795b1904fe4923468cb7e8e4d83d301e88ab1433b12bf29c9e7f358186c4d59ce2718c70903c6bdd40c48de),(sv 29 (2^41) 0x4608cfdc2eba7351165e90ba437b2580685fb496dca5be07e00ba890edc6d32e128560bd9963d6452bd2b87096020f3d0d568ca1073032a6bdc09d7125ac6b5d619f61aee960799ee35bc2754c771dcf30a05dd298268f2acefb17bbe4b5e46401521192),(sv 29 (2^42) 0x1558419b975dbea207e84998ea26e145e1209410221fb3d39edec96ba8cb67c9dbcb2de058acf6e263c3ae13e3365818578699da0e8b85d6412146dc444411a5c2db91c409990f37466ee81acd9cb88687962863e554415930d74a3a3a1b2a42c4f0bf9a10a2),(sv 29 (2^42) 0x15c6d745c9382247c6c8a7de3159f6167c073dd142094d926b41e9dc6d1ab3c4ac678a44d18995843558d88812581235036311e0a47054a68318bcf49830096bc86d385168e8285875d1a2975c43cfaadb42244c66752d33843edc70b4c617173417f96974fbe),(sv 29 (2^41) 0x5cf7c639e4320a40fcb66951bf2ad50ec37c761fcccc159dfbabee3bee70d3f2d4f3d832b84bc6ee485f0787a5b19c031eed1eafa15f0c8b2bdc5bd8175d2adf8c42b7aed4a1cc7d7bd73f3fe7ec8d987c032ef38612c11abea9e9dbc5f862b6da3c5496),(sv 29 (2^42) 0xcb48d443a13d8e81e79819f322dbaf4dba2da663632013ed8492d8ade7756fdbe95f9316688219db4dd28d792d076b572fd44105566dd51b051a4658941fc08471ef8e2cd0976a5289cfc955cd9b5ebfbddabe224af312d6116a4e9df5420da7431e5217d3f2),(sv 29 (2^42) 0xae53d93883a6cc2997bbf2551f765106e0ef4a79e4215f123ec2fe5c5c2f5856cda3f3205970c0283ad096a15ef9f697f91bf0c23634e420a4fd47288177508606f24ff1678bf0b9fd5c59a484fc65428cad77d0b293616ceca7a696ed752ff7472c992087ba),(sv 29 (2^42) 0x5c8e4ae78ad8e1f868ab56a22e09754631f256a4e6ac404c4b6603cf0f7fca55f37763613861277c5c3888cbb71bcc90aa5f7a5716206f0446ff4a0540285b6e19b0e3d17f959a2bfab369332ce4394d8645d8f18813eb59730c32f5911d68a3c3eed89214da),(sv 29 (2^41) 0x11ab9ebd2df71f9049bd9cb258784f9e93d19674c1370f16593a4fe022ad5f3e44ce5d6f840a78a0ee149a738a35f5b57f9227ab51465c9272c49e148761c99b6fb3df5e72fc6a957fd974923e2e48c79494330b0d4070097dc77b468dd0a584f1db5786),(sv 29 (2^41) 0x505e8534eac4fd9eddad8d3a17f59d2c0a1179cbcedccbc2751df11b9c5a6f6f6e3baa2b868048705df2357fc168bef04eba504dc9ea002ab1c9361c82ad2e085d1a226e697dad2cdec2d019d831a9172907899b6a6ef399eeb2e4405d6fe622ab8cc66e),(sv 29 (2^42) 0x125c257ff8626d346f00b0f80c0086922feb3058ee12b8a02f2b6894c9371484c5a93d6f518745d997e139ea12ba288d40e203537de117fb129a543571c33645e0a38fe3dd89151adfebf582cd5204195aacd8bda33b4c9a81ea4aa15230aab69c1f5765a7efa),(sv 29 (2^42) 0xa2955380bd6f0ab9da9ea6711c092d899a1e53e6cc6632a1db07116e2fa7cf5f4710b4f959df964d0e809825cdbcf846f625c94a2b395d0a22c42cf2a65a9d9a1abeab7f9895325e8658ed3e634599803957f86e90f36e3a63fe9fada45fb846c11cb04d6a),(sv 29 (2^41) 0x2ee6a2be8667489627760ca27596dcadd3d96fe42398fb7d808ee7e8313d37b1ede78fc8acc42388498d8f8b11595c2869c39c7f664a8653a58b957102b197a9c80606a6ce712b13b42a3d20fc889f0dd20d4bb4ebc986e63e49628aaa426b564b59ab2),(sv 29 (2^42) 0x7ac05da7966421e543fb90717a2f8d39b6bb7d62a69aab7134e2b5bbc73321c2b0a4267aca0235419329a52bd73910b83d966e0852dedb87d4b642a0a24fc18d843819644a9e2420bec7883726ff795784077ca180d7f4b83cf7b2b2a439b6d047078f581282)] (dv 14 (2^4) 0x2024025a16a282) (dv 14 (2^1) 0x37) (dv 14 (2^2) 0xaa8020)
 (.split 4 (-1) (.infeasible (sv 14 (2^19) 0x352a712a4f06386c57eed3eeed9fc0b9009f51eab)) (.infeasible (sv 14 (2^43) 0x9226fef3c0d8303478829942ebb5230e35a3ea39a2919bf656c79b92c0c20af7773f7503b493119a1954e2bdd1f7cddfa0a7d4832958cee))))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b29r9ok : b29r9.Valid t29 9 := by decide +kernel
def cs29 : Fin 5 → LengthCase 29 21 := ![b29r1,b29r3,b29r5,b29r7,b29r9]
theorem classify29 (n : ℕ) (h : RemData n 29) : (n : ℤ) ∈ allowed266181 := by
 apply classify_table t29 t29ok cs29 ?_ n h
 intro i
 fin_cases i
 · exact b29r1ok
 · exact b29r3ok
 · exact b29r5ok
 · exact b29r7ok
 · exact b29r9ok
end D7Digit266181

namespace D7Digit266181
def t31 : GroupTable 31 21 := {
 trees := ![(.atom 2),(.atom 3),(.atom 4),(.atom 5),(.atom 6),(.atom 7),(.atom 8),(.atom 9),(.atom 17),(.atom 18),(.atom 19),(.atom 21),(.join (.atom 11) (.atom 22)),(.atom 23),(.atom 25),(.join (.atom 13) (.atom 26)),(.atom 27),(.join (.atom 14) (.atom 28)),(.atom 29),(.atom 31),(.join (.join (.atom 16) (.last)) (.join (.join (.atom 12) (.atom 24)) (.join (.atom 20) (.join (.atom 15) (.atom 30)))))]
 mapping := ![0,1,2,3,4,5,6,7,20,12,20,15,17,20,20,8,9,10,20,11,12,13,20,14,15,16,17,18,20,19,20]
 reps := ![2,3,4,5,6,7,8,9,17,18,19,21,11,23,25,13,27,14,29,31,10]
 main := 20
 tens := 19
 coefficients := ![(10^30),(10^29),(10^28),(10^27),(10^26),(10^25),(10^24),(10^23),(10^15),(10^14),(10^13),(10^11),(100000000001*10^10),(10^9),(10^7),10000000000001000000,100000,1000000000000010000,1000,10,10100110001000100000101]
}
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem t31ok : t31.Valid := by decide +kernel
def b31r1 : LengthCase 31 21 := .normal 14
 {base := (dv 21 (2^2) 0x20aa288a2aa), step := (dv 21 (2^4) 0x242864a2462c262222222), boundG := (sv 21 (2^5) 0x11949251165449945949320), var := ![5,7,8,9,10,11,12,13,14,15,16,17,18,19],
  numConst := 1111101111111110101110111110101, numCoef := ![(10^25),(3*10^23),(10^15),(6*10^14),(10^13),(3*10^11),(200000000002*10^10),(10^9),50000000,20000000000002000000,300000,4000000000000040000,1000,20],
  rows := (sr 31 14 (2^6) 0x28a100092856b54a760b9d295a855a568a9a253454a9292929a2d5878ed9274ce9bb348eda3460a142868d143858d143868858ab3742d91aa4c851aa68b182c68e162458a912c58a9a2144028c14282860c1414141a2b60ad42166a8bd1a54eada2a50a11953450a932a50a9a2d68bd0a85ab562a58b57aa40000ac52a5232649122c42a14af44a942c48b952458a92962a46b942158a13b052ad72b5e9d2284000aa92a52554a929292932644a14284c9942a589942a4eb11ac4ead62458a912c58a94245088a122444444452a94284654a542a4ca942a4000121508d22542911a14c8505220003264c850a14c990a34a990a2449112222489111111100000001214482890a14141414000), right := (denseAt (2^6) 0x188801a819c01832030029829800c080280188280000000) }
 (.full 144403552893600 ![(dv 14 (2^45) 0x1aae85b9321e6b83a07b21fcc2d22d2d3f83aeb73c1e00f9bef98e280782855e59c04d81857a7bf8f4c78ed01fcea904b1217f103c7ceeec05d7cbb09ca01919eb185ffd8db39612d805ad49f62380),(dv 14 (2^45) 0xb80a61bd4e27ad37a9db062b0cd5717f8f4092c9adfc3a1142990fe2ad60c124001c742096fdfbad4083107fc67b6dfb7e008a140e948c07bfb921df60072dc5c1b7029de435e308018604eaffc0),(dv 14 (2^44) 0x464feab93904ae9f8bca20e034cde73005c023580a00480e4cef900508a277088021bd797f8bffd3a8ffd43f481d34cf3bf671196c698040680ba9840a7578d58abf33ad880924036dbc7dce40),(dv 14 (2^44) 0x71c36cc5ddfa729a7112ff4274c28f74009cec88d2c00643bf305800f52aa4a2bff1b836f7f40b7bd1098dc04e86f9ef13f98d5f22f37f2e4bcfa30403c2ecba9e7f482e516487f89e8b77f87f),(dv 14 (2^45) 0x1923e95a529f27029ae4b9f8de18613e1fb722963e680043fa620987e737301eb5403a2309aa8003eb8e24ced012a1ae0ceafe0dba3a1e6c02b2a77c6e4001a2c50cad01a4f69d4edfe90faf94b0bf),(dv 14 (2^44) 0x135eaa02078cce6698afcf8bf8c019b0047ffec41a7f093d9b9ee7f2d9ceed75ff015e89c77c06e7782199c0618ae0c36006219e343a7f9feac244c809ca769de2804b8d1d1a2c0321fb3f3340),(dv 14 (2^44) 0xe1dcca64b70ffc91bf282068c59497b4017eb969fe3f23505ca8efffafb1f0acff5604c1f9bbf736c0831c7f778796096ff420480344ff5e2db968ac02f1705c4a405c65ae577404dfaf4bb340),(dv 14 (2^44) 0x6664e70a92fc0687c9b6df861a8e2267f3c293493b3fb8c98ce7f3f1c839f12f40a09eee341ff3c51881a5c018e9272b9bf08c7587967fd297f31f280061a44594bfa3bf4e997800beeee2177f),(dv 14 (2^44) 0x3fba3736d3f6e50751f6fffdb96f2bf7f2c37ab1f68069162136380087dcd3bbbfa9d408aaaff8b97682db0054442bcabc0313607c1480e098e1449c00a3b589553f07c1865983f7d1ce985d7f),(dv 14 (2^45) 0x7a349adaa3e3efe1323f0026635124ec036c5ee364800853d17f76007b348de5b402c5595fc5a041e99c0b19013b13c9741800f3fb02d5ffa28992496ff8fa1270ef600b14bdcdbdfe13b8ecb9aff),(dv 14 (2^45) 0x14984e844180a2bd2c4933fa436065929f8bf7500696fc28c1f1f037e174ff75c7c03265d2b10c008a280363a001f17d16357e565c7ccac3f3f7f0b8358008e40ba610fc61e4d7626fe242be8eb2c0),(dv 14 (2^44) 0x75cbb209b2009e2a7d743fb1ebc36480022ff006757f8847abbbb3f715a9e875404a5e4f850007133eb0fec0708ffa995bf611a9a07ebfdbbfec44d8009285ae584057724928fff1455ed95900),(dv 14 (2^45) 0x21c8e2b6518057b1b65d3804264bb30c200ccbd287ccfc94704c5ba7e5e4369cd7bf1d00ef6bdbfb6d0e1813ffc223fadc02febb91a4234000d64cfd3e9f8b2957db42fca916a3b3e801057c8ec380),(dv 14 (2^44) 0xd6ab0bbbdb75d8fc68071061693e7193f931faaebd407054e36d7ff29cf32974bf4d713ec90c04d714303dc068d399e0580a5c47b94d00516f9028dff19da165a4ff26b4f4105bf2bf60888200)] (dm 14 14 (2^5) 0x390044ad02721093ba07214652287a284cb2388b1c08e1a98228985498213014903c106080e12010004e3a0086001033a1c4624ad01c08981e4034f1700860c04d099671094603d0642480318ce048070c86002d62058a7000853260e1881392c07360401ad0b3440a020660a989204d063c0002580141ae08d0e) ![(sv 31 (2^47) 0xa9e6a7f48a47000e886b6be10a72c2599694987c384535f7546dfbd8d36e6635db8b551ddb1fa9e02651506e770c29c176292af908deac3433e113c0b980f77445e5f9ef6f2b3d51b31b85cf894f8ef5a1deed57736cf0faa179238350c7242ad8dcf3787732e8a68fd9f39d7880728970c8d76),(sv 31 (2^47) 0x33d04606907d0003e672fd7178c3d2f935148ea77af15fdfdc7d5e8849b26e1dfbc4bf5c18ad38d10e033c0b0605c9c717fddf3c82343cd98f0c15db5c60745d87629872308434a0a66361081e96a2242fea29361b0f43840666cafc76a0bae6b981ede76ef2cf912ed6631a668facab89b590e),(sv 31 (2^48) 0x387f499d04ca400118e0284226dfe500f5bc38413852a6d27e1969290d3fb19b9751956ae4a2634c48dde3d4b96a0d73abf864e8be37a4b2760ceeb83c9f77fac49e35b682edf1975c34724429615a1b89300fcf6e038226fd9982114685482e5b4d83cfc365dd1dada8f56afebef012083d985b8256),(sv 31 (2^47) 0x16f16eb7658f001610c1331f3ae13bb6540d901ef4f78b72c21a8f0884e4a6928a2a56959113fc449d5756e49a40c75ed56b9045a0870d2fa19efe323d022fcfe01c6863fda3ab61da6668f292077ea7960f16534f0910ce323ac881186b7b177fd36aa784d726f8ea60f7abfd97a996debacb2),(sv 31 (2^47) 0x97cbf9a99b670017326553af634b7ae0ab55872d021e996b51aa93f118fba52d613a9ad870739d377cf2fa1cc6fbe480b7425a275119ccda5e14d429a9b696321d36a8a66a9ac9874330786b70de825b7199cb07270fa2f1899a299b2f8651bf88ce7e3eed38ce84f846bb091790ed57ca3885a),(sv 31 (2^48) 0x1828f62b4b83400100a251aa26e01f2a429f2895ec581b174e1a43101c76f6861197da0468af790fc0c188f5de574cb985d90103ac5e15ef03977cb3fca91e458edd241d810c4d718206b15cebb95c3658bc4b3688589e77c5169f829db5c2b5eaa1c3601d63609cbe2f654d54b0d790a1575eca19d2),(sv 31 (2^47) 0x6d79c377c407000c7a12ad5158bde9f0ebe79a11749af685c6764493e66ca837871457b6334261aafb875d1807343e4cd1ab57eb1f0deddcd74b55ac0e6fc1f1f88088c2a87c7156a3d5e8ddd39b9a2f77caf396d553ea5cce95d0c7160908a46fbee168dd4c13aa0bfba6d5f19f81b45316ae2),(sv 31 (2^48) 0x992c7cd132640003d193e1be5f64bb351e028427d4e4dd72a8120ec98cddf886a5f228cc7a9e59484b4c5d1281f859b6ad85bb26d562c36597a70917725300287dc65388a815567cbc1f10e8e0f4d085847341b1958e209654866822b9b9280d28afed0168b66d2792374931c97fc51dd289b24e2f6),(sv 31 (2^47) 0xd5593c01e46f001404a03e5f18407739843d9e17ba8f55bdd0567b47e650ed768ede701511b334232ae8d795ed608b4c769a40bc2ba21a1e0b4c6b69bdbac534cf7548ae3864bf480a2a23e6fc8676e29b12ef5d35571a2cd56d89935db9505a1e96316fb32f07f316ee86f6aa95effb1af668a),(sv 31 (2^47) 0xbed06342f000327d3f4bf57744a990075805b9214a6ee5c0e56b9db4cefa4a46b30d956309cec922cbba6202c8608d0dd1e48381baf0c130ce705592f97bdbc2d68ab4ea9edc252ee914892858ae993bc09dedb3a82031db637875541efbec7dbc90f0781e3cf85f664822793219deaea792),(sv 31 (2^47) 0xca9d30ec4c9f0005c995e83119c00e803c7ebf11cf4e4e34cc61cd66ce536c92a375e5c5178dc40ddbac73799126748a10fa7d71f4fdeaffcd773b188ddd7910101ef9369b278a8daee52ec459a1f237228f837da953032ba2ee7ca3bd418fb1d0dd91d83d97a4b6ed18f06b8a9f69d1666e7ba),(sv 31 (2^47) 0xececf7fcb42f000340f2d0415ce6d72bd32aad82f772e09ec38aa35863ace80e4c7f5196f49a4dfdf9cdbbf9db401831127df940f92d7a3fa64ab7209fef60732a7aa8930df5b30dbaf62f57c4d5ead6761b932ced59933f477491b0af06884810ba2252117254e1aeceacf3d9883cfc1387a1e),(sv 31 (2^48) 0x303aff29c7e0400053acfa7c28142564f43499e7374fb5106242d84e074fdb85afc97f813be4bb3e15065a5415291fa907e86a11548ae27297ff135950c1289f32bc49658969363eca56556d41042ac229ff68112e7d3a7c7ea75863989497409bc9ebde7a7148b5696fe2cb8bbe7551f13ecc75d15e),(sv 31 (2^47) 0xc605af58b08b000708a5348120e1eba974daaa912e04f00c42499c5fbc2f62661b59256d557140e9ad93deecc466a2ec55d7d5f4ffd11c2d1baf2cb98a0bc4860ddef98f5a55129a4f701e6ad2183625537ec5ee9b6c07f157fad0a945a7973c45880c853ee630c99fec2de136836e427a2f552)] ![2,5,4,4,6,5,8,12,(-5),0,5,2,9,5] (dv 14 (2^1) 0x2248) (dv 14 (2^2) 0x202)
 (.infeasible (sv 14 (2^17) 0x71d58139c8a82313f36597662c87852bd)))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b31r1ok : b31r1.Valid t31 1 := by decide +kernel
def b31r3 : LengthCase 31 21 := .normal 14
 {base := (sv 21 (2^3) 0x34d2e94d35bba5), step := (dv 21 (2^4) 0x242864a2462c262222222), boundG := (sv 21 (2^5) 0x1194535116544d945949320), var := ![5,7,8,9,10,11,12,13,14,15,16,17,18,19],
  numConst := 1033303031313330303010331030303, numCoef := ![(10^25),(3*10^23),(10^15),(6*10^14),(10^13),(3*10^11),(200000000002*10^10),(10^9),50000000,20000000000002000000,300000,4000000000000040000,1000,20],
  rows := (sr 31 14 (2^6) 0x28a100092856b54a760b9d295a855a568a9a253454a9292929a2d5878ed9274ce9bb348eda3460a142868d143858d143868858ab3742d91aa4c851aa68b182c68e162458a912c58a9a2144028c14282860c1414141a2b60ad42166a8bd1a54eada2a50a11953450a932a50a9a2d68bd0a85ab562a58b57aa40000ac52a5232649122c42a14af44a942c48b952458a92962a46b942158a13b052ad72b5e9d2284000aa92a52554a929292932644a14284c9942a589942a4eb11ac4ead62458a912c58a94245088a122444444452a94284654a542a4ca942a4000121508d22542911a14c8505220003264c850a14c990a34a990a2449112222489111111100000001214482890a14141414000), right := (denseAt (2^6) 0x8c1493051800891c380308788514608180088008000080) }
 (.full 144403552893600 ![(dv 14 (2^45) 0x1aae85b9321e6b83a07b21fcc2d22d2d3f83aeb73c1e00f9bef98e280782855e59c04d81857a7bf8f4c78ed01fcea904b1217f103c7ceeec05d7cbb09ca01919eb185ffd8db39612d805ad49f62380),(dv 14 (2^45) 0xb80a61bd4e27ad37a9db062b0cd5717f8f4092c9adfc3a1142990fe2ad60c124001c742096fdfbad4083107fc67b6dfb7e008a140e948c07bfb921df60072dc5c1b7029de435e308018604eaffc0),(dv 14 (2^44) 0x464feab93904ae9f8bca20e034cde73005c023580a00480e4cef900508a277088021bd797f8bffd3a8ffd43f481d34cf3bf671196c698040680ba9840a7578d58abf33ad880924036dbc7dce40),(dv 14 (2^44) 0x71c36cc5ddfa729a7112ff4274c28f74009cec88d2c00643bf305800f52aa4a2bff1b836f7f40b7bd1098dc04e86f9ef13f98d5f22f37f2e4bcfa30403c2ecba9e7f482e516487f89e8b77f87f),(dv 14 (2^45) 0x1923e95a529f27029ae4b9f8de18613e1fb722963e680043fa620987e737301eb5403a2309aa8003eb8e24ced012a1ae0ceafe0dba3a1e6c02b2a77c6e4001a2c50cad01a4f69d4edfe90faf94b0bf),(dv 14 (2^44) 0x135eaa02078cce6698afcf8bf8c019b0047ffec41a7f093d9b9ee7f2d9ceed75ff015e89c77c06e7782199c0618ae0c36006219e343a7f9feac244c809ca769de2804b8d1d1a2c0321fb3f3340),(dv 14 (2^44) 0xe1dcca64b70ffc91bf282068c59497b4017eb969fe3f23505ca8efffafb1f0acff5604c1f9bbf736c0831c7f778796096ff420480344ff5e2db968ac02f1705c4a405c65ae577404dfaf4bb340),(dv 14 (2^44) 0x6664e70a92fc0687c9b6df861a8e2267f3c293493b3fb8c98ce7f3f1c839f12f40a09eee341ff3c51881a5c018e9272b9bf08c7587967fd297f31f280061a44594bfa3bf4e997800beeee2177f),(dv 14 (2^44) 0x3fba3736d3f6e50751f6fffdb96f2bf7f2c37ab1f68069162136380087dcd3bbbfa9d408aaaff8b97682db0054442bcabc0313607c1480e098e1449c00a3b589553f07c1865983f7d1ce985d7f),(dv 14 (2^45) 0x7a349adaa3e3efe1323f0026635124ec036c5ee364800853d17f76007b348de5b402c5595fc5a041e99c0b19013b13c9741800f3fb02d5ffa28992496ff8fa1270ef600b14bdcdbdfe13b8ecb9aff),(dv 14 (2^45) 0x14984e844180a2bd2c4933fa436065929f8bf7500696fc28c1f1f037e174ff75c7c03265d2b10c008a280363a001f17d16357e565c7ccac3f3f7f0b8358008e40ba610fc61e4d7626fe242be8eb2c0),(dv 14 (2^44) 0x75cbb209b2009e2a7d743fb1ebc36480022ff006757f8847abbbb3f715a9e875404a5e4f850007133eb0fec0708ffa995bf611a9a07ebfdbbfec44d8009285ae584057724928fff1455ed95900),(dv 14 (2^45) 0x21c8e2b6518057b1b65d3804264bb30c200ccbd287ccfc94704c5ba7e5e4369cd7bf1d00ef6bdbfb6d0e1813ffc223fadc02febb91a4234000d64cfd3e9f8b2957db42fca916a3b3e801057c8ec380),(dv 14 (2^44) 0xd6ab0bbbdb75d8fc68071061693e7193f931faaebd407054e36d7ff29cf32974bf4d713ec90c04d714303dc068d399e0580a5c47b94d00516f9028dff19da165a4ff26b4f4105bf2bf60888200)] (dm 14 14 (2^5) 0x390044ad02721093ba07214652287a284cb2388b1c08e1a98228985498213014903c106080e12010004e3a0086001033a1c4624ad01c08981e4034f1700860c04d099671094603d0642480318ce048070c86002d62058a7000853260e1881392c07360401ad0b3440a020660a989204d063c0002580141ae08d0e) ![(sv 31 (2^47) 0xa9e6a7f48a47000e886b6be10a72c2599694987c384535f7546dfbd8d36e6635db8b551ddb1fa9e02651506e770c29c176292af908deac3433e113c0b980f77445e5f9ef6f2b3d51b31b85cf894f8ef5a1deed57736cf0faa179238350c7242ad8dcf3787732e8a68fd9f39d7880728970c8d76),(sv 31 (2^47) 0x33d04606907d0003e672fd7178c3d2f935148ea77af15fdfdc7d5e8849b26e1dfbc4bf5c18ad38d10e033c0b0605c9c717fddf3c82343cd98f0c15db5c60745d87629872308434a0a66361081e96a2242fea29361b0f43840666cafc76a0bae6b981ede76ef2cf912ed6631a668facab89b590e),(sv 31 (2^48) 0x387f499d04ca400118e0284226dfe500f5bc38413852a6d27e1969290d3fb19b9751956ae4a2634c48dde3d4b96a0d73abf864e8be37a4b2760ceeb83c9f77fac49e35b682edf1975c34724429615a1b89300fcf6e038226fd9982114685482e5b4d83cfc365dd1dada8f56afebef012083d985b8256),(sv 31 (2^47) 0x16f16eb7658f001610c1331f3ae13bb6540d901ef4f78b72c21a8f0884e4a6928a2a56959113fc449d5756e49a40c75ed56b9045a0870d2fa19efe323d022fcfe01c6863fda3ab61da6668f292077ea7960f16534f0910ce323ac881186b7b177fd36aa784d726f8ea60f7abfd97a996debacb2),(sv 31 (2^47) 0x97cbf9a99b670017326553af634b7ae0ab55872d021e996b51aa93f118fba52d613a9ad870739d377cf2fa1cc6fbe480b7425a275119ccda5e14d429a9b696321d36a8a66a9ac9874330786b70de825b7199cb07270fa2f1899a299b2f8651bf88ce7e3eed38ce84f846bb091790ed57ca3885a),(sv 31 (2^48) 0x1828f62b4b83400100a251aa26e01f2a429f2895ec581b174e1a43101c76f6861197da0468af790fc0c188f5de574cb985d90103ac5e15ef03977cb3fca91e458edd241d810c4d718206b15cebb95c3658bc4b3688589e77c5169f829db5c2b5eaa1c3601d63609cbe2f654d54b0d790a1575eca19d2),(sv 31 (2^47) 0x6d79c377c407000c7a12ad5158bde9f0ebe79a11749af685c6764493e66ca837871457b6334261aafb875d1807343e4cd1ab57eb1f0deddcd74b55ac0e6fc1f1f88088c2a87c7156a3d5e8ddd39b9a2f77caf396d553ea5cce95d0c7160908a46fbee168dd4c13aa0bfba6d5f19f81b45316ae2),(sv 31 (2^48) 0x992c7cd132640003d193e1be5f64bb351e028427d4e4dd72a8120ec98cddf886a5f228cc7a9e59484b4c5d1281f859b6ad85bb26d562c36597a70917725300287dc65388a815567cbc1f10e8e0f4d085847341b1958e209654866822b9b9280d28afed0168b66d2792374931c97fc51dd289b24e2f6),(sv 31 (2^47) 0xd5593c01e46f001404a03e5f18407739843d9e17ba8f55bdd0567b47e650ed768ede701511b334232ae8d795ed608b4c769a40bc2ba21a1e0b4c6b69bdbac534cf7548ae3864bf480a2a23e6fc8676e29b12ef5d35571a2cd56d89935db9505a1e96316fb32f07f316ee86f6aa95effb1af668a),(sv 31 (2^47) 0xbed06342f000327d3f4bf57744a990075805b9214a6ee5c0e56b9db4cefa4a46b30d956309cec922cbba6202c8608d0dd1e48381baf0c130ce705592f97bdbc2d68ab4ea9edc252ee914892858ae993bc09dedb3a82031db637875541efbec7dbc90f0781e3cf85f664822793219deaea792),(sv 31 (2^47) 0xca9d30ec4c9f0005c995e83119c00e803c7ebf11cf4e4e34cc61cd66ce536c92a375e5c5178dc40ddbac73799126748a10fa7d71f4fdeaffcd773b188ddd7910101ef9369b278a8daee52ec459a1f237228f837da953032ba2ee7ca3bd418fb1d0dd91d83d97a4b6ed18f06b8a9f69d1666e7ba),(sv 31 (2^47) 0xececf7fcb42f000340f2d0415ce6d72bd32aad82f772e09ec38aa35863ace80e4c7f5196f49a4dfdf9cdbbf9db401831127df940f92d7a3fa64ab7209fef60732a7aa8930df5b30dbaf62f57c4d5ead6761b932ced59933f477491b0af06884810ba2252117254e1aeceacf3d9883cfc1387a1e),(sv 31 (2^48) 0x303aff29c7e0400053acfa7c28142564f43499e7374fb5106242d84e074fdb85afc97f813be4bb3e15065a5415291fa907e86a11548ae27297ff135950c1289f32bc49658969363eca56556d41042ac229ff68112e7d3a7c7ea75863989497409bc9ebde7a7148b5696fe2cb8bbe7551f13ecc75d15e),(sv 31 (2^47) 0xc605af58b08b000708a5348120e1eba974daaa912e04f00c42499c5fbc2f62661b59256d557140e9ad93deecc466a2ec55d7d5f4ffd11c2d1baf2cb98a0bc4860ddef98f5a55129a4f701e6ad2183625537ec5ee9b6c07f157fad0a945a7973c45880c853ee630c99fec2de136836e427a2f552)] (dv 14 (2^5) 0xc5028c43285c3a886) (dv 14 (2^1) 0x2211) (sv 14 (2^2) 0x528)
 (.infeasible (sv 14 (2^12) 0xb4d0a151fd09cef7a849a)))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b31r3ok : b31r3.Valid t31 3 := by decide +kernel
def b31r5 : LengthCase 31 21 := .normal 13
 {base := (sv 21 (2^4) 0x150a92854aa4d551525), step := (dv 21 (2^4) 0x242864a24622262222222), boundG := (sv 21 (2^5) 0x8ca49288b2a24ca949320), var := ![5,7,8,10,11,12,13,14,15,16,17,18,19],
  numConst := 1210505251511550505210501210505, numCoef := ![(10^25),(3*10^23),(10^15),(10^13),(3*10^11),(200000000002*10^10),(10^9),50000000,20000000000002000000,300000,4000000000000040000,1000,20],
  rows := (sr 31 13 (2^6) 0x145080092856b54a760b9d2942ad2b454d129a2a5494a929a2d5878ed9274ce99a476d1a3050a143468a1c3450e1a2162acdd0b646a90a354d163058d1c2c48b152c58a9a21440518285050c1828305068ad82b50859aa2f4a9d5b454a14232a68a152a50a9a2d68bd0a85ab562a5abd520000ac52a5232649122c50a57a254a16245ca922c54a962a46b942158a13b052ad5af4e9142000aa92a52554a929525264c894285099328549942a4eb11ac4ead62458a962c54a1228445091222244452a94284654a542a54a152000121508d22542911a14282910003264c850a14c990a34c85122488911124488891110000000485120a24285050a0a000), right := (denseAt (2^6) 0x381007b062ca1888890008c818014480200188100000000) }
 (.full 144403552893600 ![(dv 13 (2^44) 0x9c83a8ecae04f77f0b3f7fc73e38f0f802960819207f43f466fd7bf6d961417a7fb7b658203c02386756c23f5fa6d0cf2bf22bbb1f408068d42b16f3f0c5d00756c07990ee934ff),(dv 13 (2^44) 0xc3a3dcf47ff72aafe118c07a9795d103f9b1f792df7f864d28d1a004e5ecb1dec04d20aff3bbf4ae4e3619007818862f8c009e86eaa2bf42fb37556bf09a6abf6f7f4e8e04e8680),(dv 13 (2^44) 0x3029ecfc5308ce207c82a0dc46add69402cafce1cc004c5d0dced40d2750ae887f06728afb4bf20a6f215b7f851305b1ebf6ab77edfabf024b2a357ff49ed221d97f89758f12140),(dv 13 (2^44) 0x3ec1daddb4f11aa8ea97a013d7bc6b4bf1dfc1572f3f4efe4f972ff6c0c307780096f78d343c02112819d6bf8258ece29ff8e2d67d63805eda29fa6ff7fd5226aeff4b07be0f6c0),(dv 13 (2^44) 0x2c6a4b4dd50a817659549f1c03e1c9d001b43b37f4ff26e7c984e3f9cb7b53d5401c02e32204067d77dd337f6667bf29580fd9624579005bbc6531aff07da5c7d7ff3da32bcefbf),(dv 13 (2^44) 0xc8f4e006d0715d0a38cdf003dcfd6cec0ba41b55db3f75f0eb9a90043595a458bf43e62cfc5bf0507208cd7f22f36ea8b3f38ce6c4d8007cbf4d6b4c0046901897ff504be8d653f),(dv 13 (2^44) 0x60df59b229753ad1ea92d0508284f2ec07020aa847c0f89c8f2933f478b6bf008097cf8e4e0c0bea52e13c8007bc60b903f44a9e18ce4010b1bb74cbf7e273d395bf404bf61db00),(dv 13 (2^44) 0xa12ee2e55f7b159330a3ef39cabfb61bf42fd014d43f300bc0859c032eb5ce733f4df7c776b8023ceea93bbf4fc1ee7a1c08d2e1e9a7c034a4e4fe340232a43d83c068d1846d100),(dv 13 (2^44) 0x2b6330dbad7bb3bdae182f782103ae64065fc01b49bf583beb3617f3e6f41a0200985616fbb804d65007c30020ce0c1f3ff2c1384929003dcd3fe3b8034480550c3f7d277202a00),(dv 13 (2^44) 0x16444d90eef661f5689c201815c1b933f4a961ae3300229908a5a0086477d1bbc0374dd1a643f74bc201453f2971ee46a7f2bcd0eb14bf494ffdf17bf857506a43c014f69b6633f),(dv 13 (2^44) 0x607b14c14673c5c227b50f34e8989f1400719d251e801022e1fccff3ec22d8ab009ed0854ef800f2bbf9c3c06d8364a49c010880291c401958ef218bfa5d1295167f390ee1d1c7f),(dv 13 (2^44) 0x96b60ecf8686fe2974e9508b14b8533ff085f94250c07c8f6115f00772f3e4ae400840f3e07402ad655a0dff3078c838ec062f6d4c750021be5db05804bfefcd58804477bf1ed3f),(dv 13 (2^43) 0x5137c8a71d86d15e35e0e0fa62027f2fdec0c9355dfffd04c7493f2c7832d0d013cf939422021ccab3fe9ffb0ed44d1807276027a40060250362600040d391d2074897c28a7f)] (dm 13 13 (2^5) 0x470637192f02a80662806b220c031c601c64641103a9a48ade87183054409160081ba21b18005c8ce584ec246454281251d8a614229120260566514422812a801e40c8013546aa14a2002651808ba88f1211d2010616a8c62c0081448003181a9900010a64c1c314e4b) ![(sv 31 (2^47) 0xcfc49a0e526f001373595f3f6cccd8ffc3c783be61947afdcf98b4c4fce423e02b5e4aa41556c374bd4a5fc841a9c2d8556067b232790ac9a7186b8e5f30795f1b44c80ff00e1d982b8638f39717de1e70966498434bcf5cba75f1a909f64f7304ed39e7a000ecc55dd58efbfe94a4816885db2),(sv 31 (2^47) 0x2cf5150e1311000c919a62a155f048c79a0c9ed20cdaea065475f5250d5eeabef38c51219530e59830d9164b19ccab1c93aa8f63b161ee0fb4529f0c1d2277f5b9a7980fbf1ea3275fdfbcb08596a62a8a3ac461d56e11a8d5bddf806d23a29239b1fc63813b50dc01804a41c198b77df83d3da),(sv 31 (2^47) 0x45f2fbf9e3390015fe5454d15b9fac5cbb0abd312f584947df8192e35580ac5023e1c650ffb4fc9cbcce56a6f4647cdff1b2a5e096c76e5eebb8e8c7de5d716c5b8fd8ce05c2f4bf9bc233e57a7cce014a128ed6152dc90077d630a7b2bf3e567b8c60cf87757ffc1f7d7dee85977007b6684b6),(sv 31 (2^48) 0x14bd167e93640018027a42620680d17558d58cad7d96e322211685f752d3a97f306364b0bec1b3a29c0b4722a19fc2bdde81ba37393642209222b2653e54fdeafce950e8587fac15e97f41b0948c55078e46c85cf31d2453ea504ee4ec0d34210170e605adf107114233ba8e01b8cb16d491ccb6b3a),(sv 31 (2^48) 0x2c21c1dc286a40013b955b2de3eb4cc25dfc9808a579b583866c9c09505e4997e64505fdd8a521c57132be7822c9d4bec2d834ed6f85336a39e7706def2511b6c5d50a1984ae35a8913fb5d701ef59cd9956ff99d87cd6138cb93f6e6eadd32e3d3b845ad6a965a902abf0ff983ce591b704187d5492),(sv 31 (2^47) 0x6391291ea513000cd8f20dcf2d40ca3fe43381c5eaf90f63d4d296f4621961c5118c41531e699f813e407e111bfcca4474551f23abd1bed2d134b91c88b059f0b819293a4a0354a0e36a219a98c98e1ca605e9437d1a693919d419cfae81948105aa498c941c76d4b67d4bb2ad80aa9f614a87a),(sv 31 (2^48) 0x3b8da0ff387140014933009827f84eb8c406493aa1a0c1248a6096aac439f48a2505c9c01e6c7c5ffa958af3ca4098cd37d952cc8dc1cd56816e85b84d9151d3f7c832728d3822052bc173222dae70e27992b7bfd4f0161410310af3f693f811a95329511716e429e021662b010b565201ecbd57a98e),(sv 31 (2^47) 0x353fd5322b350010c55cde416b58d3648e65ba298ec514eadf72d76f1762ec3391b42e0352aac3f70cf8d00c493cb023909c3b11fb1e88bbbe2665b93cde147f1a4c5884d41806b3125bdad0d275c211d33939f83b5121de9e592de6157f27e179b508da2899a7d4833e2be8bc9d5d56f1bfc4a),(sv 31 (2^47) 0x25ebf3cf0e650014064fae813654aca59b93aa98fd29dfb4cf86fdd4416aa7823971f50737a096fd54d691b112a2d93932d147db109e8cac15c39f21e852f5b3a3a18923d3d198408eec1155872962f1516436b3117fa6b267b326fc17e27d3716f746ab06e0f3ce857d95da079006877190a86),(sv 31 (2^47) 0x1e6cf1d9aaf700035aa8394f15500028d19ca86808dadc8fd4b7764a0806e807ca39d71193d5eacdd24616fae423c169f2080db665ae0c8841cf9bb57b358f12f5b219ed7f2be037e6c1846c56efdee31b4d0f65d90ca0d71ecc5294fa0e1d3080e9a352d33ae7dcd11bb602a390b768f44d1a2),(sv 31 (2^48) 0x3e943fd77bb400124233c83e25e97504388e8b9fe540ab5f2813f64668ee380a27e0e68de23595e3ee52235c888abb571e925319156044ef29ce75b010d7191924e3f1a87c6ae5f059694dc4b734c7729f46aca0b1a7a7cc5d5dff148950692fdaf8056826996b59de1cdb74d964d10f05f2f638682),(sv 31 (2^48) 0x34f04f493976c0015e8e0ff9e45e562944a7e9de21d1a4967a48f5bb0a622291e9d047a72967df12c1b7a834378e2aed3e099ec0c5b13d03004263e02b35766ad00c4b788a471e413720b357a2c55583b90d309b94b0f222f1027fef08914c8c0d1c17434db572bf6e2d9a806d747c711e846a3e16f2),(sv 31 (2^48) 0x8aab9ce6353400254ab7173e5b095f2152348747dde286b3a4735adce3b57908d1380c683abe33881707252559c8593c8a84910fff1e83ead397e21188b016e2fb16eb4902cbf680d6e35c92d87f8c15995e739a69c5e756e4707e66aab54c697a6d260c7dfb930e428e594c2b38b71f6d0cf521a0a)] (dv 13 (2^5) 0x16419285282f92841) (dv 13 (2^1) 0x819) (dv 13 (2^2) 0xa009)
 (.infeasible (sv 13 (2^19) 0xae193cc21665595ed930704cf2f7b7be65b)))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b31r5ok : b31r5.Valid t31 5 := by decide +kernel
def b31r7 : LengthCase 31 21 := .normal 14
 {base := (dv 21 (2^4) 0xe0062240220202e024622), step := (dv 21 (2^4) 0x242864a2462c262222222), boundG := (sv 21 (2^5) 0x11945251165449945949320), var := ![5,7,8,9,10,11,12,13,14,15,16,17,18,19],
  numConst := 1132107171713770107110721130707, numCoef := ![(10^25),(3*10^23),(10^15),(6*10^14),(10^13),(3*10^11),(200000000002*10^10),(10^9),50000000,20000000000002000000,300000,4000000000000040000,1000,20],
  rows := (sr 31 14 (2^6) 0x28a100092856b54a760b9d295a855a568a9a253454a9292929a2d5878ed9274ce9bb348eda3460a142868d143858d143868858ab3742d91aa4c851aa68b182c68e162458a912c58a9a2144028c14282860c1414141a2b60ad42166a8bd1a54eada2a50a11953450a932a50a9a2d68bd0a85ab562a58b57aa40000ac52a5232649122c42a14af44a942c48b952458a92962a46b942158a13b052ad72b5e9d2284000aa92a52554a929292932644a14284c9942a589942a4eb11ac4ead62458a912c58a94245088a122444444452a94284654a542a4ca942a4000121508d22542911a14c8505220003264c850a14c990a34a990a2449112222489111111100000001214482890a14141414000), right := (denseAt (2^6) 0x28614a30230a0811c080508088514588180208008000080) }
 (.full 144403552893600 ![(dv 14 (2^45) 0x1aae85b9321e6b83a07b21fcc2d22d2d3f83aeb73c1e00f9bef98e280782855e59c04d81857a7bf8f4c78ed01fcea904b1217f103c7ceeec05d7cbb09ca01919eb185ffd8db39612d805ad49f62380),(dv 14 (2^45) 0xb80a61bd4e27ad37a9db062b0cd5717f8f4092c9adfc3a1142990fe2ad60c124001c742096fdfbad4083107fc67b6dfb7e008a140e948c07bfb921df60072dc5c1b7029de435e308018604eaffc0),(dv 14 (2^44) 0x464feab93904ae9f8bca20e034cde73005c023580a00480e4cef900508a277088021bd797f8bffd3a8ffd43f481d34cf3bf671196c698040680ba9840a7578d58abf33ad880924036dbc7dce40),(dv 14 (2^44) 0x71c36cc5ddfa729a7112ff4274c28f74009cec88d2c00643bf305800f52aa4a2bff1b836f7f40b7bd1098dc04e86f9ef13f98d5f22f37f2e4bcfa30403c2ecba9e7f482e516487f89e8b77f87f),(dv 14 (2^45) 0x1923e95a529f27029ae4b9f8de18613e1fb722963e680043fa620987e737301eb5403a2309aa8003eb8e24ced012a1ae0ceafe0dba3a1e6c02b2a77c6e4001a2c50cad01a4f69d4edfe90faf94b0bf),(dv 14 (2^44) 0x135eaa02078cce6698afcf8bf8c019b0047ffec41a7f093d9b9ee7f2d9ceed75ff015e89c77c06e7782199c0618ae0c36006219e343a7f9feac244c809ca769de2804b8d1d1a2c0321fb3f3340),(dv 14 (2^44) 0xe1dcca64b70ffc91bf282068c59497b4017eb969fe3f23505ca8efffafb1f0acff5604c1f9bbf736c0831c7f778796096ff420480344ff5e2db968ac02f1705c4a405c65ae577404dfaf4bb340),(dv 14 (2^44) 0x6664e70a92fc0687c9b6df861a8e2267f3c293493b3fb8c98ce7f3f1c839f12f40a09eee341ff3c51881a5c018e9272b9bf08c7587967fd297f31f280061a44594bfa3bf4e997800beeee2177f),(dv 14 (2^44) 0x3fba3736d3f6e50751f6fffdb96f2bf7f2c37ab1f68069162136380087dcd3bbbfa9d408aaaff8b97682db0054442bcabc0313607c1480e098e1449c00a3b589553f07c1865983f7d1ce985d7f),(dv 14 (2^45) 0x7a349adaa3e3efe1323f0026635124ec036c5ee364800853d17f76007b348de5b402c5595fc5a041e99c0b19013b13c9741800f3fb02d5ffa28992496ff8fa1270ef600b14bdcdbdfe13b8ecb9aff),(dv 14 (2^45) 0x14984e844180a2bd2c4933fa436065929f8bf7500696fc28c1f1f037e174ff75c7c03265d2b10c008a280363a001f17d16357e565c7ccac3f3f7f0b8358008e40ba610fc61e4d7626fe242be8eb2c0),(dv 14 (2^44) 0x75cbb209b2009e2a7d743fb1ebc36480022ff006757f8847abbbb3f715a9e875404a5e4f850007133eb0fec0708ffa995bf611a9a07ebfdbbfec44d8009285ae584057724928fff1455ed95900),(dv 14 (2^45) 0x21c8e2b6518057b1b65d3804264bb30c200ccbd287ccfc94704c5ba7e5e4369cd7bf1d00ef6bdbfb6d0e1813ffc223fadc02febb91a4234000d64cfd3e9f8b2957db42fca916a3b3e801057c8ec380),(dv 14 (2^44) 0xd6ab0bbbdb75d8fc68071061693e7193f931faaebd407054e36d7ff29cf32974bf4d713ec90c04d714303dc068d399e0580a5c47b94d00516f9028dff19da165a4ff26b4f4105bf2bf60888200)] (dm 14 14 (2^5) 0x390044ad02721093ba07214652287a284cb2388b1c08e1a98228985498213014903c106080e12010004e3a0086001033a1c4624ad01c08981e4034f1700860c04d099671094603d0642480318ce048070c86002d62058a7000853260e1881392c07360401ad0b3440a020660a989204d063c0002580141ae08d0e) ![(sv 31 (2^47) 0xa9e6a7f48a47000e886b6be10a72c2599694987c384535f7546dfbd8d36e6635db8b551ddb1fa9e02651506e770c29c176292af908deac3433e113c0b980f77445e5f9ef6f2b3d51b31b85cf894f8ef5a1deed57736cf0faa179238350c7242ad8dcf3787732e8a68fd9f39d7880728970c8d76),(sv 31 (2^47) 0x33d04606907d0003e672fd7178c3d2f935148ea77af15fdfdc7d5e8849b26e1dfbc4bf5c18ad38d10e033c0b0605c9c717fddf3c82343cd98f0c15db5c60745d87629872308434a0a66361081e96a2242fea29361b0f43840666cafc76a0bae6b981ede76ef2cf912ed6631a668facab89b590e),(sv 31 (2^48) 0x387f499d04ca400118e0284226dfe500f5bc38413852a6d27e1969290d3fb19b9751956ae4a2634c48dde3d4b96a0d73abf864e8be37a4b2760ceeb83c9f77fac49e35b682edf1975c34724429615a1b89300fcf6e038226fd9982114685482e5b4d83cfc365dd1dada8f56afebef012083d985b8256),(sv 31 (2^47) 0x16f16eb7658f001610c1331f3ae13bb6540d901ef4f78b72c21a8f0884e4a6928a2a56959113fc449d5756e49a40c75ed56b9045a0870d2fa19efe323d022fcfe01c6863fda3ab61da6668f292077ea7960f16534f0910ce323ac881186b7b177fd36aa784d726f8ea60f7abfd97a996debacb2),(sv 31 (2^47) 0x97cbf9a99b670017326553af634b7ae0ab55872d021e996b51aa93f118fba52d613a9ad870739d377cf2fa1cc6fbe480b7425a275119ccda5e14d429a9b696321d36a8a66a9ac9874330786b70de825b7199cb07270fa2f1899a299b2f8651bf88ce7e3eed38ce84f846bb091790ed57ca3885a),(sv 31 (2^48) 0x1828f62b4b83400100a251aa26e01f2a429f2895ec581b174e1a43101c76f6861197da0468af790fc0c188f5de574cb985d90103ac5e15ef03977cb3fca91e458edd241d810c4d718206b15cebb95c3658bc4b3688589e77c5169f829db5c2b5eaa1c3601d63609cbe2f654d54b0d790a1575eca19d2),(sv 31 (2^47) 0x6d79c377c407000c7a12ad5158bde9f0ebe79a11749af685c6764493e66ca837871457b6334261aafb875d1807343e4cd1ab57eb1f0deddcd74b55ac0e6fc1f1f88088c2a87c7156a3d5e8ddd39b9a2f77caf396d553ea5cce95d0c7160908a46fbee168dd4c13aa0bfba6d5f19f81b45316ae2),(sv 31 (2^48) 0x992c7cd132640003d193e1be5f64bb351e028427d4e4dd72a8120ec98cddf886a5f228cc7a9e59484b4c5d1281f859b6ad85bb26d562c36597a70917725300287dc65388a815567cbc1f10e8e0f4d085847341b1958e209654866822b9b9280d28afed0168b66d2792374931c97fc51dd289b24e2f6),(sv 31 (2^47) 0xd5593c01e46f001404a03e5f18407739843d9e17ba8f55bdd0567b47e650ed768ede701511b334232ae8d795ed608b4c769a40bc2ba21a1e0b4c6b69bdbac534cf7548ae3864bf480a2a23e6fc8676e29b12ef5d35571a2cd56d89935db9505a1e96316fb32f07f316ee86f6aa95effb1af668a),(sv 31 (2^47) 0xbed06342f000327d3f4bf57744a990075805b9214a6ee5c0e56b9db4cefa4a46b30d956309cec922cbba6202c8608d0dd1e48381baf0c130ce705592f97bdbc2d68ab4ea9edc252ee914892858ae993bc09dedb3a82031db637875541efbec7dbc90f0781e3cf85f664822793219deaea792),(sv 31 (2^47) 0xca9d30ec4c9f0005c995e83119c00e803c7ebf11cf4e4e34cc61cd66ce536c92a375e5c5178dc40ddbac73799126748a10fa7d71f4fdeaffcd773b188ddd7910101ef9369b278a8daee52ec459a1f237228f837da953032ba2ee7ca3bd418fb1d0dd91d83d97a4b6ed18f06b8a9f69d1666e7ba),(sv 31 (2^47) 0xececf7fcb42f000340f2d0415ce6d72bd32aad82f772e09ec38aa35863ace80e4c7f5196f49a4dfdf9cdbbf9db401831127df940f92d7a3fa64ab7209fef60732a7aa8930df5b30dbaf62f57c4d5ead6761b932ced59933f477491b0af06884810ba2252117254e1aeceacf3d9883cfc1387a1e),(sv 31 (2^48) 0x303aff29c7e0400053acfa7c28142564f43499e7374fb5106242d84e074fdb85afc97f813be4bb3e15065a5415291fa907e86a11548ae27297ff135950c1289f32bc49658969363eca56556d41042ac229ff68112e7d3a7c7ea75863989497409bc9ebde7a7148b5696fe2cb8bbe7551f13ecc75d15e),(sv 31 (2^47) 0xc605af58b08b000708a5348120e1eba974daaa912e04f00c42499c5fbc2f62661b59256d557140e9ad93deecc466a2ec55d7d5f4ffd11c2d1baf2cb98a0bc4860ddef98f5a55129a4f701e6ad2183625537ec5ee9b6c07f157fad0a945a7973c45880c853ee630c99fec2de136836e427a2f552)] (dv 14 (2^4) 0x6e674312e0f872) (dv 14 (2^2) 0x4020a) (dv 14 (2^3) 0x82404414)
 (.infeasible (sv 14 (2^5) 0x6a05415)))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b31r7ok : b31r7.Valid t31 7 := by decide +kernel
def b31r9 : LengthCase 31 21 := .normal 14
 {base := (sv 21 (2^5) 0x94142a21434146a2285), step := (dv 21 (2^4) 0x242864a2462c262222222), boundG := (sv 21 (2^5) 0x1194935116544d945949320), var := ![5,7,8,9,10,11,12,13,14,15,16,17,18,19],
  numConst := 1014301091911990309010941010909, numCoef := ![(10^25),(3*10^23),(10^15),(6*10^14),(10^13),(3*10^11),(200000000002*10^10),(10^9),50000000,20000000000002000000,300000,4000000000000040000,1000,20],
  rows := (sr 31 14 (2^6) 0x28a100092856b54a760b9d295a855a568a9a253454a9292929a2d5878ed9274ce9bb348eda3460a142868d143858d143868858ab3742d91aa4c851aa68b182c68e162458a912c58a9a2144028c14282860c1414141a2b60ad42166a8bd1a54eada2a50a11953450a932a50a9a2d68bd0a85ab562a58b57aa40000ac52a5232649122c42a14af44a942c48b952458a92962a46b942158a13b052ad72b5e9d2284000aa92a52554a929292932644a14284c9942a589942a4eb11ac4ead62458a912c58a94245088a122444444452a94284654a542a4ca942a4000121508d22542911a14c8505220003264c850a14c990a34a990a2449112222489111111100000001214482890a14141414000), right := (denseAt (2^6) 0x18414a18b0ca081942005a0618518308500208208000080) }
 (.full 144403552893600 ![(dv 14 (2^45) 0x1aae85b9321e6b83a07b21fcc2d22d2d3f83aeb73c1e00f9bef98e280782855e59c04d81857a7bf8f4c78ed01fcea904b1217f103c7ceeec05d7cbb09ca01919eb185ffd8db39612d805ad49f62380),(dv 14 (2^45) 0xb80a61bd4e27ad37a9db062b0cd5717f8f4092c9adfc3a1142990fe2ad60c124001c742096fdfbad4083107fc67b6dfb7e008a140e948c07bfb921df60072dc5c1b7029de435e308018604eaffc0),(dv 14 (2^44) 0x464feab93904ae9f8bca20e034cde73005c023580a00480e4cef900508a277088021bd797f8bffd3a8ffd43f481d34cf3bf671196c698040680ba9840a7578d58abf33ad880924036dbc7dce40),(dv 14 (2^44) 0x71c36cc5ddfa729a7112ff4274c28f74009cec88d2c00643bf305800f52aa4a2bff1b836f7f40b7bd1098dc04e86f9ef13f98d5f22f37f2e4bcfa30403c2ecba9e7f482e516487f89e8b77f87f),(dv 14 (2^45) 0x1923e95a529f27029ae4b9f8de18613e1fb722963e680043fa620987e737301eb5403a2309aa8003eb8e24ced012a1ae0ceafe0dba3a1e6c02b2a77c6e4001a2c50cad01a4f69d4edfe90faf94b0bf),(dv 14 (2^44) 0x135eaa02078cce6698afcf8bf8c019b0047ffec41a7f093d9b9ee7f2d9ceed75ff015e89c77c06e7782199c0618ae0c36006219e343a7f9feac244c809ca769de2804b8d1d1a2c0321fb3f3340),(dv 14 (2^44) 0xe1dcca64b70ffc91bf282068c59497b4017eb969fe3f23505ca8efffafb1f0acff5604c1f9bbf736c0831c7f778796096ff420480344ff5e2db968ac02f1705c4a405c65ae577404dfaf4bb340),(dv 14 (2^44) 0x6664e70a92fc0687c9b6df861a8e2267f3c293493b3fb8c98ce7f3f1c839f12f40a09eee341ff3c51881a5c018e9272b9bf08c7587967fd297f31f280061a44594bfa3bf4e997800beeee2177f),(dv 14 (2^44) 0x3fba3736d3f6e50751f6fffdb96f2bf7f2c37ab1f68069162136380087dcd3bbbfa9d408aaaff8b97682db0054442bcabc0313607c1480e098e1449c00a3b589553f07c1865983f7d1ce985d7f),(dv 14 (2^45) 0x7a349adaa3e3efe1323f0026635124ec036c5ee364800853d17f76007b348de5b402c5595fc5a041e99c0b19013b13c9741800f3fb02d5ffa28992496ff8fa1270ef600b14bdcdbdfe13b8ecb9aff),(dv 14 (2^45) 0x14984e844180a2bd2c4933fa436065929f8bf7500696fc28c1f1f037e174ff75c7c03265d2b10c008a280363a001f17d16357e565c7ccac3f3f7f0b8358008e40ba610fc61e4d7626fe242be8eb2c0),(dv 14 (2^44) 0x75cbb209b2009e2a7d743fb1ebc36480022ff006757f8847abbbb3f715a9e875404a5e4f850007133eb0fec0708ffa995bf611a9a07ebfdbbfec44d8009285ae584057724928fff1455ed95900),(dv 14 (2^45) 0x21c8e2b6518057b1b65d3804264bb30c200ccbd287ccfc94704c5ba7e5e4369cd7bf1d00ef6bdbfb6d0e1813ffc223fadc02febb91a4234000d64cfd3e9f8b2957db42fca916a3b3e801057c8ec380),(dv 14 (2^44) 0xd6ab0bbbdb75d8fc68071061693e7193f931faaebd407054e36d7ff29cf32974bf4d713ec90c04d714303dc068d399e0580a5c47b94d00516f9028dff19da165a4ff26b4f4105bf2bf60888200)] (dm 14 14 (2^5) 0x390044ad02721093ba07214652287a284cb2388b1c08e1a98228985498213014903c106080e12010004e3a0086001033a1c4624ad01c08981e4034f1700860c04d099671094603d0642480318ce048070c86002d62058a7000853260e1881392c07360401ad0b3440a020660a989204d063c0002580141ae08d0e) ![(sv 31 (2^47) 0xa9e6a7f48a47000e886b6be10a72c2599694987c384535f7546dfbd8d36e6635db8b551ddb1fa9e02651506e770c29c176292af908deac3433e113c0b980f77445e5f9ef6f2b3d51b31b85cf894f8ef5a1deed57736cf0faa179238350c7242ad8dcf3787732e8a68fd9f39d7880728970c8d76),(sv 31 (2^47) 0x33d04606907d0003e672fd7178c3d2f935148ea77af15fdfdc7d5e8849b26e1dfbc4bf5c18ad38d10e033c0b0605c9c717fddf3c82343cd98f0c15db5c60745d87629872308434a0a66361081e96a2242fea29361b0f43840666cafc76a0bae6b981ede76ef2cf912ed6631a668facab89b590e),(sv 31 (2^48) 0x387f499d04ca400118e0284226dfe500f5bc38413852a6d27e1969290d3fb19b9751956ae4a2634c48dde3d4b96a0d73abf864e8be37a4b2760ceeb83c9f77fac49e35b682edf1975c34724429615a1b89300fcf6e038226fd9982114685482e5b4d83cfc365dd1dada8f56afebef012083d985b8256),(sv 31 (2^47) 0x16f16eb7658f001610c1331f3ae13bb6540d901ef4f78b72c21a8f0884e4a6928a2a56959113fc449d5756e49a40c75ed56b9045a0870d2fa19efe323d022fcfe01c6863fda3ab61da6668f292077ea7960f16534f0910ce323ac881186b7b177fd36aa784d726f8ea60f7abfd97a996debacb2),(sv 31 (2^47) 0x97cbf9a99b670017326553af634b7ae0ab55872d021e996b51aa93f118fba52d613a9ad870739d377cf2fa1cc6fbe480b7425a275119ccda5e14d429a9b696321d36a8a66a9ac9874330786b70de825b7199cb07270fa2f1899a299b2f8651bf88ce7e3eed38ce84f846bb091790ed57ca3885a),(sv 31 (2^48) 0x1828f62b4b83400100a251aa26e01f2a429f2895ec581b174e1a43101c76f6861197da0468af790fc0c188f5de574cb985d90103ac5e15ef03977cb3fca91e458edd241d810c4d718206b15cebb95c3658bc4b3688589e77c5169f829db5c2b5eaa1c3601d63609cbe2f654d54b0d790a1575eca19d2),(sv 31 (2^47) 0x6d79c377c407000c7a12ad5158bde9f0ebe79a11749af685c6764493e66ca837871457b6334261aafb875d1807343e4cd1ab57eb1f0deddcd74b55ac0e6fc1f1f88088c2a87c7156a3d5e8ddd39b9a2f77caf396d553ea5cce95d0c7160908a46fbee168dd4c13aa0bfba6d5f19f81b45316ae2),(sv 31 (2^48) 0x992c7cd132640003d193e1be5f64bb351e028427d4e4dd72a8120ec98cddf886a5f228cc7a9e59484b4c5d1281f859b6ad85bb26d562c36597a70917725300287dc65388a815567cbc1f10e8e0f4d085847341b1958e209654866822b9b9280d28afed0168b66d2792374931c97fc51dd289b24e2f6),(sv 31 (2^47) 0xd5593c01e46f001404a03e5f18407739843d9e17ba8f55bdd0567b47e650ed768ede701511b334232ae8d795ed608b4c769a40bc2ba21a1e0b4c6b69bdbac534cf7548ae3864bf480a2a23e6fc8676e29b12ef5d35571a2cd56d89935db9505a1e96316fb32f07f316ee86f6aa95effb1af668a),(sv 31 (2^47) 0xbed06342f000327d3f4bf57744a990075805b9214a6ee5c0e56b9db4cefa4a46b30d956309cec922cbba6202c8608d0dd1e48381baf0c130ce705592f97bdbc2d68ab4ea9edc252ee914892858ae993bc09dedb3a82031db637875541efbec7dbc90f0781e3cf85f664822793219deaea792),(sv 31 (2^47) 0xca9d30ec4c9f0005c995e83119c00e803c7ebf11cf4e4e34cc61cd66ce536c92a375e5c5178dc40ddbac73799126748a10fa7d71f4fdeaffcd773b188ddd7910101ef9369b278a8daee52ec459a1f237228f837da953032ba2ee7ca3bd418fb1d0dd91d83d97a4b6ed18f06b8a9f69d1666e7ba),(sv 31 (2^47) 0xececf7fcb42f000340f2d0415ce6d72bd32aad82f772e09ec38aa35863ace80e4c7f5196f49a4dfdf9cdbbf9db401831127df940f92d7a3fa64ab7209fef60732a7aa8930df5b30dbaf62f57c4d5ead6761b932ced59933f477491b0af06884810ba2252117254e1aeceacf3d9883cfc1387a1e),(sv 31 (2^48) 0x303aff29c7e0400053acfa7c28142564f43499e7374fb5106242d84e074fdb85afc97f813be4bb3e15065a5415291fa907e86a11548ae27297ff135950c1289f32bc49658969363eca56556d41042ac229ff68112e7d3a7c7ea75863989497409bc9ebde7a7148b5696fe2cb8bbe7551f13ecc75d15e),(sv 31 (2^47) 0xc605af58b08b000708a5348120e1eba974daaa912e04f00c42499c5fbc2f62661b59256d557140e9ad93deecc466a2ec55d7d5f4ffd11c2d1baf2cb98a0bc4860ddef98f5a55129a4f701e6ad2183625537ec5ee9b6c07f157fad0a945a7973c45880c853ee630c99fec2de136836e427a2f552)] (dv 14 (2^5) 0x28329c48012e3b08c) (dv 14 (2^1) 0x21d) (dv 14 (2^2) 0x22a800)
 (.infeasible (sv 14 (2^81) 0x3c49fb5d0ff6cc0247aa8868b3e65659b15bdfbd32f2baa5c676f437761facbefc2ff3670a776c67db48f56767f5bc548937e846d06210303ccba85538b8b31c654a95373f3028f6cc30d4ac7928a71ac19e45b66a75f0e7a91f77a7978613b1f697e6eee72c843836343b8f47e6487e35)))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b31r9ok : b31r9.Valid t31 9 := by decide +kernel
def cs31 : Fin 5 → LengthCase 31 21 := ![b31r1,b31r3,b31r5,b31r7,b31r9]
theorem classify31 (n : ℕ) (h : RemData n 31) : (n : ℤ) ∈ allowed266181 := by
 apply classify_table t31 t31ok cs31 ?_ n h
 intro i
 fin_cases i
 · exact b31r1ok
 · exact b31r3ok
 · exact b31r5ok
 · exact b31r7ok
 · exact b31r9ok
end D7Digit266181

namespace D7Digit266181
def t33 : GroupTable 33 21 := {
 trees := ![(.atom 2),(.atom 3),(.atom 4),(.atom 5),(.atom 6),(.atom 7),(.atom 8),(.atom 9),(.atom 18),(.atom 19),(.atom 21),(.atom 23),(.atom 25),(.join (.atom 13) (.atom 26)),(.atom 27),(.join (.atom 14) (.atom 28)),(.atom 29),(.atom 31),(.join (.atom 16) (.atom 32)),(.join (.atom 33) (.join (.atom 11) (.atom 22))),(.join (.join (.atom 17) (.last)) (.join (.join (.atom 12) (.atom 24)) (.join (.atom 20) (.join (.atom 15) (.atom 30)))))]
 mapping := ![0,1,2,3,4,5,6,7,20,19,20,13,15,20,18,20,8,9,20,10,19,11,20,12,13,14,15,16,20,17,18,19,20]
 reps := ![2,3,4,5,6,7,8,9,18,19,21,23,25,13,27,14,29,31,16,11,10]
 main := 20
 tens := 19
 coefficients := ![(10^32),(10^31),(10^30),(10^29),(10^28),(10^27),(10^26),(10^25),(10^16),(10^15),(10^13),(10^11),(10^9),(10000000000001*10^8),(10^7),100000000000001000000,100000,1000,1000000000000000100,100000000001000000000010,1010010100100010000010001]
}
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem t33ok : t33.Valid := by decide +kernel
def b33r1 : LengthCase 33 21 := .empty 19
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b33r1ok : b33r1.Valid t33 1 := by decide +kernel
def b33r3 : LengthCase 33 21 := .empty 19
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b33r3ok : b33r3.Valid t33 3 := by decide +kernel
def b33r5 : LengthCase 33 21 := .empty 19
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b33r5ok : b33r5.Valid t33 5 := by decide +kernel
def b33r7 : LengthCase 33 21 := .empty 19
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b33r7ok : b33r7.Valid t33 7 := by decide +kernel
def b33r9 : LengthCase 33 21 := .empty 19
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b33r9ok : b33r9.Valid t33 9 := by decide +kernel
def cs33 : Fin 5 → LengthCase 33 21 := ![b33r1,b33r3,b33r5,b33r7,b33r9]
theorem classify33 (n : ℕ) (h : RemData n 33) : (n : ℤ) ∈ allowed266181 := by
 apply classify_table t33 t33ok cs33 ?_ n h
 intro i
 fin_cases i
 · exact b33r1ok
 · exact b33r3ok
 · exact b33r5ok
 · exact b33r7ok
 · exact b33r9ok
end D7Digit266181

namespace D7Digit266181
def t35 : GroupTable 35 22 := {
 trees := ![(.atom 2),(.atom 3),(.atom 4),(.atom 5),(.atom 6),(.atom 7),(.atom 8),(.atom 9),(.atom 19),(.atom 21),(.atom 23),(.atom 25),(.join (.atom 13) (.atom 26)),(.atom 27),(.join (.atom 14) (.atom 28)),(.atom 29),(.atom 31),(.join (.atom 16) (.atom 32)),(.join (.atom 17) (.atom 34)),(.atom 35),(.join (.atom 33) (.join (.atom 11) (.atom 22))),(.join (.join (.atom 20) (.join (.atom 15) (.atom 30))) (.join (.join (.atom 12) (.atom 24)) (.join (.atom 18) (.last))))]
 mapping := ![0,1,2,3,4,5,6,7,21,20,21,12,14,21,17,18,21,8,21,9,20,10,21,11,12,13,14,15,21,16,17,20,18,19,21]
 reps := ![2,3,4,5,6,7,8,9,19,21,23,25,13,27,14,29,31,16,17,35,11,10]
 main := 21
 tens := 19
 coefficients := ![(10^34),(10^33),(10^32),(10^31),(10^30),(10^29),(10^28),(10^27),(10^17),(10^15),(10^13),(10^11),(10000000000001*10^10),(10^9),(100000000000001*10^8),(10^7),100000,100000000000000010000,10000000000000000100,10,10000000000100000000001000,101001001010001000001000001]
}
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem t35ok : t35.Valid := by decide +kernel
def b35r1 : LengthCase 35 22 := .normal 12
 {base := (dv 22 (2^4) 0x22c2200222202022022222), step := (dv 22 (2^5) 0x4c1120212044508c21084210842), boundG := (sv 22 (2^5) 0x291165949222ca4ca320), var := ![5,8,9,10,11,12,14,15,16,17,18,20],
  numConst := 11111011111111111011101111101011161, numCoef := ![(10^29),(10^17),(3*10^15),(10^13),(5*10^11),(20000000000002*10^10),(400000000000004*10^8),(10^7),100000,800000000000000080000,20000000000000000200,60000000000600000000006000],
  rows := (sr 35 12 (2^7) 0x2282e2e2422302e262e2e25252a22a5252caca52ca2a2a22b2f232b3027302e21252e2aab282525242b28a52f252528242c200754d0d6151311d09250d1d7114949494a894a8948a4a484a50485042a52d2e27a52c2c2a262c2a22222c22262629222829a52422272521a9a9a2262922252b262a252522222014408282828242824282414151311d4d39311949393d45392920949490864a484a4a434a4d534a51444b4a4f53534000b4b4c434f50454d4d45414e42282525242227252625252222a6a322a7a727a5a12525a2121000a4a4a4a454a454a4525252523262523222225222626222622a22524a623a525222221111111121112111088894854a4a4843252425252000111d0505211115050d05050000d0d19150d0d11110d1115110888888884888488844440000000a0a0a0a120a120a0505000), right := (denseAt (2^6) 0x28504590d28a98580790380280904110298010000100204000100) }
 (.gap 144403552893600 (dv 12 (2^44) 0x5d53653bcc08ad6c16f71f0db820b031f08fd2566f0052d5b4ef37f1d7269f9a804d19c52270036a4c2f1d3f037bcea23803344e36d27f3c962aa30005d35d679f3f) (dv 12 (2^5) 0x4c04631a0e2d84c) (sv 35 (2^48) 0xaaa9dd5999363ad3585cdd36599ec6da7fe92420fc85e876f873fa03be8e04a58a7da73efe42c7e1833f24968f122c9fa0ee5063733d19725af3586d3d185ed4e68754e6d016f8b537692f4b38fe3c3784059c668621d047eb899ca916314a71f602480477c94c6eb2701ee751ab66987cc75db2f0e9225e0604a7311d0a6248fe3e) 1)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b35r1ok : b35r1.Valid t35 1 := by decide +kernel
def b35r3 : LengthCase 35 22 := .normal 11
 {base := (sv 22 (2^5) 0x69b08a6869a29a0d3469a685), step := (dv 22 (2^4) 0x2c24222824a26222222222), boundG := (sv 22 (2^5) 0x148a5945222ca6ca320), var := ![5,8,9,10,11,12,14,15,16,18,20],
  numConst := 10333033333133313030303313303033183, numCoef := ![(10^29),(10^17),(3*10^15),(10^13),(5*10^11),(20000000000002*10^10),(400000000000004*10^8),(10^7),100000,20000000000000000200,60000000000600000000006000],
  rows := (sr 35 11 (2^7) 0x45c5c4844605c4c5c5c4a4a454a4a59594a59454544564656604e605c424a5c55564a4a4856514a5e4a4a5048400ea9ac2a2623a124a1a3ae2292929512951291494909490a0854a5a5c4f4a58584c5854444458444c4c5244534a48444e4a435353444c444a564c544a4a44444051020a0a090a090a09050544c534e4c46524e4f514e4a452524219292129290d294d2945112d293d4d4d0005a5a1a7a822a6a6a2a0a7211292921113929312929111519153d393d2d09292d108005252522a522a52292929293129191111291131311131112925311d292911110888889088908884444a45252421929212929000110505211115050d05050001a1a2a1a1a22221a222a22111111091109110888800000050505090509050282800), right := (denseAt (2^7) 0x100a002021328346052850a1010080111c00205181c4080014202040000200) }
 (.constant 144403552893600 (sv 35 (2^2) 0x140) 72201776446800)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b35r3ok : b35r3.Valid t35 3 := by decide +kernel
def b35r5 : LengthCase 35 22 := .normal 10
 {base := (sv 22 (2^4) 0x2b516a16a512ad551525), step := (dv 22 (2^4) 0x2224222824a26222222222), boundG := (sv 22 (2^5) 0x8a5949222ca4ca320), var := ![5,8,9,10,11,12,14,15,16,18],
  numConst := 12105055555115515052505015105055105, numCoef := ![(10^29),(10^17),(3*10^15),(10^13),(5*10^11),(20000000000002*10^10),(400000000000004*10^8),(10^7),100000,20000000000000000200],
  rows := (sr 35 10 (2^7) 0x45c5c4844605c4c5c5c4a454a4a59594a594545564656604e605c424a5c564a4a4856514a5e4a4a484009ac2a2623a124a1a3ae2525252a252a25229292921410a94b4b89e94b098b0a88888b088989888a69490889c9486a6a6988894ac98a89494888881441050504850485048282629a72623292727a8a722929210c9490949494a694a28896949ea6a68005a1a7a822a6a6a2a0a72225252422272526252522a322a7a727a5a12525a42002929291529152914949498948c88889488989898889492988e949488888888889088908884444525242192921292900044141484445414341414000d150d0d11110d11151111111109110911088880000028282848284828141400), right := (denseAt (2^6) 0x20530c88b14d08c9ca0841c9808a0388508088180388188000080) }
 (.constant 144403552893600 (sv 35 (2^2) 0x140) 72201776446800)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b35r5ok : b35r5.Valid t35 5 := by decide +kernel
def b35r7 : LengthCase 35 22 := .normal 11
 {base := (dv 22 (2^4) 0xe242e006e24020ee024622), step := (dv 22 (2^4) 0x2c24222824a26222222222), boundG := (sv 22 (2^5) 0x148a5945222ca4ca320), var := ![5,8,9,10,11,12,14,15,16,18,20],
  numConst := 11321077717137717071107217307071127, numCoef := ![(10^29),(10^17),(3*10^15),(10^13),(5*10^11),(20000000000002*10^10),(400000000000004*10^8),(10^7),100000,20000000000000000200,60000000000600000000006000],
  rows := (sr 35 11 (2^7) 0x45c5c4844605c4c5c5c4a4a454a4a59594a59454544564656604e605c424a5c55564a4a4856514a5e4a4a5048400ea9ac2a2623a124a1a3ae2292929512951291494909490a0854a5a5c4f4a58584c5854444458444c4c5244534a48444e4a435353444c444a564c544a4a44444051020a0a090a090a09050544c534e4c46524e4f514e4a452524219292129290d294d2945112d293d4d4d0005a5a1a7a822a6a6a2a0a7211292921113929312929111519153d393d2d09292d108005252522a522a52292929293129191111291131311131112925311d292911110888889088908884444a45252421929212929000110505211115050d05050001a1a2a1a1a22221a222a22111111091109110888800000050505090509050282800), right := (denseAt (2^6) 0x2028c8209948a88240201a020062030050c288280380188000080) }
 (.gap 144403552893600 (dv 11 (2^44) 0x982dff0ee0458373ab8b009e621dbcbf2fec407e9804ba9f353c803ef63e90d808e3157b53804fc294945ff0912dcc8e400787ac75e0065d6d837180) (dv 11 (2^6) 0xd44981c904a0a0) (sv 35 (2^48) 0x1f384a2b674a2061ab0e992c4e087fe78e42726b09dae6c165b0e72ed49ee84cd8c62caddc21e8a76ede98496dd8451ebd62b3de941a5817772f33a1129d9b85030578f4a41f242c087af1fae4f0cd40b8066a54a00b7c41244edf9b915369d39f8c5b87b97db3b3d027fa58fe50ad698525ffa4afe242f9687b858d16582cda319f2) 0)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b35r7ok : b35r7.Valid t35 7 := by decide +kernel
def b35r9 : LengthCase 35 22 := .normal 13
 {base := (sv 22 (2^5) 0x4a6a228a0a1510146a2285), step := (dv 22 (2^5) 0x4c1120212244508c21084210842), boundG := (sv 22 (2^5) 0x5222cb2922a22ca6ca320), var := ![5,8,9,10,11,12,13,14,15,16,17,18,20],
  numConst := 10143010939119119090309410109013149, numCoef := ![(10^29),(10^17),(3*10^15),(10^13),(5*10^11),(20000000000002*10^10),(9*10^9),(400000000000004*10^8),(10^7),100000,800000000000000080000,20000000000000000200,60000000000600000000006000],
  rows := (sr 35 13 (2^7) 0x114171712108c0b898b8b89494a88a94948ab2b294b28a8a88acbc8cacc0989cc0b88494b8aaaca0949490b0aca294bc9494a090b0800ea9a1ac2a262a23a124a1a3ae2292929295114a8948a4a484a50485048a2a52d2e27a52c2c2a262c2a2622222c22262629222829a52421139290d4d4d113149112959113151292911110051020a0a0a09090485048282a2623a9a72629a3292727a8a725241292921090c9490949486949aa694a2988896949ea6a68000b4b4c434f504a454d4d45414e4228252524211392931292911153519153d31393d2d09292d10908002929292915148a948a4a4a4a464c4a464c44444a444c4c444c45444a49444c474a4a444442222222242112111088894854a4a484243252425252000088e82829084454143414140001a1a322a1a1a2a22221a222a22111111110908848884444000000028282828481424140a0a000), right := (denseAt (2^6) 0x387b4f88e14e185202885a8200294488518188480088208000080) }
 (.constant 144403552893600 (sv 35 (2^2) 0x140) 72201776446800)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b35r9ok : b35r9.Valid t35 9 := by decide +kernel
def cs35 : Fin 5 → LengthCase 35 22 := ![b35r1,b35r3,b35r5,b35r7,b35r9]
theorem classify35 (n : ℕ) (h : RemData n 35) : (n : ℤ) ∈ allowed266181 := by
 apply classify_table t35 t35ok cs35 ?_ n h
 intro i
 fin_cases i
 · exact b35r1ok
 · exact b35r3ok
 · exact b35r5ok
 · exact b35r7ok
 · exact b35r9ok
end D7Digit266181

namespace D7Digit266181
def t37 : GroupTable 37 22 := {
 trees := ![(.atom 2),(.atom 3),(.atom 4),(.atom 5),(.atom 6),(.atom 7),(.atom 8),(.atom 9),(.atom 21),(.atom 23),(.atom 25),(.join (.atom 13) (.atom 26)),(.atom 27),(.join (.atom 14) (.atom 28)),(.atom 29),(.atom 31),(.join (.atom 16) (.atom 32)),(.join (.atom 17) (.atom 34)),(.atom 35),(.atom 37),(.join (.atom 33) (.join (.atom 11) (.atom 22))),(.join (.join (.join (.atom 12) (.atom 24)) (.join (.atom 18) (.atom 36))) (.join (.join (.atom 19) (.last)) (.join (.atom 20) (.join (.atom 15) (.atom 30)))))]
 mapping := ![0,1,2,3,4,5,6,7,21,20,21,11,13,21,16,17,21,21,21,8,20,9,21,10,11,12,13,14,21,15,16,20,17,18,21,19,21]
 reps := ![2,3,4,5,6,7,8,9,21,23,25,13,27,14,29,31,16,17,35,37,11,10]
 main := 21
 tens := 19
 coefficients := ![(10^36),(10^35),(10^34),(10^33),(10^32),(10^31),(10^30),(10^29),(10^17),(10^15),(10^13),(10000000000001*10^12),(10^11),(100000000000001*10^10),(10^9),(10^7),10000000000000001000000,1000000000000000010000,1000,10,1000000000010000000000100000,10100100111000100000100000101]
}
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem t37ok : t37.Valid := by decide +kernel
def b37r1 : LengthCase 37 22 := .normal 13
 {base := (dv 22 (2^2) 0xa2a0aa2a2aa), step := (dv 22 (2^5) 0x4c2289010902228461084210842), boundG := (sv 22 (2^5) 0x54454459652488b292320), var := ![5,8,9,10,11,13,14,15,16,17,18,19,20],
  numConst := 1111101111111111111110111110101111101, numCoef := ![(10^31),(3*10^17),(10^15),(5*10^13),(20000000000002*10^12),(400000000000004*10^10),(10^9),(10^7),80000000000000008000000,2000000000000000020000,5000,20,6000000000060000000000600000],
  rows := (sr 37 13 (2^7) 0x122a2b322b312922232424233024915593929051d593505112928c088a0b8b89088c0b898b8a8a8b2a88a94a8a89e9ea89e94b4a884a490acb0888c8898bc98aaa8a2aca0949490aca294bc9494484c2008aa24a4aaa9a82b292720aaa525151292929295129512914a2a8989c8aa2a2874e53504e545450544c585450484854485852544556474a4151565741434a4a544844464a4c5054584c4c4a4a2014414485050505048504850482b2a24a225272a2221232222aa252a232412929210c9490948ca8849aa6949aa882909a989480011414351434f5244464848464d41272228252524222725262524a1a120a422a3a223222626a621121108005454a4a4a4a454a454a45232321232625232124242324252523a42223252621a3a5a626252212111111111211121110894928c854a4a48432524252000048a888e828290888a828682844000c8c848c8a868c8c82828c8284824244444444424442444220000000242414141414241424140a000), right := (denseAt (2^7) 0x347d000284421128080170400a140c380071c0c20500084060014206040000200) }
 (.gap 5342931457063200 (dv 13 (2^49) 0x1369ac6df870007f0d72ae27781ca4514e748161e34bd4c37eeda9b5683f5f10f8c37ceb202de629c418900ba9004d6ae7e0691407f7d7f96c2e55d6da01cacd221cd2007d0847377b808b14b9058bc0) (dv 13 (2^5) 0x84b0c5d03120f4) (sv 37 (2^53) 0x10b0911525512304625022a4e47a99329aa2ab266d5afcac7e2b8f9ee69ccb98d10bc165125f61d68653c41b297e35195a424d3fd91b88905c7dd14626dc5f03e590e394496a3428c6b36c6f77679e2e9ccb5b5a5b52b257208674b2586651d9fd46ff012cad420ba92344ee460abfcc6763bc1e24f9f494ea2861b7a23ea09c32ac0fd3b630859c67ba5161ee1a28254c5e148006) 1)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b37r1ok : b37r1.Valid t37 1 := by decide +kernel
def b37r3 : LengthCase 37 22 := .normal 12
 {base := (dv 22 (2^3) 0x36196036580d86d82), step := (dv 22 (2^4) 0x2c4a4222824a2622222222), boundG := (sv 22 (2^5) 0x2a22a29651488b29a320), var := ![5,8,9,10,11,13,14,15,17,18,19,20],
  numConst := 1033303333313331333030331330303313303, numCoef := ![(10^31),(3*10^17),(10^15),(5*10^13),(20000000000002*10^12),(400000000000004*10^10),(10^9),(10^7),2000000000000000020000,5000,20,6000000000060000000000600000],
  rows := (sr 37 12 (2^7) 0x2454566462524446484846604922ab2520a3ab26a0a22525181117171211181713171515165512951513d3d513d2969510949596111191131793155514559292921594529792928908011544949535056524e41554a4a2a2525252a252a252294551313945450e9ca6a09ca8a8a0a8b0a8a09090a890b0a4a88aac9482a2acae82869494a890889498a0a8b0989894944051051214141412141214120aca892889ca888848c888aa894a88c8a4a4843252425232a2126a526aa20a426a62520008a0a1a8a7a9222324242326a0939112929211139293129250d0905151d11191131353108908002a2a5252522a522a5229191909192919092121192129291d211129310d1d2d313129109088888890889088844a4946452524219292129000048a88828290888a82868284400191909190d1919050519050904848888888488848884400000012120a0a0a120a120a05000), right := (denseAt (2^7) 0x28902193864617147020d08002021c04001082c60a08102030010201080000100) }
 (.gap 5342931457063200 (dv 12 (2^49) 0x28f61db3da8051ba0410f903d2a90f962f23e7adf2feef3c03a6efc1892a00aebb7a36d500309a69550cfe901d03926d3f3bd55ef019e0237eec20e8dfd976a2957928064cab2da2140) (dv 12 (2^6) 0x2c610210576638124f) (sv 37 (2^53) 0xc1852e6f9d361214b31a36763495a2937d7952a2974ccdf75cba0a5167066c22f1327ec6c214c6a5d32b9ab43a7c4f53c1b121da64ae94bdc10f607f0e38b6f26e52381457ec0fa8a4b136cd7bb97c35da22b28de591a5840a153d2b1204aacc391cb1fe3ba643e62084e0e70dfd6a7e4dfe45bacd47b1fd0e82268badbd44c6d0958166fc64a819fdd0aeed252154a822d714baa) 1)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b37r3ok : b37r3.Valid t37 3 := by decide +kernel
def b37r5 : LengthCase 37 22 := .normal 11
 {base := (sv 22 (2^4) 0x2b50b50b5289ad551525), step := (dv 22 (2^4) 0x224a4222824a2622222222), boundG := (sv 22 (2^5) 0x222a29652488b292320), var := ![5,8,9,10,11,13,14,15,17,18,19],
  numConst := 1210505555511551555250501510505510505, numCoef := ![(10^31),(3*10^17),(10^15),(5*10^13),(20000000000002*10^12),(400000000000004*10^10),(10^9),(10^7),2000000000000000020000,5000,20],
  rows := (sr 37 11 (2^7) 0x28acc8c4a4888c90908cc0a48aac94828eac9a828894a8c088b8b89088c0b898b8a8b2a894a8a89e9ea89e94a884a4acb0888c8898bc98a8a2ac949490aca294bc94a89080144949535056524e41554a54544a4a4a544a544a452a262728a8a1d394d41395141516151412121512161511559290545595d050d2951211129314151613131295101442890a0a0a090a090a0905449444e54444246444554544645252421929212951093529355105213531290000a1a8a7a9222324242326a12722252524222725262521a120a2a3a223222626a62224200151529292915291529148c848c948c8490908c90948e90889498868e96989894909088888890889088844946452524219292129000122a220a0a42222a0a1a0a22000c848c868c8c82828c82848484888888848884888440000009090505050905090502800), right := (denseAt (2^6) 0x20eb00201b8e00c90330a1801c48080c818010580180308000000000) }
 (.gap 5342931457063200 (dv 11 (2^48) 0x5ae83b2d81507d5fc421109f7ac6897b000039e8e8e81600bf16012173804f5559acc300f20f1287e87f2b41c69327801408017c86805776fe496d3f310226e91d40) (sv 11 (2^6) 0xc38ca96a1cf86c9) (sv 37 (2^53) 0x178627283748777d9f725ea3880ff5fde8c8738904c5ac8ba40e5b590dd2f9d1c42ffc0165aca418c0fec079c4e273bd2d3c37b3c0295155c3cd0bf1cdc890d8c7e0ca9a6b8533f98712319ac9983d6f087eac7c5898c7bb2b4f1f37ccc5e1cdb8b6dc9f6742add9ab74de9da54486c93cd53adf749c0679ad2b3d6974b778de21df982a16318ba) 0)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b37r5ok : b37r5.Valid t37 5 := by decide +kernel
def b37r7 : LengthCase 37 22 := .normal 12
 {base := (dv 22 (2^4) 0xe2042e006e2402ee024622), step := (dv 22 (2^4) 0x2c4a4222824a2622222222), boundG := (sv 22 (2^5) 0x2a22a29651488b292320), var := ![5,8,9,10,11,13,14,15,17,18,19,20],
  numConst := 1132107771713771777110721730707112707, numCoef := ![(10^31),(3*10^17),(10^15),(5*10^13),(20000000000002*10^12),(400000000000004*10^10),(10^9),(10^7),2000000000000000020000,5000,20,6000000000060000000000600000],
  rows := (sr 37 12 (2^7) 0x2454566462524446484846604922ab2520a3ab26a0a22525181117171211181713171515165512951513d3d513d2969510949596111191131793155514559292921594529792928908011544949535056524e41554a4a2a2525252a252a252294551313945450e9ca6a09ca8a8a0a8b0a8a09090a890b0a4a88aac9482a2acae82869494a890889498a0a8b0989894944051051214141412141214120aca892889ca888848c888aa894a88c8a4a4843252425232a2126a526aa20a426a62520008a0a1a8a7a9222324242326a0939112929211139293129250d0905151d11191131353108908002a2a5252522a522a5229191909192919092121192129291d211129310d1d2d313129109088888890889088844a4946452524219292129000048a88828290888a82868284400191909190d1919050519050904848888888488848884400000012120a0a0a120a120a05000), right := (denseAt (2^6) 0x382a87ac2880284a0a18a28420700484288284610280108304000100) }
 (.gap 5342931457063200 (dv 12 (2^48) 0xf89eb43e8f3fe09c278bd630107a0f2948e0cbb86daaec7f097f5a17e1ff6a84fdeaed7f30e21cace5c0bb5e7cd465bf5d44f80423c0af2c5c4dac005ef549afc4c052c2e9670bc0) (dv 12 (2^5) 0x89b46b2a4387845) (sv 37 (2^53) 0x9ee6deda5500d0ba7123cd323e1f2b63444e6e515f6d9d5565496048db8fb102f014cdb870a662a3f44ae5b82b514fd3970b2f4aa583fb52c075a9e24f4f37a4645058626ba04007e8f40ae5593d8e104b3a030e19d43f258c787495b6048e094d7570e399ff62514b91e3a6542dcb8b1f73c7dad52d1e36d385d58a86185c96163a7254b7c21b4d3a5f6315bda4ab680fb6cce42) 0)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b37r7ok : b37r7.Valid t37 7 := by decide +kernel
def b37r9 : LengthCase 37 22 := .normal 14
 {base := (sv 22 (2^5) 0x4a691145050a88146a2285), step := (dv 22 (2^5) 0x4c2289010912228461084210842), boundG := (sv 22 (2^5) 0xa88a88b2ca48a88b29a320), var := ![5,8,9,10,11,12,13,14,15,16,17,18,19,20],
  numConst := 1014301093911911999030941010901314909, numCoef := ![(10^31),(3*10^17),(10^15),(5*10^13),(20000000000002*10^12),(9*10^11),(400000000000004*10^10),(10^9),(10^7),80000000000000008000000,2000000000000000020000,5000,20,6000000000060000000000600000],
  rows := (sr 37 14 (2^7) 0x9151599159894911311921211981248aac9c94828e98ac9a828894946044505c5c4842302e262e2a2a2caa22a52a2a2527a7aa27a52d2a2129242b2c22252322262f262aaa28ab282525242c2b28a52f25251213080115449495553505650524e41554a4a2a252525252a229512914a2a8989c8aa2a292474e53504e545450544c58545058484854485852544556474a41514b2ba0a1a5252a242223252628252a2c26262525100510512141414141212090a090565449444a4e54444e42464445544a54464825252421219292129195109354d2935510d052135312900011414351434f52444c464848464d4127222825252421139293129250d090521151d1129191131353108908840015152929292915148a948a464642464c4a46424a484846484a4a474844464a4c434a474b4c4c4a4424222222222421121110894928c854a4a4842432524252000024544474141484222a0a1a0a1100019190919150d19190d050519050904848888888884844244422000000009090505050509028482814000), right := (denseAt (2^6) 0x3ceb8ca8f88c94a90530a082a8380594188510588480088008000080) }
 (.gap 5342931457063200 (dv 14 (2^49) 0x1a6869c1132fe4bb14fbb1ab0761539be3d3021cf8a2c24702aea2ded726be36d69a66e5c0a0bbba1ba1dfd467c94cfc3fccf926825bc7f5b1ade3fd0404b4eee094c3f8d9d3a9abcefd1d2b63b89280363ef17bd1ff) (dv 14 (2^5) 0x22989064148351046) (sv 37 (2^53) 0xd04ddcbcbe072b8f9ce2f87c6f0bbffc9e9a5c22f5313b039c11a52906e209e022c43e888c7fa7d00eb957a644d58c0dce57e25fbcf0c811dfcac6e8decd0e74b39121e7f7877dd1399546c9a1c79f0d445072aa7faee6028d8ca3953f75f88fe67bba8c4cea7833920aafc89ff5c41710ae0e02b22bdeb234eb2bc8bff2ae9b07d9a58e170faf610de333da3e81421dbf857b4e35cc1276597ada) 1)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b37r9ok : b37r9.Valid t37 9 := by decide +kernel
def cs37 : Fin 5 → LengthCase 37 22 := ![b37r1,b37r3,b37r5,b37r7,b37r9]
theorem classify37 (n : ℕ) (h : RemData n 37) : (n : ℤ) ∈ allowed266181 := by
 apply classify_table t37 t37ok cs37 ?_ n h
 intro i
 fin_cases i
 · exact b37r1ok
 · exact b37r3ok
 · exact b37r5ok
 · exact b37r7ok
 · exact b37r9ok
end D7Digit266181

namespace D7Digit266181
def t39 : GroupTable 39 23 := {
 trees := ![(.atom 2),(.atom 3),(.atom 4),(.atom 5),(.atom 6),(.atom 7),(.atom 8),(.atom 9),(.atom 21),(.atom 23),(.atom 25),(.atom 27),(.join (.atom 14) (.atom 28)),(.atom 29),(.atom 31),(.join (.atom 16) (.atom 32)),(.join (.atom 17) (.atom 34)),(.atom 35),(.atom 37),(.join (.atom 19) (.atom 38)),(.join (.atom 33) (.join (.atom 11) (.atom 22))),(.join (.atom 39) (.join (.atom 13) (.atom 26))),(.join (.join (.join (.atom 12) (.atom 24)) (.join (.atom 18) (.atom 36))) (.join (.join (.atom 15) (.atom 30)) (.join (.atom 20) (.last))))]
 mapping := ![0,1,2,3,4,5,6,7,22,20,22,21,12,22,15,16,22,19,22,8,20,9,22,10,21,11,12,13,22,14,15,20,16,17,22,18,19,21,22]
 reps := ![2,3,4,5,6,7,8,9,21,23,25,27,14,29,31,16,17,35,37,19,11,13,10]
 main := 22
 tens := 21
 coefficients := ![(10^38),(10^37),(10^36),(10^35),(10^34),(10^33),(10^32),(10^31),(10^19),(10^17),(10^15),(10^13),(100000000000001*10^12),(10^11),(10^9),(10000000000000001*10^8),100000000000000001000000,100000,1000,1000000000000000000100,100000000001000000000010000000,1000000000000100000000000010,1010010010100010000010000010001]
}
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem t39ok : t39.Valid := by decide +kernel
def b39r1 : LengthCase 39 23 := .empty 21
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b39r1ok : b39r1.Valid t39 1 := by decide +kernel
def b39r3 : LengthCase 39 23 := .empty 21
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b39r3ok : b39r3.Valid t39 3 := by decide +kernel
def b39r5 : LengthCase 39 23 := .empty 21
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b39r5ok : b39r5.Valid t39 5 := by decide +kernel
def b39r7 : LengthCase 39 23 := .empty 21
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b39r7ok : b39r7.Valid t39 7 := by decide +kernel
def b39r9 : LengthCase 39 23 := .empty 21
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b39r9ok : b39r9.Valid t39 9 := by decide +kernel
def cs39 : Fin 5 → LengthCase 39 23 := ![b39r1,b39r3,b39r5,b39r7,b39r9]
theorem classify39 (n : ℕ) (h : RemData n 39) : (n : ℤ) ∈ allowed266181 := by
 apply classify_table t39 t39ok cs39 ?_ n h
 intro i
 fin_cases i
 · exact b39r1ok
 · exact b39r3ok
 · exact b39r5ok
 · exact b39r7ok
 · exact b39r9ok
end D7Digit266181

namespace D7Digit266181
def t41 : GroupTable 41 21 := {
 trees := ![(.atom 2),(.atom 3),(.atom 4),(.atom 5),(.atom 6),(.atom 7),(.atom 8),(.atom 9),(.atom 23),(.atom 25),(.atom 27),(.atom 29),(.atom 31),(.join (.atom 16) (.atom 32)),(.join (.atom 17) (.atom 34)),(.atom 37),(.join (.atom 19) (.atom 38)),(.atom 41),(.join (.atom 33) (.join (.atom 11) (.atom 22))),(.join (.atom 39) (.join (.atom 13) (.atom 26))),(.join (.join (.join (.atom 15) (.atom 30)) (.join (.atom 20) (.atom 40))) (.join (.join (.join (.atom 12) (.atom 24)) (.join (.atom 18) (.atom 36))) (.join (.join (.atom 14) (.atom 28)) (.join (.atom 35) (.join (.atom 21) (.last))))))]
 mapping := ![0,1,2,3,4,5,6,7,20,18,20,19,20,20,13,14,20,16,20,20,18,8,20,9,19,10,20,11,20,12,13,18,14,20,20,15,16,19,20,17,20]
 reps := ![2,3,4,5,6,7,8,9,23,25,27,29,31,16,17,37,19,41,11,13,10]
 main := 20
 tens := 17
 coefficients := ![(10^40),(10^39),(10^38),(10^37),(10^36),(10^35),(10^34),(10^33),(10^19),(10^17),(10^15),(10^13),(10^11),(10000000000000001*10^10),(100000000000000001*10^8),100000,100000000000000000010000,10,(10000000000100000000001*10^9),100000000000010000000000001000,101011001011001000101000011000101]
}
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem t41ok : t41.Valid := by decide +kernel
def b41r1 : LengthCase 41 21 := .normal 11
 {base := (dv 21 (2^2) 0x2a22828aaaa), step := (dv 21 (2^5) 0x26308411202109421084210842), boundG := (sv 21 (2^5) 0xa2a28ca88b2ca16500), var := ![8,9,11,12,13,14,15,16,17,18,19],
  numConst := 11111111111111111111101111101011111011101, numCoef := ![(10^19),(5*10^17),(10^13),(10^11),(80000000000000008*10^10),(200000000000000002*10^8),100000,200000000000000000020000,20,(60000000000600000000006*10^9),600000000000060000000000006000],
  rows := (sr 41 11 (2^7) 0x32c2a223425313425302524a0a92c20b12325282432a28803cbca88288b2be8894a894b8b4a8a0acb4a49cc094948a31acb1aead2529a522888b888a0b8b8c0b8a894a8b28a94a88a94b294a884a8a48c94c0a8b8a09cb6aaa8ac94aca09494a294a094430838b6a884b28e8ca49288a48a2525252525252a2524212a262428a2212ca8aaaa2c2a22262c2a262c222c29292a2229a22829a5272522222a2722262922252a2522880a21450505050505048504d45544a534353564f5054504a544524129291929190d51114d29354d292d290004a3a0a821a3a92726a525204889488a094949c94868486828c949e8696a09c8220840152929292929291529192919113129193129112911111d0511311511291d29084444444444444844454a494521529291929000048882888e82828a8282200321a32222a1a322a1a221a048888888888888488800000048282828282828482800), right := (denseAt (2^7) 0x880a044888e192070211140c21308002030c10011144020a08102060004204080000100) }
 (.gap 219060189739591200 (dv 11 (2^54) 0x898de7355845f3477d3a07ee8009b7e4c320bb383cf17d1c7aa3fd165b7a62f00ff026079cda9b0fcca7272f2d252fb0c711010d090099966ed57a0c04666a817ef8a00da1c4e9a73d40) (dv 11 (2^5) 0x63be6a4b5d715c) (sv 41 (2^58) 0x3d122a7d2aac805066b4355d3e3a0f58c282c8d3413555f7d08f75a62f89736cfe796074faa014ab2b9a706280c2808350ee28d96fe0f8800b5f049619aee6424a813b02b6ad55cfde73a6ac124f1a3a98d6e89621ba4a845f52550dc7dd81a7d407cc137f0d9b354aa0a1116305fd9b2659e1446c0b8ae8df2afbc1cee497e214fac9c1b390a005e07fe122d66f6100816930e0c299ffda8c30b39e) 0)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b41r1ok : b41r1.Valid t41 1 := by decide +kernel
def b41r3 : LengthCase 41 21 := .normal 10
 {base := (dv 21 (2^3) 0x6d820b01b0db6d82), step := (dv 21 (2^4) 0x2cc44242222a222222222), boundG := (sv 21 (2^5) 0x5151465452ca16500), var := ![8,9,11,12,14,15,16,17,18,19],
  numConst := 10333333333333313133303333303033133013303, numCoef := ![(10^19),(5*10^17),(10^13),(10^11),(200000000000000002*10^8),100000,200000000000000000020000,20,(60000000000600000000006*10^9),600000000000060000000000006000],
  rows := (sr 41 10 (2^7) 0x32c2a2234253425302524a0a92c20b125282432a28807979510511651129512971695141596939812929146359635a4a534a4511171117171817151295165152915296529510951491929517141396d555159295929294529412880716d5109651d49251149144a4a4a4a4a544a4842544c485142595155545854444c584c584458525254445344534a4e4a4444544e444c444a544a45102885141414141412141351551294d0d593d4151412951148a4a464a46435444534a534a4b4a400251d05410d1d3935292902444a444a4a4e4a43424341464a434b504e411000a94949494948a948c948c8898949894889488888e82889888948e94842222222222242222a524a2914948c948000488828882828a8282200643464445434543444340911111111110911000000241414141414241400), right := (denseAt (2^6) 0x14aa8e10520508e18c94d30384008b0c500420218514108300388188000080) }
 (.gap 219060189739591200 (dv 10 (2^53) 0x1b3f443c162cfe34e15f6ef273f579cc452a9987d7f89cbc088f00d777a33161e7efc7b60070e440bf38b6a2eaa00416e4dac1919fc8b26e91e3c00134b9dc9b10240) (dv 10 (2^6) 0x4003a324b306412) (sv 41 (2^58) 0x159c5ecd6a1722ae33d709af5f37853820e4d7988a675030c9e7618b03ebfa580163baf14240bb878aea6841a3c5e19c55c8c3f213be2cc6df5fa868f4e93b34324fe263899293aaf9ed25d6cd8bf58ffdb37b02dfa5988b8bcc2cc23a1b957f1e082f46b539e72e973634bb129f16faaf31319bfa02d9a9a44652fe5e7df46ee821221f130e5a518b92f2de85c3c18322ea904dbe) 1)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b41r3ok : b41r3.Valid t41 3 := by decide +kernel
def b41r5 : LengthCase 41 21 := .normal 8
 {base := (sv 21 (2^4) 0x15ad4516a54ad6b51525), step := (dv 21 (2^4) 0x22244242222a222222222), boundG := (sv 21 (2^5) 0x11465452ca16500), var := ![8,9,11,12,14,15,16,17],
  numConst := 12105555555555515155505055505055155015505, numCoef := ![(10^19),(5*10^17),(10^13),(10^11),(200000000000000002*10^8),100000,200000000000000000020000,20],
  rows := (sr 41 8 (2^7) 0x1444684a684a604a525841624a5048655440288288b28894a894a8a0acb49cc09494a8c6b2c6b494a694a888b888b8b8c0b8a8b28a948a94b294a8a48c94a8b8a09ca8ac94ac9494a294a8805109651d4925114951292929292951295131214509654555511131613161116151114d114d2939295139113111295129510289450505050504850544a5343564f5054544522929192951114d294d292d290005410d1d3935292909112911292939290d0519290d2d413911002a52525252522a5232226252625222523a0a226222523a5242222222222242224a2914948c94800488828882828a8288801911150d150d110d09111111111109110000090505050505090500), right := (denseAt (2^6) 0x24a28930430c901a8a80008c24a1809c90028c408008280180308200000000) }
 (.gap 219060189739591200 (dv 8 (2^53) 0x4f01e08e0557c2b7c13025fcf0125ee5cac18b00805824de1b2bf8437d7da2935f9fa396093599fc74f59ce7bfafe56cce27a3503f) ![(-16),67,63,3,24,34,10,9] (sv 41 (2^58) 0x6137640dfdee0ef0859f0264ca88360a16bc4a33d8382f91d24ddab842aa7a1dc8f51553e653da7efa6acf2a2a68383316bb5be7176d473411be960a4b5099859872c8437b4d3eee6984d67c57c5e281d7726dc6db20521c33bba2de3731650d2a478a506655cb3eac22216bf057516aaf5b94b69e53ae78b30e09be0f18cb7d11c0558d60fa) 1)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b41r5ok : b41r5.Valid t41 5 := by decide +kernel
def b41r7 : LengthCase 41 21 := .normal 10
 {base := (dv 21 (2^4) 0xe220202e00e40ee024622), step := (dv 21 (2^4) 0x2cc44242222a222222222), boundG := (sv 21 (2^5) 0x5151465452ca16500), var := ![8,9,11,12,14,15,16,17,18,19],
  numConst := 11321077717177717177107217707071177011707, numCoef := ![(10^19),(5*10^17),(10^13),(10^11),(200000000000000002*10^8),100000,200000000000000000020000,20,(60000000000600000000006*10^9),600000000000060000000000006000],
  rows := (sr 41 10 (2^7) 0x32c2a2234253425302524a0a92c20b125282432a28807979510511651129512971695141596939812929146359635a4a534a4511171117171817151295165152915296529510951491929517141396d555159295929294529412880716d5109651d49251149144a4a4a4a4a544a4842544c485142595155545854444c584c584458525254445344534a4e4a4444544e444c444a544a45102885141414141412141351551294d0d593d4151412951148a4a464a46435444534a534a4b4a400251d05410d1d3935292902444a444a4a4e4a43424341464a434b504e411000a94949494948a948c948c8898949894889488888e82889888948e94842222222222242222a524a2914948c948000488828882828a8282200643464445434543444340911111111110911000000241414141414241400), right := (denseAt (2^7) 0x810a134060819087061714302190c502080c1000d201060a0818206001c204080000100) }
 (.gap 219060189739591200 (dv 10 (2^53) 0xffe99525cb43e5bbdae805b97fd34b7093c781be6f656c68e7dfc940bde1ac807f59077fefad54010f48fc95e16026b42dd8bd33fd4c5e78e2c47004b4efd21d4cc0) (dv 10 (2^5) 0x2880da0e6e8b4) (sv 41 (2^58) 0x545877ab02d21ed318ace32e8c984655701be859a9b391b0c704a351c2b968254edced3bebaab60a8b58b6e6374b2514ccb7e965a7b397a7b1b0464bbe71aae6b6aaac2643b41392542e34b7d095b9889ce314dd129bd2801c8a2ad6f000da5c5eeb797aabcd1009841226d211663fa838d09cd40ac438f52dfc26d761dfa671b04086b34e26b2092bddd01e7c770c2fad281cd3a) 1)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b41r7ok : b41r7.Valid t41 7 := by decide +kernel
def b41r9 : LengthCase 41 21 := .normal 12
 {base := (sv 21 (2^5) 0x2534d0a1450882926a2285), step := (dv 21 (2^5) 0x26308411202149421084210842), boundG := (sv 21 (2^5) 0x14545195116594516500), var := ![8,9,10,11,12,13,14,15,16,17,18,19],
  numConst := 10143210939399119199309430909013199013909, numCoef := ![(10^19),(5*10^17),(9*10^15),(10^13),(10^11),(80000000000000008*10^10),(200000000000000002*10^8),100000,200000000000000000020000,20,(60000000000600000000006*10^9),600000000000060000000000006000],
  rows := (sr 41 12 (2^7) 0x32c2a22342531342526302524a0a92c20b123252824a432a28801e5e544144595f444a5e544a5c5a5450565a524e60624a4a4518d658d756929254d2914445c44505c5c502e2a252a2ca2a52a22a522aca52a212a292325302a2e2328272daaaa2b252b2825252c28a5282510c20716d5109651d194925251149144a4a4a4a4a4a4a2524212a262428a2212cad28aaaa2c2a22262c2a262c26222c29292a2229a22829a52392911115139113149112911512914402885141414141414110a09a8aa894a686a6ac9eaca0a8a094a88a4825252123252321aa2229a526a9a52625a520004a3a0a821a3a92726a7a525204889488a094948e4a43424341464a4f434b46504e4110420054a4a4a4a4a4a42a5232523222625232625262225222223a0a22622a2252223a52108888888888888844454a494521529290919290000244414447414142a0a088006434644454346454345444340911111111111104888000000120a0a0a0a0a0a0905000), right := (denseAt (2^7) 0x4c50a26382500a08146082848c051850a1220440091c1060514304050014203040000200) }
 (.gap 219060189739591200 (dv 12 (2^54) 0x5ae4c0577bb4017679082890e3f7d0959795e7a00a9e87a8a85d7f7de589047ff302a59efdb61950049e648ebb3ebfc5a759564a50400aae3c43907d01e09cbab2c70ff5027180cfee6fc548bf36406f80) (dv 12 (2^6) 0x30e5811620c4003514) (sv 41 (2^58) 0x17ac4e63b008850b9020ac8ce05a02b6e7a6cafaf745376c9014c9dfc0ac4ea44074d03009b955dfb808c3d7b03891a4ec9e587ab3fda0e94919898476f2ea3fbd729280c052d7faea22286fe9e8de58bae2a8ff4b2618226e71e86d5e6f0501d33d8da2da005bae6737809a2c8651ad752608de762bb9937c16f22df28bd6353fc4cf3fad9677792a2041b5873bca5f2fa44214c4c0fd37e74db0b2) 0)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b41r9ok : b41r9.Valid t41 9 := by decide +kernel
def cs41 : Fin 5 → LengthCase 41 21 := ![b41r1,b41r3,b41r5,b41r7,b41r9]
theorem classify41 (n : ℕ) (h : RemData n 41) : (n : ℤ) ∈ allowed266181 := by
 apply classify_table t41 t41ok cs41 ?_ n h
 intro i
 fin_cases i
 · exact b41r1ok
 · exact b41r3ok
 · exact b41r5ok
 · exact b41r7ok
 · exact b41r9ok
end D7Digit266181

namespace D7Digit266181
def t43 : GroupTable 43 21 := {
 trees := ![(.atom 2),(.atom 3),(.atom 4),(.atom 5),(.atom 6),(.atom 7),(.atom 8),(.atom 9),(.atom 23),(.atom 25),(.atom 27),(.atom 29),(.atom 31),(.join (.atom 16) (.atom 32)),(.join (.atom 17) (.atom 34)),(.atom 37),(.join (.atom 19) (.atom 38)),(.atom 41),(.atom 43),(.join (.atom 39) (.join (.atom 13) (.atom 26))),(.join (.join (.join (.join (.atom 11) (.atom 22)) (.join (.atom 33) (.last))) (.join (.join (.atom 12) (.atom 24)) (.join (.atom 18) (.atom 36)))) (.join (.atom 35) (.join (.join (.join (.atom 14) (.atom 28)) (.join (.atom 21) (.atom 42))) (.join (.join (.atom 15) (.atom 30)) (.join (.atom 20) (.atom 40))))))]
 mapping := ![0,1,2,3,4,5,6,7,20,20,20,19,20,20,13,14,20,16,20,20,20,8,20,9,19,10,20,11,20,12,13,20,14,20,20,15,16,19,20,17,20,18,20]
 reps := ![2,3,4,5,6,7,8,9,23,25,27,29,31,16,17,37,19,41,43,13,10]
 main := 20
 tens := 18
 coefficients := ![(10^42),(10^41),(10^40),(10^39),(10^38),(10^37),(10^36),(10^35),(10^21),(10^19),(10^17),(10^15),(10^13),(10000000000000001*10^12),(100000000000000001*10^10),(10^7),10000000000000000001000000,1000,10,10000000000001000000000000100000,11101100101110100010100101100010101]
}
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem t43ok : t43.Valid := by decide +kernel
def b43r1 : LengthCase 43 21 := .normal 11
 {base := (dv 21 (2^2) 0x2822828aaaa), step := (dv 21 (2^5) 0x26104411202109421084210842), boundG := (sv 21 (2^5) 0xa8ca8ca88b2ca16500), var := ![8,9,11,12,13,14,15,16,17,18,19],
  numConst := 1111111111111111111110111110101111101110101, numCoef := ![(10^21),(5*10^19),(10^15),(10^13),(80000000000000008*10^12),(200000000000000002*10^10),(10^7),20000000000000000002000000,1000,20,60000000000006000000000000600000],
  rows := (sr 43 11 (2^7) 0x415181409060605c604b524b60465e4166505c414c5462564a62684a62486267544f5652665a5041554a4a2001951655929114d29652d6569513131894139812131312882ac92ac9c94829a82945c445c44505c5c605c4554544f4a54454a544f545c544e605648445c4c42465b544a564a56504a4a514a4a2421840a54484e54524b48415c424a252525252525252a2528aa2725a8a92bad292926262a2a242c2a262c2a242a292a20ab252b23a520aba0a32a262b25222325262c2625100a228a0a0a0a0a0a0a090a098a896969c829c9e8a9a8ca0a8948a4825252325262a26a0a526a9a526a426a0007414c4c4f504e4d484c4c4125222522282525272525a1a727a2a42225a62123211210420152929292929292915293119192129193129192119191d312529111929312d31108888888888888890888a92948a42a52523252000120a220a223a0a0a2a0a11000a8c8c82868c8a868c828c8244444444444444424440000004828282828282828482800), right := (denseAt (2^7) 0x8260c04a1b0880014086c6190024a121c00600201800400106000c040050000206000000000) }
 (.gap 9419588158802421600 (dv 11 (2^59) 0x5ba4c801a158000da7e4a4862e26035506ef382873ff39feb16608218fe0aa652d8a0cf90184784d0193c95fb05b5e85423c07f30b4af3d3d9ce005152a8d3a3f910026d68fe1f04880611867b4d8b5400) (dv 11 (2^6) 0x1735465cc490dc3e0) (sv 43 (2^64) 0x1f120cb4c039fe19249a87ea6fc3df80337c816076747608393c09ae0400865c60695e1eb91dc7ce24ae7e64ff235722083f6401d3b32b2ec2547774c70fef5e98a07cad978dcd2d9060fa3af721d4ad4ac23aa08e512b5c1b1f7d4c6b061686e800a566498b85cc3b87c96377335bc7f96dd3531750a68f4f0be8ac4f2ad07d810ba6249ba39358ab8914bd2ed42a0960fe58c21607386dee13996b084a74503cfd5731e61630a5f599a3b6) 0)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b43r1ok : b43r1.Valid t43 1 := by decide +kernel
def b43r3 : LengthCase 43 21 := .normal 10
 {base := (dv 21 (2^3) 0x6c020b01b0db6d82), step := (dv 21 (2^4) 0x2c424242222a222222222), boundG := (sv 21 (2^5) 0x5465465452ca16500), var := ![8,9,11,12,14,15,16,17,18,19],
  numConst := 1033333333333331313330333330303313301330303, numCoef := ![(10^21),(5*10^19),(10^15),(10^13),(200000000000000002*10^10),(10^7),20000000000000000002000000,1000,20,60000000000006000000000000600000],
  rows := (sr 43 10 (2^7) 0x41518140a0605c604b524b60465e66505c414c5462564a624a62486267544f5652665041554a4a20032a2cab2522252ca5acad2a2626312830242626251055925592905350528b888b888b8b8c0b88aa8a89e94a894a89ea8b8a89cc0ac90b898848cb6a894ac94ac9494a29494484014a8909ca8a49082b884944a4a4a4a4a4a544a51544e4b51525a52524c4c545448585458544854525441564a564a41574146544c564a444a4c584c4a20288a2828282828282428262a25a5a720a7a2a6a3282a2522914948c9498a89a82949a949a909a8003a0a62627a826a4262620929112911292939292d0d393d15212d3109190890800a9494949494948a94988c8c90948c948c908c8c8e989294889498969888444444444444484445494a45229291929000120a220a220a0a2a0a1100151919050d190d19051904888888888888848880000024141414141414241400), right := (denseAt (2^7) 0x12023818a041c8c20034642111440016080020c1c1c00e082420a00102030010200080000100) }
 (.gap 9419588158802421600 (dv 10 (2^58) 0x47d722475dea1fc16621760b5854776d49559d82d9c1d42786e2a9edc0f778b49ab2997fe8f75b18b0bc03f36e6ef7e512e8fd28000f9ec14a3f53141fbd6c9f0033a457ada4f7180) (dv 10 (2^6) 0x7151ef3aa7ef953) (sv 43 (2^63) 0x421a09d4065af8252c7fcc3fe42be42f948fbdbdfb9bbc82d7f6165e87ce3d280704578d3a16fd8ae118debbbe93b1fcb5459469851552fe5f5deee57d05e39175ef06afd7282f958010012ea12ec76e174ef532b521a1a5f87e2002d27518509212a6068fa7819a525aac947a26906e891d95678abd601b7087193bb2abd8dee8c45ce8d40c24fcab9e43d5ab707a68f9975e19904cafdb932) 1)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b43r3ok : b43r3.Valid t43 3 := by decide +kernel
def b43r5 : LengthCase 43 21 := .normal 9
 {base := (sv 21 (2^4) 0x15a8516a54ad6b51525), step := (dv 21 (2^4) 0x22424242222a222222222), boundG := (sv 21 (2^5) 0x465465452ca16500), var := ![8,9,11,12,14,15,16,17,18],
  numConst := 1210555555555551515550505550505515501550505, numCoef := ![(10^21),(5*10^19),(10^15),(10^13),(200000000000000002*10^10),(10^7),20000000000000000002000000,1000,20],
  rows := (sr 43 9 (2^7) 0x518140a0605c60524b60465e66505c415462564a624a624862544f5652665041554a54401459564a444a594b59544c4c625060484c4c54415649564a414d41545c445c445c5c605c54544f4a544a544f54544e6056485c4c4246544a564a564a4a514a54484028909ca8a49082b884a8949494949494a894a89c96a2a4b4a4a498a8a890b0a8b0a890a8a882ac94ac9482ae82a898ac94889498b098a880a2514141414141412141512d2d39053d1535195129148a4a464a544d414a4d4a4d484d4000a62627a826a4262621252225222525272521a727a2a425a62123222420054a4a4a4a4a4a454a4646484a464a464846474c494a444a4c4b4c484444444444444844494a4522929192900048288828882828a8288800c8c82868c868c828c84888888888888848880000120a0a0a0a0a0a120a00), right := (denseAt (2^7) 0xa06506ca0d2048e05207ce12146060a0050203284c010144060a18002090004205080000100) }
 (.gap 9419588158802421600 (dv 9 (2^58) 0x6e4c5aa8c4b5df2cea2985355af01675aae0a380ec027d44bbfd549bfd63b2f0e17f757f8bbea4a7ce11c00a2ad260b9d5a3f459214b4a7f6200fe5df7e325547f) (dv 9 (2^6) 0xa98dac23bfa8f) (sv 43 (2^63) 0x14596ffdb11108182b4b8e2e8b6064685b3f66d558ecf384733f384fb11ca88c14249c4c58b36debc1c999190a43e7c4565e4e4a6118efb2796c7139f12f39417e5f38ad760eccf488be1f9fef71efdcf087c31cdd5dd6337894ba93f81dc6acda330b73901a41416ec8914cb3520102510537ab265f7abb43aafee98d6562d270dff2238cdecd72b7ab9552d2659737af91e45f2192d85210a) 0)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b43r5ok : b43r5.Valid t43 5 := by decide +kernel
def b43r7 : LengthCase 43 21 := .normal 10
 {base := (sv 21 (2^4) 0x1d28517a752ef454b4a5), step := (dv 21 (2^4) 0x2c424242222a222222222), boundG := (sv 21 (2^5) 0x5465465452ca16500), var := ![8,9,11,12,14,15,16,17,18,19],
  numConst := 1132107777717771717770721770707717701170707, numCoef := ![(10^21),(5*10^19),(10^15),(10^13),(200000000000000002*10^10),(10^7),20000000000000000002000000,1000,20,60000000000006000000000000600000],
  rows := (sr 43 10 (2^7) 0x41518140a0605c604b524b60465e66505c414c5462564a624a62486267544f5652665041554a4a20032a2cab2522252ca5acad2a2626312830242626251055925592905350528b888b888b8b8c0b88aa8a89e94a894a89ea8b8a89cc0ac90b898848cb6a894ac94ac9494a29494484014a8909ca8a49082b884944a4a4a4a4a4a544a51544e4b51525a52524c4c545448585458544854525441564a564a41574146544c564a444a4c584c4a20288a2828282828282428262a25a5a720a7a2a6a3282a2522914948c9498a89a82949a949a909a8003a0a62627a826a4262620929112911292939292d0d393d15212d3109190890800a9494949494948a94988c8c90948c948c908c8c8e989294889498969888444444444444484445494a45229291929000120a220a220a0a2a0a1100151919050d190d19051904888888888888848880000024141414141414241400), right := (denseAt (2^7) 0x253c18a03006401e3400a1b001c800205061100240000024200040c0000000202000000000) }
 (.gap 9419588158802421600 (dv 10 (2^58) 0x231a6111eaab4fdec894e362dd6273260f7fe1182ec1d343fbf9fa2e00b2e6b863ae63600464a4c7dfc3640429e3c6441db2024de14e09c23e80652d38c676a98027be4ea7e5e65bf) (dv 10 (2^6) 0x84944902419d470) (sv 43 (2^64) 0xcb7c73ff7a5e2382cf4411251621a846b4fa516cd063da82addc872445d7f9acf57e17414755f4f6424af0eac6403b279c853724eac1737722719f7705d67264f8f4c479610c8a5ca60076c038ad98328a2531b891215dcae488bd31724eeec8b1ef1c46770f5a81c1fc9fa34a2557f5e930650839cb5061e5547a4688033be81b657e00382f873d78f376dfc53c92179416010739d77e1928c840e) 1)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b43r7ok : b43r7.Valid t43 7 := by decide +kernel
def b43r9 : LengthCase 43 21 := .normal 12
 {base := (sv 21 (2^5) 0x129a0a1450882926a2285), step := (dv 21 (2^5) 0x26104411202149421084210842), boundG := (sv 21 (2^5) 0x15195195116594516500), var := ![8,9,10,11,12,13,14,15,16,17,18,19],
  numConst := 1014321099939911919990943090901919901390909, numCoef := ![(10^21),(5*10^19),(9*10^17),(10^15),(10^13),(80000000000000008*10^12),(200000000000000002*10^10),(10^7),20000000000000000002000000,1000,20,60000000000006000000000000600000],
  rows := (sr 43 12 (2^7) 0x41518140906060585c604b524b60465e416650665c414c5462564a62684a6258486267544f5652665a504167554a4a2000ca8b2ac9488a694b2c896b2b4a89898c4a09cc090a4989894415649564e4a414c4d414a2e222e22282e2e281711551513d2951152951293d517151398159211171315909196d51295929594129296145292890861014a8909ca8a496908282b884944a4a4a4a4a4a4a4a2528aa2725a8a92bad2929a926262a2a242c2a262c2a2c242a292a20ab252b23a520a5d051951315929111929312961312880288a282828282828282214131512d2d3905393d153d351941512914904a4a42464a4c544d414a4d534a4d43484d40007414c4c4f504e4d48524c4c4125222522282525239292d0d393d1521112d3115091908908210054a4a4a4a4a4a4a42a52623232425232625232524232323a624a5222325262525a62211111111111111110888a92948a42a525212325200009051105111d05050a8284400151919050d19150d190d0519048888888888888882444000000120a0a0a0a0a0a0a0905000), right := (denseAt (2^7) 0x4074c14a1a200d00a302020d2864c0e0050a0310440101c1c20514004080014203040000200) }
 (.gap 9419588158802421600 (dv 12 (2^59) 0xe87d685dacc7c7f9a44fe297344fe078f18f869692d868110502b11c200494cb0f4775a6ff412f1ddf2788500d961bc8eca7f480744733a843c3c01da0bb51483cd8089155b899c651fe7971b4148b4b003544fd65496613f) ![10,1,4,(-3),3,1,6,22,2,9,5,8] (sv 43 (2^63) 0x442f58d391268a7a7f6024755b527449e56a2db12e49ce817c6c974e8cca95581b62c7c960f3b2ab882d0750f5e0013c9cdf2dc93ed4987285df49b7a53f2f5116e943e914e95ddc81a22ae61bf07a08d410d389fded19cf8eaba53b8ae2f5bc57db7e15baa47278503cb5a98f688b4bcf57a2a29b23d8a9d78ec1f27a5c3f9e7febfce58750527b691b2bd5695fa73e36779190df98c3c6eb247dca51dd97ce38334c93f0900f7eeff3443d1e88654199ef131f3bd46bf7fe) 1)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b43r9ok : b43r9.Valid t43 9 := by decide +kernel
def cs43 : Fin 5 → LengthCase 43 21 := ![b43r1,b43r3,b43r5,b43r7,b43r9]
theorem classify43 (n : ℕ) (h : RemData n 43) : (n : ℤ) ∈ allowed266181 := by
 apply classify_table t43 t43ok cs43 ?_ n h
 intro i
 fin_cases i
 · exact b43r1ok
 · exact b43r3ok
 · exact b43r5ok
 · exact b43r7ok
 · exact b43r9ok
end D7Digit266181

namespace D7Digit266181
def t45 : GroupTable 45 20 := {
 trees := ![(.atom 2),(.atom 3),(.atom 4),(.atom 5),(.atom 6),(.atom 7),(.atom 8),(.atom 9),(.atom 25),(.atom 27),(.atom 29),(.atom 31),(.join (.atom 16) (.atom 32)),(.join (.atom 17) (.atom 34)),(.atom 37),(.join (.atom 19) (.atom 38)),(.atom 41),(.atom 43),(.join (.atom 39) (.join (.atom 13) (.atom 26))),(.join (.atom 35) (.join (.join (.join (.join (.atom 11) (.atom 22)) (.join (.atom 33) (.atom 44))) (.join (.join (.atom 14) (.atom 28)) (.join (.atom 21) (.atom 42)))) (.join (.join (.join (.atom 20) (.atom 40)) (.join (.atom 23) (.last))) (.join (.join (.atom 45) (.join (.atom 15) (.atom 30))) (.join (.join (.atom 12) (.atom 24)) (.join (.atom 18) (.atom 36)))))))]
 mapping := ![0,1,2,3,4,5,6,7,19,19,19,18,19,19,12,13,19,15,19,19,19,19,19,8,18,9,19,10,19,11,12,19,13,19,19,14,15,18,19,16,19,17,19,19,19]
 reps := ![2,3,4,5,6,7,8,9,25,27,29,31,16,17,37,19,41,43,13,10]
 main := 19
 tens := 19
 coefficients := ![(10^44),(10^43),(10^42),(10^41),(10^40),(10^39),(10^38),(10^37),(10^21),(10^19),(10^17),(10^15),(10000000000000001*10^14),(100000000000000001*10^12),(10^9),(10000000000000000001*10^8),100000,1000,1000000000000100000000000010000000,1110110010111110001010010110001010111]
}
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem t45ok : t45.Valid := by decide +kernel
def b45r1 : LengthCase 45 20 := .empty 19
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b45r1ok : b45r1.Valid t45 1 := by decide +kernel
def b45r3 : LengthCase 45 20 := .empty 19
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b45r3ok : b45r3.Valid t45 3 := by decide +kernel
def b45r5 : LengthCase 45 20 := .empty 19
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b45r5ok : b45r5.Valid t45 5 := by decide +kernel
def b45r7 : LengthCase 45 20 := .empty 19
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b45r7ok : b45r7.Valid t45 7 := by decide +kernel
def b45r9 : LengthCase 45 20 := .empty 19
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b45r9ok : b45r9.Valid t45 9 := by decide +kernel
def cs45 : Fin 5 → LengthCase 45 20 := ![b45r1,b45r3,b45r5,b45r7,b45r9]
theorem classify45 (n : ℕ) (h : RemData n 45) : (n : ℤ) ∈ allowed266181 := by
 apply classify_table t45 t45ok cs45 ?_ n h
 intro i
 fin_cases i
 · exact b45r1ok
 · exact b45r3ok
 · exact b45r5ok
 · exact b45r7ok
 · exact b45r9ok
end D7Digit266181

namespace D7Digit266181
def t47 : GroupTable 47 21 := {
 trees := ![(.atom 2),(.atom 3),(.atom 4),(.atom 5),(.atom 6),(.atom 7),(.atom 8),(.atom 9),(.atom 25),(.atom 27),(.atom 29),(.atom 31),(.join (.atom 17) (.atom 34)),(.atom 37),(.join (.atom 19) (.atom 38)),(.atom 41),(.atom 43),(.join (.atom 23) (.atom 46)),(.atom 47),(.join (.atom 39) (.join (.atom 13) (.atom 26))),(.join (.join (.atom 35) (.join (.join (.join (.atom 14) (.atom 28)) (.join (.atom 21) (.atom 42))) (.join (.join (.atom 15) (.atom 30)) (.join (.atom 20) (.atom 40))))) (.join (.join (.join (.atom 16) (.atom 32)) (.join (.atom 45) (.last))) (.join (.join (.join (.atom 11) (.atom 22)) (.join (.atom 33) (.atom 44))) (.join (.join (.atom 12) (.atom 24)) (.join (.atom 18) (.atom 36))))))]
 mapping := ![0,1,2,3,4,5,6,7,20,20,20,19,20,20,20,12,20,14,20,20,20,17,20,8,19,9,20,10,20,11,20,20,12,20,20,13,14,19,20,15,20,16,20,20,17,18,20]
 reps := ![2,3,4,5,6,7,8,9,25,27,29,31,17,37,19,41,43,23,47,13,10]
 main := 20
 tens := 18
 coefficients := ![(10^46),(10^45),(10^44),(10^43),(10^42),(10^41),(10^40),(10^39),(10^23),(10^21),(10^19),(10^17),(100000000000000001*10^14),(10^11),(10000000000000000001*10^10),(10^7),100000,10000000000000000000000100,10,(100000000000010000000000001*10^9),111011101011101000101011011000101011001]
}
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem t47ok : t47.Valid := by decide +kernel
def b47r1 : LengthCase 47 21 := .normal 11
 {base := (dv 21 (2^2) 0x288220aaaaa), step := (dv 21 (2^4) 0x2c4422424222a22222222), boundG := (sv 21 (2^5) 0xa8a32ca8ca8cb28500), var := ![8,10,11,12,13,14,15,16,17,18,19],
  numConst := 11111111111111111111111111101011111011101011101, numCoef := ![(5*10^23),(10^19),(10^17),(200000000000000002*10^14),(10^11),(20000000000000000002*10^10),(10^7),100000,20000000000000000000000200,20,(600000000000060000000000006*10^9)],
  rows := (sr 47 11 (2^7) 0x28d0a0a0a0a0a0a0a0c090a49f6d615641455e6a6054646a4e4e5652686c444a342525342534252522a82a2818140a0605c4654615846654f6049685b46544a684a44684a684a604854664151634a4c5265674a2007951651129051165112951115109598919395109298928c6b494c6b2c6b494a694445c5c445c445c5c6054544a454a59454a454a594a544a46565a54444a4e485b54564a4a564a564a4a514a24200caa2c2caa2229a723292425129292929292929295109515921450d09693d516951516131611131613161114951114d29114d114d293911513111293911311129512880289450505050505050504849544d534e4e56525155445054452522914948c8ca894a69488a694a694968001105090d3d19390509293d0488949488948894949c9486948c8a928688949c9084484002a52525252525252522a3232526252226252625222223a6222520a226222523a21111111111111111121152514948a452523200012220a0a220a220a0a2a11000c8c868a86888a868a86888244444444444444444240000004828282828282828284800), right := (denseAt (2^7) 0xa0120148020404a08305d01e141421a28408051000a1020080051c2820504204050014202040000200) }
 (.gap 442720643463713815200 (dv 11 (2^65) 0xca05c92685bd83fcdb0ccee96ff28e9e5795f1383e807d2017c2e4895a8e27bfc564a00aaf93ae9fc8f2c3b928f7109803bd459a240d20f3f36c4bd6e5aa5ba9f84386f26a6b732bfcccc9269f91f0d28035286ae65746a900) (dv 11 (2^7) 0x512b08c20d05122a70b) (sv 47 (2^69) 0x550d77d6f20aa7e14fd56ea7260112031305611c9ea2b1f824210112e1268ac7b9e0107c5d3c2a3a9a86dce66c631e240258c904148cb41fa2305ba777282c65d9d8596c4804421f397adbfe2dd997ae8f672e3426aa2ad9170b02ee0b4b947e27b82b2754c89a782046bd01736b6d02d367e867a467d5ed1c06561d9ac53233d9db267325f4079cfbe716a1a4c890c06dec6db8da119cdb234b522201d0af0fb157d3fabab36f8ba551d2188e8a3064e1e7cf35aea51d6a802) 0)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b47r1ok : b47r1.Valid t47 1 := by decide +kernel
def b47r3 : LengthCase 47 21 := .normal 11
 {base := (dv 21 (2^3) 0x6c10082036db6d82), step := (dv 21 (2^4) 0x2c4422424222a22222222), boundG := (sv 21 (2^5) 0xa8a32ca8ca8cb28500), var := ![8,10,11,12,13,14,15,16,17,18,19],
  numConst := 10333333333333313133313333303033133013303033103, numCoef := ![(5*10^23),(10^19),(10^17),(200000000000000002*10^14),(10^11),(20000000000000000002*10^10),(10^7),100000,20000000000000000000000200,20,(600000000000060000000000006*10^9)],
  rows := (sr 47 11 (2^7) 0x28d0a0a0a0a0a0a0a0c090a49f6d615641455e6a6054646a4e4e5652686c444a342525342534252522a82a2818140a0605c4654615846654f6049685b46544a684a44684a684a604854664151634a4c5265674a2007951651129051165112951115109598919395109298928c6b494c6b2c6b494a694445c5c445c445c5c6054544a454a59454a454a594a544a46565a54444a4e485b54564a4a564a564a4a514a24200caa2c2caa2229a723292425129292929292929295109515921450d09693d516951516131611131613161114951114d29114d114d293911513111293911311129512880289450505050505050504849544d534e4e56525155445054452522914948c8ca894a69488a694a694968001105090d3d19390509293d0488949488948894949c9486948c8a928688949c9084484002a52525252525252522a3232526252226252625222223a6222520a226222523a21111111111111111121152514948a452523200012220a0a220a220a0a2a11000c8c868a86888a868a86888244444444444444444240000004828282828282828284800), right := (denseAt (2^7) 0xa2c30152111c74a1a28310000038a1328240170000a011c380011c0020500004030014200040000200) }
 (.gap 442720643463713815200 (dv 11 (2^64) 0xbfbaa1099e9a37f4e1252147b3a4b5f0747ddd7fcf49d7f374a84650ce92ebf7f6be371de512ebf5c5e2eb7b886bc4008056ff647dbeb000a41dea37f140cff6fa2ed1fe57ea7c040d5b5d5c10aba00aec85a1fdc7a9a40) (dv 11 (2^7) 0x10c89a44da20d5ca9701) (sv 47 (2^69) 0x117a6f69960c429e01a8d91416b4bbbacd1d2c18664a29747a5206f5c16fbf57fb38c10aaf9c8943ca024c5fc28ac4ed5762f2112f4fdd16ba14efaf4a8686098ed910b412dee52ad32d3c3f5f1648ca6c9a8d7112612837316085040f155a970a8b6b3764320f234c882f3cc1814c4aaaa39d948285cd35e7d5bb9ab6c146a8f2f7dad1fe3090ec5e80d42f59447edd88e63e28f6219c17ce65fcb6e9000477f24a9069e925de62a52693bf15b02627063197e0717252694712) 0)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b47r3ok : b47r3.Valid t47 3 := by decide +kernel
def b47r5 : LengthCase 47 21 := .normal 10
 {base := (sv 21 (2^4) 0x15a8a1452aad6b51525), step := (dv 21 (2^4) 0x224422424222a22222222), boundG := (sv 21 (2^5) 0x8a32ca8ca8cb28500), var := ![8,10,11,12,13,14,15,16,17,18],
  numConst := 12105555555555515155515055505055155015505055105, numCoef := ![(5*10^23),(10^19),(10^17),(200000000000000002*10^14),(10^11),(20000000000000000002*10^10),(10^7),100000,20000000000000000000000200,20],
  rows := (sr 47 10 (2^7) 0x14685050505050505060524fb6b0ab20a2af352a323527272b293436222a342525342534252522aa2818140a0605c54615846654f6049685b544a684a44684a684a6054664151634a4c52656754400a2ca22520a22ca2252a2a212b3123272a2125312a31ad2531acb1ad2529aa222e2e222e222e2e302a2522a52ca2a522a52caa25232b2d2a222527242a2b25252b252b252528aa24200a2c2caa2229a72329242a25252525252525252a2a2b2428a1a12d27aa2d2a2c262c22262c262c222a2229a52229a229a5272a26222527222622252a2a200a2a2828282828282828242a26a9a7272b2928aaa22a22929148a4a46544a534a44534a534a4b40005090d3d19390509293d091129291129112929390d291915250d1129392111210015292929292929292915192931291131293129111d31112905113111291d211111111111111111212514948a4525232000488828288828882828a888006434543444543454344424444444444444444424000002414141414141414142400), right := (denseAt (2^7) 0x2132c64a033888a0a0c5c800407c21314680101450216281c006203c20a0028209001c200080000100) }
 (.gap 442720643463713815200 (dv 10 (2^64) 0x16faed34dbcf7101c7b527bde46d21f1f0f6e4ec0b32a80177738cdee606fbf2bfb6c4bd3feb2000d1497e2c9c4c4c0351cfb58c88915c064aa58a7e53894c0072168f72bb1debfa49b2c2df8d6f140) (dv 10 (2^7) 0x904cda0b13be5ddf2) (sv 47 (2^69) 0x83af568b2d78c0f0c2a0a3f8566bdbe71924e69c030e1af1d8916eed22b2b6481c51f840869012e30954820f353d1a75f622009089229ec205420aecbf72342f76bbf2adebcfe345d4f761a5d74b7fc60cd29439412e49838167e9d502146ca57fd770b415696340ff2b94bdc62875495f6b3282ba63d9c5e2b87a620c1cbc757fd4557a5c1a100c7ad92798223852ded1fb9b206cb6696e2b1f44bccfe59aa03a7721b7da37694e2f7ec10fe5ac86fe6a) 0)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b47r5ok : b47r5.Valid t47 5 := by decide +kernel
def b47r7 : LengthCase 47 21 := .normal 11
 {base := (sv 21 (2^4) 0x1d28a1453a9ef454b4a5), step := (dv 21 (2^4) 0x2c4422424222a22222222), boundG := (sv 21 (2^5) 0xa8a32ca8ca8cb28500), var := ![8,10,11,12,13,14,15,16,17,18,19],
  numConst := 11321077777177717177717217707077177011707077107, numCoef := ![(5*10^23),(10^19),(10^17),(200000000000000002*10^14),(10^11),(20000000000000000002*10^10),(10^7),100000,20000000000000000000000200,20,(600000000000060000000000006*10^9)],
  rows := (sr 47 11 (2^7) 0x28d0a0a0a0a0a0a0a0c090a49f6d615641455e6a6054646a4e4e5652686c444a342525342534252522a82a2818140a0605c4654615846654f6049685b46544a684a44684a684a604854664151634a4c5265674a2007951651129051165112951115109598919395109298928c6b494c6b2c6b494a694445c5c445c445c5c6054544a454a59454a454a594a544a46565a54444a4e485b54564a4a564a564a4a514a24200caa2c2caa2229a723292425129292929292929295109515921450d09693d516951516131611131613161114951114d29114d114d293911513111293911311129512880289450505050505050504849544d534e4e56525155445054452522914948c8ca894a69488a694a694968001105090d3d19390509293d0488949488948894949c9486948c8a928688949c9084484002a52525252525252522a3232526252226252625222223a6222520a226222523a21111111111111111121152514948a452523200012220a0a220a220a0a2a11000c8c868a86888a868a86888244444444444444444240000004828282828282828284800), right := (denseAt (2^7) 0xa0a28500234c08a0e483ca0a102ca08285cc021c50a140044011042020514044000008203040000200) }
 (.gap 442720643463713815200 (dv 11 (2^64) 0xbfbaa1099e9a37f4e1252147b3a4b5f0747ddd7fcf49d7f374a84650ce92ebf7f6be371de512ebf5c5e2eb7b886bc4008056ff647dbeb000a41dea37f140cff6fa2ed1fe57ea7c040d5b5d5c10aba00aec85a1fdc7a9a40) (dv 11 (2^7) 0xc3094a70516780a410) (sv 47 (2^69) 0x117a6f69960c429e01a8d91416b4bbbacd1d2c18664a29747a5206f5c16fbf57fb38c10aaf9c8943ca024c5fc28ac4ed5762f2112f4fdd16ba14efaf4a8686098ed910b412dee52ad32d3c3f5f1648ca6c9a8d7112612837316085040f155a970a8b6b3764320f234c882f3cc1814c4aaaa39d948285cd35e7d5bb9ab6c146a8f2f7dad1fe3090ec5e80d42f59447edd88e63e28f6219c17ce65fcb6e9000477f24a9069e925de62a52693bf15b02627063197e0717252694712) 0)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b47r7ok : b47r7.Valid t47 7 := by decide +kernel
def b47r9 : LengthCase 47 21 := .normal 12
 {base := (sv 21 (2^5) 0x129a141428442926a2285), step := (dv 21 (2^5) 0x2610821104410a4a1084210842), boundG := (sv 21 (2^5) 0x15146595195196514500), var := ![8,9,10,11,12,13,14,15,16,17,18,19],
  numConst := 10143210999399919199919430909099199013909099109, numCoef := ![(5*10^23),(9*10^21),(10^19),(10^17),(200000000000000002*10^14),(10^11),(20000000000000000002*10^10),(10^7),100000,20000000000000000000000200,20,(600000000000060000000000006*10^9)],
  rows := (sr 47 12 (2^7) 0xa342828282828282828121493edac2ac828abcacd4c0a8c8d49c9caca4d0d8d08894684a4a684a684a4a42a82a2818140a060585c4654615846654f604968495b46544a684a44684a684a4c604854664151634a4c526548674a2003ca8b288948288b28894bca888a884acc48c9ca88494c0c494635a4a6359635a4a49534a222e2e222e222e2e2815151291529651529152915652951291959695111293951216d5159292959295929296145289080195458595444534e465252484a252525252525252525109515921450d09693d5155695151613161113161316131114951114d29114d114d291c88a89888949c8898889488a894400a25141414141414141411092a89aa69c9caca4a2aaa288a0a88a4a452292909191951294d29114d294d29312d0001105090d3d1939050929353d0488949488948894948e4a434a46454943444a4e434842242000a94949494949494948546464a4c4a444c4a4c4a4c4444474c444a41444c444a4447442222222222222222221152514948a4525212320000911050511051105050a8440019190d150d11150d150d1511048888888888888888824000000120a0a0a0a0a0a0a0a09000), right := (denseAt (2^7) 0xa275815229048ca232c5501e2c3820528488172c50a151c080031c1420504244030014202040000200) }
 (.gap 442720643463713815200 (dv 12 (2^65) 0x3436f1e3351f547f8304c07b032d425dc8cab126092bdf45e383c30b431163fbfa7e25df1c0491ca03b3cc0eb1599cdefd84800afed3d23ffe5938ab43134a4500836d5a22e5512f3f97af6d22155e69e005540e59fe1df6dfe0194e381099c987f) (dv 12 (2^6) 0x5a22c608bf9e926401) (sv 47 (2^69) 0x287d2680f60f4229ea68a75e29a808572b56710e9a5ae3216203d10ef2dfb1340b7f0801779ed9cb1623ad52b47357afb750709f1429d135166e2d6c9e2fa05eed2122ff2404d9915a9cb0decb280ad698ec81e2b23abcf52c15d3ac2ec4e300a3417e0595d9892ecf50d24133dc6eb9bf4b8c1941259e8a291c7d97ad83850d3350529ea3c56d073c580405ed5cea8091b3197ae4e82d8efbd3c38f994077b7f20c3e1cc0e5d2ccae8d9d312c913f3a14d6192d3fec3264aa) 1)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem b47r9ok : b47r9.Valid t47 9 := by decide +kernel
def cs47 : Fin 5 → LengthCase 47 21 := ![b47r1,b47r3,b47r5,b47r7,b47r9]
theorem classify47 (n : ℕ) (h : RemData n 47) : (n : ℤ) ∈ allowed266181 := by
 apply classify_table t47 t47ok cs47 ?_ n h
 intro i
 fin_cases i
 · exact b47r1ok
 · exact b47r3ok
 · exact b47r5ok
 · exact b47r7ok
 · exact b47r9ok
end D7Digit266181

namespace D7Digit266181
open Finset

def codeNumber (L r : ℕ) : ℕ := ∑ i : Fin L, r % (i.val+2) * 10^(L-1-i.val)

lemma classify_small {L : ℕ} (D : ℕ) (hD : 0 < D)
    (hd : ∀ i : Fin L, i.val+2 ∣ D) (hd2 : 2 ∣ D)
    (hc : ∀ r : Fin D, r.val % 2 = 1 → codeNumber L r.val % D = r.val →
      ((codeNumber L r.val : ℕ) : ℤ) ∈ allowed266181)
    (n : ℕ) (h : RemData n L) : (n : ℤ) ∈ allowed266181 := by
  have hn : n = codeNumber L (n % D) := by
    calc
      n = ∑ i : Fin L, n % (i.val+2) * 10^(L-1-i.val) := h.reconstruction
      _ = codeNumber L (n % D) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Nat.mod_mod_of_dvd n (hd i)]
  have ho : (n % D) % 2 = 1 := by
    rw [Nat.mod_mod_of_dvd n hd2]
    exact h.odd
  have he : codeNumber L (n % D) % D = n % D := by rw [← hn]
  have hh := hc ⟨n % D, Nat.mod_lt n hD⟩ ho he
  rwa [← hn] at hh

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem small1_checked : ∀ r : Fin 2, r.val % 2 = 1 → codeNumber 1 r.val % 2 = r.val →
    ((codeNumber 1 r.val : ℕ) : ℤ) ∈ allowed266181 := by decide +kernel

theorem classify1 (n : ℕ) (h : RemData n 1) : (n : ℤ) ∈ allowed266181 := by
  exact classify_small 2 (by decide) (by decide +kernel) (by decide) small1_checked n h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem small2_checked : ∀ r : Fin 6, r.val % 2 = 1 → codeNumber 2 r.val % 6 = r.val →
    ((codeNumber 2 r.val : ℕ) : ℤ) ∈ allowed266181 := by decide +kernel

theorem classify2 (n : ℕ) (h : RemData n 2) : (n : ℤ) ∈ allowed266181 := by
  exact classify_small 6 (by decide) (by decide +kernel) (by decide) small2_checked n h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem small3_checked : ∀ r : Fin 12, r.val % 2 = 1 → codeNumber 3 r.val % 12 = r.val →
    ((codeNumber 3 r.val : ℕ) : ℤ) ∈ allowed266181 := by decide +kernel

theorem classify3 (n : ℕ) (h : RemData n 3) : (n : ℤ) ∈ allowed266181 := by
  exact classify_small 12 (by decide) (by decide +kernel) (by decide) small3_checked n h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem small4_checked : ∀ r : Fin 60, r.val % 2 = 1 → codeNumber 4 r.val % 60 = r.val →
    ((codeNumber 4 r.val : ℕ) : ℤ) ∈ allowed266181 := by decide +kernel

theorem classify4 (n : ℕ) (h : RemData n 4) : (n : ℤ) ∈ allowed266181 := by
  exact classify_small 60 (by decide) (by decide +kernel) (by decide) small4_checked n h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem small5_checked : ∀ r : Fin 60, r.val % 2 = 1 → codeNumber 5 r.val % 60 = r.val →
    ((codeNumber 5 r.val : ℕ) : ℤ) ∈ allowed266181 := by decide +kernel

theorem classify5 (n : ℕ) (h : RemData n 5) : (n : ℤ) ∈ allowed266181 := by
  exact classify_small 60 (by decide) (by decide +kernel) (by decide) small5_checked n h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem small6_checked : ∀ r : Fin 420, r.val % 2 = 1 → codeNumber 6 r.val % 420 = r.val →
    ((codeNumber 6 r.val : ℕ) : ℤ) ∈ allowed266181 := by decide +kernel

theorem classify6 (n : ℕ) (h : RemData n 6) : (n : ℤ) ∈ allowed266181 := by
  exact classify_small 420 (by decide) (by decide +kernel) (by decide) small6_checked n h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem small7_checked : ∀ r : Fin 840, r.val % 2 = 1 → codeNumber 7 r.val % 840 = r.val →
    ((codeNumber 7 r.val : ℕ) : ℤ) ∈ allowed266181 := by decide +kernel

theorem classify7 (n : ℕ) (h : RemData n 7) : (n : ℤ) ∈ allowed266181 := by
  exact classify_small 840 (by decide) (by decide +kernel) (by decide) small7_checked n h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem small8_checked : ∀ r : Fin 2520, r.val % 2 = 1 → codeNumber 8 r.val % 2520 = r.val →
    ((codeNumber 8 r.val : ℕ) : ℤ) ∈ allowed266181 := by decide +kernel

theorem classify8 (n : ℕ) (h : RemData n 8) : (n : ℤ) ∈ allowed266181 := by
  exact classify_small 2520 (by decide) (by decide +kernel) (by decide) small8_checked n h

end D7Digit266181

namespace D7Digit266181
open Finset

def knownNat266181 : Finset ℕ := {1,11311,1032327,1210565,11121217,101033565,111214177,
  113411719,121254557,123254387,10333633323,12105652565,11121314781937}

lemma pattern_iff_fin (n : ℕ) : Pattern n ↔
    0 < n ∧ ∀ i : Fin (Nat.digits 10 n).length,
      n % (i.val+2) = (Nat.digits 10 n).reverse.getD i.val 0 := by
  constructor
  · intro h
    exact ⟨h.1, fun i => h.2 i.val i.isLt⟩
  · rintro ⟨hn, hi⟩
    exact ⟨hn, fun i hh => hi ⟨i,hh⟩⟩

lemma known_valid (n : ℕ) (hn : n ∈ knownNat266181) : Pattern n := by
  simp only [knownNat266181, Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact (pattern_iff_fin _).mpr (by decide +kernel)

lemma int_known {n : ℕ} (h : (n : ℤ) ∈ allowed266181) : n ∈ knownNat266181 := by
  simp [allowed266181] at h
  simp only [knownNat266181, Finset.mem_insert, Finset.mem_singleton]
  omega

lemma all_classified (n : ℕ) (h : Pattern n) : n ∈ knownNat266181 := by
  have hb := pattern_length_le h
  have hp := rem_data h
  have he := even_length_small (pattern_arith h) (pattern_odd h)
  have hLp : 0 < (Nat.digits 10 n).length :=
    List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr (Nat.ne_of_gt h.1))
  generalize hlen : (Nat.digits 10 n).length = L at hb hp he hLp
  apply int_known
  interval_cases L
  · exact classify1 n hp
  · exact classify2 n hp
  · exact classify3 n hp
  · exact classify4 n hp
  · exact classify5 n hp
  · exact classify6 n hp
  · exact classify7 n hp
  · exact classify8 n hp
  · exact classify9 n hp
  · exact classify10 n hp
  · exact classify11 n hp
  · exact classify12 n hp
  · exact classify13 n hp
  · exact classify14 n hp
  · exact classify15 n hp
  · exact classify16 n hp
  · exact classify17 n hp
  · exact classify18 n hp
  · exact classify19 n hp
  · omega
  · exact classify21 n hp
  · omega
  · exact classify23 n hp
  · omega
  · exact classify25 n hp
  · omega
  · exact classify27 n hp
  · omega
  · exact classify29 n hp
  · omega
  · exact classify31 n hp
  · omega
  · exact classify33 n hp
  · omega
  · exact classify35 n hp
  · omega
  · exact classify37 n hp
  · omega
  · exact classify39 n hp
  · omega
  · exact classify41 n hp
  · omega
  · exact classify43 n hp
  · omega
  · exact classify45 n hp
  · omega
  · exact classify47 n hp

lemma whole : {n : ℕ | Pattern n} = (knownNat266181 : Set ℕ) := by
  ext n
  constructor
  · exact all_classified n
  · exact known_valid n

end D7Digit266181
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a266181.main := by
  simpa only [D7Digit266181.Pattern, D7Digit266181.knownNat266181] using D7Digit266181.whole
