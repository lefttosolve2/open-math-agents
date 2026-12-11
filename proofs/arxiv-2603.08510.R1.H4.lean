import OMAReductions.R_arxiv_2603_08510_R1
import Mathlib

/-!
# Wei’s overpartition congruence modulo 23

For every natural number `n` with residue 29, 53, 61, 69, 77 or 101 modulo 104,
the number of overpartitions of `23 * 13^2 * n` is divisible by 23.

This formalizes the modulo-23 assertion in Wei, arXiv:2603.08510. The anonymous
paper *Overpartition congruences modulo 17, 19 and 23: proofs of three conjectures
of Wei*, Theorem 1 (https://doi.org/10.5281/zenodo.23319157), supplies the
two Hecke identities and the residue-class argument. We prove both identities
from the level-four theta transformation law and the weight-twelve Sturm bound.

The elementary overpartition and theta identities and the level-four analytic
infrastructure are adapted from @apullin’s modulo-seven proof and
@nanami233333’s modulo-seventeen proof, respectively:
https://github.com/lefttosolve2/open-math-agents/pull/175558 and
https://github.com/lefttosolve2/open-math-agents/pull/204131.
The weight, character, cosets, Gauss sum, Fourier coefficients and final
comparison below are specialized to the primes 23 and 13.
-/

section
/-! The elementary theta-series and overpartition identities below are adapted from the modulo-seven proof by @apullin and the modulo-seventeen proof by @nanami233333. -/

open Finset PowerSeries
open scoped PowerSeries.WithPiTopology

namespace WeiMod23

abbrev K := ZMod 23
abbrev S := PowerSeries K

instance : Fact (Nat.Prime 23) := ⟨by decide⟩

instance : IsTopologicalRing K where
  continuous_add := continuous_of_discreteTopology
  continuous_mul := continuous_of_discreteTopology
  continuous_neg := continuous_of_discreteTopology

noncomputable section

abbrev V (d : ℕ) (f : S) (hd : d ≠ 0 := by decide) : S := expand d hd f
abbrev q : S := PowerSeries.X

lemma V_pow (d : ℕ) (hd : d ≠ 0) (f : S) (n : ℕ) :
    V d (f ^ n) hd = V d f hd ^ n := map_pow (expand d hd) f n
lemma V_add (d : ℕ) (hd : d ≠ 0) (f g : S) :
    V d (f + g) hd = V d f hd + V d g hd := map_add (expand d hd) f g
lemma V_prod (d : ℕ) (hd : d ≠ 0) (f g : S) :
    V d (f * g) hd = V d f hd * V d g hd := map_mul (expand d hd) f g
lemma V_sub (d : ℕ) (hd : d ≠ 0) (f g : S) :
    V d (f - g) hd = V d f hd - V d g hd := map_sub (expand d hd) f g
lemma V_neg (d : ℕ) (hd : d ≠ 0) (f : S) :
    V d (-f) hd = -V d f hd := map_neg (expand d hd) f
lemma V_one (d : ℕ) (hd : d ≠ 0) :
    V d (1 : S) hd = 1 := map_one (expand d hd)
lemma V_nat (d : ℕ) (hd : d ≠ 0) (n : ℕ) :
    V d (n : S) hd = (n : S) := map_natCast (expand d hd) n
lemma V_two (d : ℕ) (hd : d ≠ 0) :
    V d (2 : S) hd = 2 := map_ofNat (expand d hd) 2
lemma V_const (d : ℕ) (hd : d ≠ 0) (f : S) :
    (V d f hd).constantCoeff = f.constantCoeff := constantCoeff_expand d hd f

lemma c23 : (23 : S) = 0 := by
  rw [show (23 : S) = C (23 : K) by exact (map_ofNat (C (R := K)) 23).symm]
  exact (congrArg (C (R := K)) (show (23 : K) = 0 by decide)).trans (map_zero C)

lemma coeff_v (d : ℕ) (hd : d ≠ 0) (f : S) (n : ℕ) :
    coeff n (V d f hd) = if d ∣ n then coeff (n / d) f else 0 :=
  PowerSeries.coeff_expand d hd f

def U (d : ℕ) (f : S) : S := PowerSeries.mk (fun n => coeff (d * n) f)

lemma coeff_U (d : ℕ) (f : S) (n : ℕ) : coeff n (U d f) = coeff (d * n) f :=
  coeff_mk _ _

lemma U_V (d : ℕ) (hd : d ≠ 0) (f : S) : U d (V d f hd) = f := by
  ext n
  simp [coeff_U]

lemma U_U (d e : ℕ) (f : S) : U d (U e f) = U (e * d) f := by
  ext n
  simp [coeff_U, Nat.mul_assoc]

lemma U_mul_V (d : ℕ) (hd : d ≠ 0) (f g : S) :
    U d (f * V d g hd) = U d f * g := by
  ext n
  simp only [coeff_U, coeff_mul]
  classical
  let t := (HasAntidiagonal.antidiagonal n).image (fun p : ℕ × ℕ => (d * p.1, d * p.2))
  have ht : t ⊆ HasAntidiagonal.antidiagonal (d * n) := by
    intro p hp
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
    simp only [HasAntidiagonal.mem_antidiagonal] at ha ⊢
    rw [← Nat.mul_add, ha]
  have hzero (p : ℕ × ℕ) (hp : p ∈ HasAntidiagonal.antidiagonal (d * n)) (hnp : p ∉ t) :
      coeff p.1 f * coeff p.2 (V d g hd) = 0 := by
    suffices ¬ d ∣ p.2 by simp [coeff_v, this]
    intro h
    obtain ⟨j, hj⟩ := h
    have hi : d ∣ p.1 := by
      apply (Nat.dvd_add_iff_left ⟨j, hj⟩).mpr
      rw [HasAntidiagonal.mem_antidiagonal.mp hp]
      exact dvd_mul_right d n
    obtain ⟨i, hi⟩ := hi
    apply hnp
    refine Finset.mem_image.mpr ⟨(i, j), HasAntidiagonal.mem_antidiagonal.mpr ?_,
      Prod.ext hi.symm hj.symm⟩
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd)
    rw [Nat.mul_add, ← hi, ← hj, HasAntidiagonal.mem_antidiagonal.mp hp]
  rw [← Finset.sum_subset ht hzero]
  unfold t
  rw [Finset.sum_image]
  · refine Finset.sum_congr rfl fun p _ => ?_
    simp
  · intro a _ b _ hh
    exact Prod.ext
      (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd) (congrArg Prod.fst hh))
      (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd) (congrArg Prod.snd hh))

def flip : S →+* S where
  toFun f := PowerSeries.mk (fun n => (-1 : K) ^ n * coeff n f)
  map_zero' := by ext n; simp
  map_one' := by ext n; by_cases hn : n = 0 <;> simp [coeff_one, hn]
  map_add' f g := by ext n; simp [mul_add]
  map_mul' f g := by
    ext n
    change coeff n (PowerSeries.mk (fun k => (-1 : K) ^ k * coeff k (f * g))) = _
    simp only [coeff_mk, coeff_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    rw [← HasAntidiagonal.mem_antidiagonal.mp hp, pow_add]
    ring

lemma coeff_flip (n : ℕ) (f : S) : coeff n (flip f) = (-1 : K) ^ n * coeff n f := by
  change coeff n (PowerSeries.mk (fun i => (-1 : K) ^ i * coeff i f)) = _
  rw [coeff_mk]

lemma flip_flip (f : S) : flip (flip f) = f := by
  ext n
  simp only [coeff_flip, ← mul_assoc, ← mul_pow]
  simp

lemma two_even (f : S) : 2 * V 2 (U 2 f) = f + flip f := by
  ext n
  simp only [map_add, coeff_flip]
  rw [show (2 : S) = C (2 : K) by exact (map_ofNat (C (R := K)) 2).symm, coeff_C_mul, coeff_v]
  by_cases hn : 2 ∣ n
  · obtain ⟨j, rfl⟩ := hn
    rw [if_pos (dvd_mul_right 2 j), Nat.mul_div_cancel_left _ (by decide), coeff_U, pow_mul]
    norm_num [two_mul]
  · have hodd : n = 2 * (n / 2) + 1 := by omega
    rw [if_neg hn, hodd, pow_add, pow_mul]
    simp

lemma V_mul (d e : ℕ) (hd : d ≠ 0) (he : e ≠ 0) (f : S) :
    V d (V e f he) hd = V (d * e) f (Nat.mul_ne_zero hd he) :=
  (PowerSeries.expand_mul d hd e he f).symm

lemma frob (f : S) : f ^ 23 = V 23 f := by
  have h := MvPowerSeries.map_frobenius_expand (R := K) (σ := Unit) 23 (by decide) (f := f)
  have hid : frobenius K 23 = RingHom.id K := by
    ext x
    change x ^ 23 = x
    exact ZMod.pow_card x
  rw [hid, MvPowerSeries.map_id] at h
  exact h.symm

open PowerSeries.WithPiTopology

lemma cont_U (d : ℕ) : Continuous (U d) := by
  exact continuous_pi fun i => by
    change Continuous (fun f : S => coeff (d * i ()) f)
    exact continuous_coeff K _

lemma cont_V (d : ℕ) (hd : d ≠ 0) : Continuous (V d · hd) := by
  refine continuous_pi fun i => ?_
  obtain ⟨n, rfl⟩ : ∃ n, Finsupp.single () n = i := ⟨i (), (Finsupp.unique_single i).symm⟩
  change Continuous (fun f : S => coeff n (V d f hd))
  by_cases h : d ∣ n
  · simp only [coeff_v, if_pos h]
    exact continuous_coeff K _
  · simp only [coeff_v, if_neg h]
    exact continuous_const

lemma cont_flip : Continuous (flip : S → S) := by
  refine continuous_pi fun i => ?_
  obtain ⟨n, rfl⟩ : ∃ n, Finsupp.single () n = i := ⟨i (), (Finsupp.unique_single i).symm⟩
  change Continuous (fun f : S => coeff n (flip f))
  simp only [coeff_flip]
  exact (continuous_of_discreteTopology (f := fun a : K => (-1 : K) ^ n * a)).comp
    (continuous_coeff K n)

def UAdd (d : ℕ) : S →+ S where
  toFun := U d
  map_zero' := by ext n; simp [coeff_U]
  map_add' a b := by ext n; simp [coeff_U]

lemma U_tsum {ι : Type*} {f : ι → S} (hf : Summable f) (d : ℕ) :
    U d (∑' a, f a) = ∑' a, U d (f a) :=
  hf.map_tsum (UAdd d) (cont_U d)

def mono (n : ℕ) (w : K := 1) : S := PowerSeries.monomial n w

lemma coeff_mono (n m : ℕ) (w : K) :
    coeff n (mono m w) = if n = m then w else 0 := by
  simp [mono, coeff_monomial]

lemma mono_mul (n m : ℕ) (w z : K) : mono n w * mono m z = mono (n + m) (w * z) := by
  simp only [mono, monomial_eq_C_mul_X_pow, map_mul, pow_add]
  ring

lemma U_mono (d n : ℕ) (hd : d ≠ 0) (w : K) :
    U d (mono n w) = if d ∣ n then mono (n / d) w else 0 := by
  ext j
  simp only [coeff_U, coeff_mono]
  by_cases h : d ∣ n
  · obtain ⟨a, rfl⟩ := h
    rw [if_pos (dvd_mul_right d a), Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd), coeff_mono]
    simp [hd]
  · rw [if_neg h, map_zero, if_neg]
    exact fun he => h ⟨j, he.symm⟩

lemma flip_mono (n : ℕ) (w : K) : flip (mono n w) = mono n ((-1) ^ n * w) := by
  ext j
  by_cases h : j = n <;> simp [h, coeff_flip, coeff_mono]

lemma summable_mono {ι : Type*} (n : ι → ℕ) (w : ι → K)
    (hf : ∀ a, Set.Finite {i | n i ≤ a}) : Summable (fun i => mono (n i) (w i)) := by
  rw [summable_iff_summable_coeff]
  intro a
  apply summable_of_hasFiniteSupport
  refine (hf a).subset ?_
  intro i hi
  have h : a = n i := by
    by_contra hn
    exact hi (by simp [coeff_mono, hn])
  simp [← h]

def sq (j : ℤ) : ℕ := j.natAbs ^ 2

lemma cast_sq (j : ℤ) : (sq j : ℤ) = j ^ 2 := by simp [sq]

lemma sq_mod2 (j : ℤ) : (sq j : ℤ) % 2 = j % 2 := by
  rw [cast_sq, pow_two, Int.mul_emod]
  have : j % 2 = 0 ∨ j % 2 = 1 := by omega
  rcases this with h | h <;> simp [h]

lemma abs_le_sq (j : ℤ) : j.natAbs ≤ sq j := by
  unfold sq
  cases Nat.eq_zero_or_pos j.natAbs with
  | inl h => simp [h]
  | inr h => nlinarith

lemma finite_sq_le (n : ℕ) : Set.Finite {j : ℤ | sq j ≤ n} := by
  refine (Set.finite_Icc (-(n : ℤ)) (n : ℤ)).subset ?_
  intro j hj
  have h := (abs_le_sq j).trans hj
  change -(n : ℤ) ≤ j ∧ j ≤ (n : ℤ)
  omega

def A : S := ∑' j : ℤ, mono (sq j)
def B : S := flip A

lemma summable_A : Summable (fun j : ℤ => mono (sq j)) :=
  summable_mono sq (fun _ => 1) finite_sq_le

lemma B_sum : B = ∑' j : ℤ, mono (sq j) ((-1) ^ sq j) := by
  rw [B, A, summable_A.map_tsum flip cont_flip]
  simp_rw [flip_mono, mul_one]

lemma summable_B : Summable (fun j : ℤ => mono (sq j) ((-1) ^ sq j)) :=
  summable_mono sq (fun _ => _) finite_sq_le

lemma coeff_theta (n : ℕ) (w : ℤ → K) :
    coeff n (∑' j : ℤ, mono (sq j) (w j)) = ∑' j : ℤ, if n = sq j then w j else 0 := by
  rw [(summable_mono sq w finite_sq_le).map_tsum _ (continuous_coeff K n)]
  simp_rw [coeff_mono]

lemma coeff_A_zero : coeff 0 A = 1 := by
  rw [A, coeff_theta, tsum_eq_single 0]
  · simp [sq]
  · intro j hj
    have hh : sq j ≠ 0 := by simpa [sq] using hj
    simp [hh.symm]

lemma const_A : A.constantCoeff = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_A_zero]

lemma const_B : B.constantCoeff = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, B, coeff_flip, coeff_A_zero]
  simp

lemma isUnit_B : IsUnit B := isUnit_iff_constantCoeff.mpr (by simp [const_B])

lemma negpow_mod2 (n : ℕ) : (-1 : K) ^ n = (-1 : K) ^ (n % 2) := by
  conv_lhs => rw [show n = 2 * (n / 2) + n % 2 by omega, pow_add, pow_mul]
  simp

lemma sign_congr {n m : ℕ} (h : n % 2 = m % 2) : (-1 : K) ^ n = (-1 : K) ^ m := by
  rw [negpow_mod2 n, negpow_mod2 m, h]

def evenInt : ℤ ≃ {j : ℤ // (2 : ℤ) ∣ j} where
  toFun k := ⟨2 * k, dvd_mul_right 2 k⟩
  invFun j := j.val / 2
  left_inv k := by simp
  right_inv j := by
    apply Subtype.ext
    exact Int.mul_ediv_cancel' j.property

def evenPairWeight (p : ℤ × ℤ) : ℕ := sq p.1 + sq p.2

lemma finite_pair_le (n : ℕ) : Set.Finite {p : ℤ × ℤ | evenPairWeight p ≤ n} := by
  refine ((finite_sq_le n).prod (finite_sq_le n)).subset ?_
  intro p hp
  change sq p.1 ≤ n ∧ sq p.2 ≤ n
  change sq p.1 + sq p.2 ≤ n at hp
  omega

lemma pair_summable (w : ℤ × ℤ → K) :
    Summable (fun p => mono (evenPairWeight p) (w p)) :=
  summable_mono evenPairWeight w finite_pair_le

lemma U_monos_even {α : Type*} (w : α → ℕ) (s : α → K)
    (hs : Summable (fun j => mono (w j) (s j))) :
    U 2 (∑' j, mono (w j) (s j)) =
      ∑' j : {j // 2 ∣ w j}, mono (w j.val / 2) (s j.val) := by
  rw [U_tsum hs]
  simp_rw [U_mono 2 _ (by decide)]
  trans (∑' j, Set.indicator {j | 2 ∣ w j} (fun j => mono (w j / 2) (s j)) j)
  · refine tsum_congr fun j => ?_
    by_cases h : 2 ∣ w j <;> simp [Set.indicator, h]
  · exact (_root_.tsum_subtype {j | 2 ∣ w j} (fun j => mono (w j / 2) (s j))).symm

lemma square_even_iff (j : ℤ) : 2 ∣ sq j ↔ (2 : ℤ) ∣ j := by
  rw [Nat.dvd_iff_mod_eq_zero, Int.dvd_iff_emod_eq_zero]
  have h := sq_mod2 j
  omega

lemma U_A : U 2 A = V 2 A := by
  rw [A, U_monos_even sq (fun _ => 1) summable_A]
  let e : ℤ ≃ {j : ℤ // 2 ∣ sq j} := evenInt.trans (Equiv.subtypeEquiv (Equiv.refl ℤ)
    (fun j => (square_even_iff j).symm))
  rw [← e.tsum_eq]
  have he : V 2 (∑' j : ℤ, mono (sq j)) = ∑' j : ℤ, V 2 (mono (sq j)) :=
    summable_A.map_tsum (expand 2 (by decide)) (cont_V 2 (by decide))
  rw [he]
  refine tsum_congr fun j => ?_
  have hj : sq (2 * j) = 4 * sq j := by
    exact_mod_cast (show (sq (2 * j) : ℤ) = (4 : ℤ) * (sq j : ℤ) by simp only [cast_sq]; ring)
  change mono (sq (2 * j) / 2) = V 2 (mono (sq j))
  simp [hj, mono, show 4 * sq j / 2 = 2 * sq j by omega]

def rot : (ℤ × ℤ) ≃ {p : ℤ × ℤ // 2 ∣ evenPairWeight p} where
  toFun p := ⟨(p.1 + p.2, p.1 - p.2), by
    have hn : (evenPairWeight (p.1 + p.2, p.1 - p.2) : ℤ) =
        2 * (evenPairWeight p : ℤ) := by
      simp only [evenPairWeight, Nat.cast_add, cast_sq]
      ring
    exact ⟨evenPairWeight p, by exact_mod_cast hn⟩⟩
  invFun p := ((p.val.1 + p.val.2) / 2, (p.val.1 - p.val.2) / 2)
  left_inv p := by apply Prod.ext <;> dsimp <;> omega
  right_inv p := by
    have hh := p.prop
    have h₁ := sq_mod2 p.val.1
    have h₂ := sq_mod2 p.val.2
    rw [evenPairWeight, Nat.dvd_iff_mod_eq_zero] at hh
    apply Subtype.ext
    apply Prod.ext <;> dsimp <;> omega

lemma rot_weight (p : ℤ × ℤ) : evenPairWeight (rot p).val / 2 = evenPairWeight p := by
  have hn : (evenPairWeight (rot p).val : ℤ) = 2 * (evenPairWeight p : ℤ) := by
    change ((sq (p.1 + p.2) + sq (p.1 - p.2) : ℕ) : ℤ) = _
    simp only [evenPairWeight, Nat.cast_add, cast_sq]
    ring
  omega

lemma A_mul_A : A * A = ∑' p : ℤ × ℤ, mono (evenPairWeight p) := by
  unfold A
  rw [Summable.tsum_mul_tsum summable_A summable_A]
  · simp [mono_mul, evenPairWeight]
  · simpa [mono_mul, evenPairWeight] using pair_summable (fun _ => 1)

lemma A_mul_B : A * B = ∑' p : ℤ × ℤ, mono (evenPairWeight p) ((-1) ^ sq p.2) := by
  rw [B_sum]
  unfold A
  rw [Summable.tsum_mul_tsum summable_A summable_B]
  · simp [mono_mul, evenPairWeight]
  · simpa [mono_mul, evenPairWeight] using pair_summable (fun p => (-1) ^ sq p.2)

lemma B_mul_B : B * B = ∑' p : ℤ × ℤ, mono (evenPairWeight p) ((-1) ^ evenPairWeight p) := by
  rw [B_sum, Summable.tsum_mul_tsum summable_B summable_B]
  · simp [mono_mul, evenPairWeight, pow_add]
  · simpa [mono_mul, evenPairWeight, pow_add] using pair_summable (fun p => (-1) ^ evenPairWeight p)

lemma U_AA : U 2 (A * A) = A * A := by
  rw [A_mul_A, U_monos_even _ _ (pair_summable (fun _ => 1)), ← rot.tsum_eq]
  simp only [rot_weight]

lemma U_AB : U 2 (A * B) = B * B := by
  rw [A_mul_B, U_monos_even _ _ (pair_summable (fun p => (-1) ^ sq p.2)), ← rot.tsum_eq, B_mul_B]
  refine tsum_congr fun p => ?_
  rw [rot_weight]
  apply congrArg (fun a => mono (evenPairWeight p) a)
  apply sign_congr
  change sq (p.1 - p.2) % 2 = evenPairWeight p % 2
  have h₁ := sq_mod2 p.1
  have h₂ := sq_mod2 p.2
  have h₃ := sq_mod2 (p.1 - p.2)
  unfold evenPairWeight
  omega

lemma two_cancel {a b : S} (h : 2 * a = 2 * b) : a = b := by
  have hh : (2 : S) ≠ 0 := by
    intro hz
    have := congrArg (constantCoeff (R := K)) hz
    simp only [map_ofNat, map_zero] at this
    exact (by decide : (2 : K) ≠ 0) this
  exact mul_left_cancel₀ hh h

lemma theta_add : A + B = 2 * V 4 A := by
  calc
    A + B = 2 * V 2 (U 2 A) := (two_even A).symm
    _ = 2 * V 4 A := by rw [U_A, V_mul]

lemma dup_add : A ^ 2 + B ^ 2 = 2 * (V 2 A) ^ 2 := by
  have h := (two_even (A * A)).symm
  simpa [B, pow_two, U_AA] using h

lemma dup_mul : A * B = (V 2 B) ^ 2 := by
  have h := two_even (A * B)
  rw [map_mul, show flip A = B from rfl, show flip B = A from flip_flip A,
    mul_comm B A, ← two_mul, U_AB, ← pow_two] at h
  simp only [V, map_pow] at h
  exact two_cancel h.symm

lemma odd_sq2 : (A - V 4 A) ^ 2 = 2 * V 2 (V 4 A) * (V 2 A - V 2 (V 4 A)) := by
  have hB : B = 2 * V 4 A - A := by linear_combination theta_add
  have hb2 := congrArg (expand (R := K) 2 (by decide)) theta_add
  simp only [map_add, map_mul, map_ofNat] at hb2
  change V 2 A + V 2 B = 2 * V 2 (V 4 A) at hb2
  have hB2 : V 2 B = 2 * V 2 (V 4 A) - V 2 A := by linear_combination hb2
  have h3 := dup_add
  have h4 := dup_mul
  rw [hB] at h3
  rw [hB2, hB] at h4
  apply two_cancel
  apply two_cancel
  linear_combination h3 - 2 * h4

lemma fix_expand2 (f : S) (h : f = V 2 f) : f = C f.constantCoeff := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [coeff_zero_eq_constantCoeff]
    · have hc := congrArg (coeff n) h
      rw [coeff_v] at hc
      rw [coeff_C, if_neg hn.ne']
      by_cases hd : 2 ∣ n
      · rw [hc, if_pos hd, ih (n / 2) (by omega), coeff_C]
        have hh : n / 2 ≠ 0 := by
          obtain ⟨i, hi⟩ := hd
          omega
        simp [hh]
      · simpa [hd] using hc

abbrev OddPair := Finset ℕ × Finset ℕ

def popOdd (s : Finset ℕ) : Finset ℕ :=
  s.preimage Nat.succ Nat.succ_injective.injOn

def pushOdd (addZero : Bool) (s : Finset ℕ) : Finset ℕ :=
  if addZero then insert 0 (s.map ⟨Nat.succ, Nat.succ_injective⟩)
  else s.map ⟨Nat.succ, Nat.succ_injective⟩

lemma mem_popOdd (s : Finset ℕ) (x : ℕ) :
    x ∈ popOdd s ↔ x + 1 ∈ s := by
  simp [popOdd, Nat.succ_eq_add_one]

lemma mem_pushOdd_zero (b : Bool) (s : Finset ℕ) :
    0 ∈ pushOdd b s ↔ b = true := by
  cases b <;> simp [pushOdd, Finset.mem_map]

lemma mem_pushOdd_succ (b : Bool) (s : Finset ℕ) (x : ℕ) :
    x + 1 ∈ pushOdd b s ↔ x ∈ s := by
  cases b <;> simp [pushOdd]

lemma pop_pushOdd (b : Bool) (s : Finset ℕ) : popOdd (pushOdd b s) = s := by
  ext x
  simp [mem_popOdd, mem_pushOdd_succ]

lemma push_popOdd (s : Finset ℕ) : pushOdd (decide (0 ∈ s)) (popOdd s) = s := by
  ext x
  cases x <;> simp [mem_pushOdd_zero, mem_pushOdd_succ, mem_popOdd]

def oddShift : OddPair ≃ OddPair where
  toFun p := (pushOdd (decide (0 ∉ p.2)) p.1, popOdd p.2)
  invFun p := (popOdd p.1, pushOdd (decide (0 ∉ p.1)) p.2)
  left_inv := by
    rintro ⟨u, v⟩
    have h := push_popOdd v
    by_cases hz : 0 ∈ v <;>
      simpa [hz, pop_pushOdd, mem_pushOdd_zero] using congrArg (fun s => (u, s)) h
  right_inv := by
    rintro ⟨u, v⟩
    have h := push_popOdd u
    by_cases hz : 0 ∈ u <;>
      simpa [hz, pop_pushOdd, mem_pushOdd_zero] using congrArg (fun s => (s, v)) h

def oddWeight (s : Finset ℕ) : ℕ := ∑ i ∈ s, (2 * i + 1)
def energy (p : OddPair) : ℕ := oddWeight p.1 + oddWeight p.2
def charge (p : OddPair) : ℤ := (p.1.card : ℤ) - p.2.card

lemma card_pushOdd (b : Bool) (s : Finset ℕ) :
    (pushOdd b s).card = s.card + (if b then 1 else 0) := by
  cases b <;> simp [pushOdd, Finset.card_insert_of_notMem, Finset.mem_map]

lemma weight_pushOdd (b : Bool) (s : Finset ℕ) :
    oddWeight (pushOdd b s) = oddWeight s + 2 * s.card + (if b then 1 else 0) := by
  have hmap : ∑ i ∈ s.map ⟨Nat.succ, Nat.succ_injective⟩, (2 * i + 1) =
      oddWeight s + 2 * s.card := by
    rw [Finset.sum_map, oddWeight]
    simp only [Function.Embedding.coeFn_mk]
    rw [show (fun i : ℕ => 2 * i.succ + 1) = fun i => (2 * i + 1) + 2 by ext i; omega,
      Finset.sum_add_distrib]
    simp [Nat.mul_comm]
  cases b
  · simpa [pushOdd, oddWeight] using hmap
  · have hh : (0 : ℕ) ∉ s.map ⟨Nat.succ, Nat.succ_injective⟩ := by simp [Finset.mem_map]
    simp [pushOdd, oddWeight, Finset.sum_insert hh, hmap, Nat.add_comm 1]

lemma shift_charge (p : OddPair) : charge (oddShift p) = charge p + 1 := by
  rcases p with ⟨u, v⟩
  have h := congrArg Finset.card (push_popOdd v)
  rw [card_pushOdd] at h
  change ((pushOdd (decide (0 ∉ v)) u).card : ℤ) - (popOdd v).card =
    (u.card : ℤ) - v.card + 1
  rw [card_pushOdd]
  by_cases hz : 0 ∈ v <;> simp [hz] at h ⊢ <;> omega

lemma shift_energy (p : OddPair) :
    (energy (oddShift p) : ℤ) = energy p + 2 * charge p + 1 := by
  rcases p with ⟨u, v⟩
  have hc := congrArg Finset.card (push_popOdd v)
  have hw := congrArg oddWeight (push_popOdd v)
  rw [card_pushOdd] at hc
  rw [weight_pushOdd] at hw
  change (↑(oddWeight (pushOdd (decide (0 ∉ v)) u) + oddWeight (popOdd v)) : ℤ) =
    ↑(oddWeight u + oddWeight v) + 2 * ((u.card : ℤ) - v.card) + 1
  rw [weight_pushOdd]
  by_cases hz : 0 ∈ v <;> simp [hz] at hc hw ⊢ <;> omega

lemma finite_oddWeight_le (n : ℕ) : Set.Finite {s : Finset ℕ | oddWeight s ≤ n} := by
  refine ((range (n + 1)).powerset.finite_toSet).subset ?_
  intro s hs
  rw [Finset.mem_coe, Finset.mem_powerset]
  intro i hi
  have hz : 2 * i + 1 ≤ oddWeight s :=
    Finset.single_le_sum (f := fun j : ℕ => 2 * j + 1) (fun j _ => Nat.zero_le _) hi
  simp only [Set.mem_ofPred_eq] at hs
  rw [mem_range]
  omega

lemma finite_energy_le (n : ℕ) : Set.Finite {p : OddPair | energy p ≤ n} := by
  refine ((finite_oddWeight_le n).prod (finite_oddWeight_le n)).subset ?_
  intro p hp
  change oddWeight p.1 ≤ n ∧ oddWeight p.2 ≤ n
  change oddWeight p.1 + oddWeight p.2 ≤ n at hp
  omega

lemma mono_one (n : ℕ) : mono n = q ^ n := by
  simp [mono, monomial_eq_C_mul_X_pow]

lemma energy_summable : Summable (fun p : OddPair => q ^ energy p) := by
  simpa only [mono_one] using summable_mono energy (fun _ => 1) finite_energy_le

def chargeSeries (j : ℤ) : S := ∑' p : {p : OddPair // charge p = j}, q ^ energy p.val

lemma charge_summable (j : ℤ) :
    Summable (fun p : {p : OddPair // charge p = j} => q ^ energy p.val) := by
  simp_rw [← mono_one]
  apply summable_mono
  intro n
  exact (finite_energy_le n).preimage Subtype.val_injective.injOn

lemma charge_rec (n : ℕ) : chargeSeries (↑(n + 1)) = q ^ (2 * n + 1) * chargeSeries n := by
  have hshift (p : OddPair) : charge p = (n : ℤ) ↔ charge (oddShift p) = (↑(n + 1) : ℤ) := by
    rw [shift_charge]
    omega
  let e : {p : OddPair // charge p = (n : ℤ)} ≃ {p : OddPair // charge p = (↑(n + 1) : ℤ)} :=
    Equiv.subtypeEquiv oddShift hshift
  conv_lhs => rw [chargeSeries, ← e.tsum_eq]
  rw [chargeSeries, ← (charge_summable n).tsum_mul_left]
  refine tsum_congr fun p => ?_
  have hp := p.prop
  have h := shift_energy p.val
  change q ^ energy (oddShift p.val) = q ^ (2 * n + 1) * q ^ energy p.val
  rw [← pow_add]
  congr 1
  omega

lemma charge_neg (j : ℤ) : chargeSeries (-j) = chargeSeries j := by
  let e : {p : OddPair // charge p = j} ≃ {p : OddPair // charge p = -j} :=
    Equiv.subtypeEquiv (Equiv.prodComm _ _) (fun p => by
      change charge p = j ↔ (p.2.card : ℤ) - p.1.card = -j
      unfold charge
      omega)
  conv_lhs => rw [chargeSeries, ← e.tsum_eq]
  unfold chargeSeries
  refine tsum_congr fun p => ?_
  change q ^ (oddWeight p.val.2 + oddWeight p.val.1) = _
  rw [Nat.add_comm]
  rfl

lemma charge_closed (j : ℤ) : chargeSeries j = q ^ sq j * chargeSeries 0 := by
  have h (n : ℕ) : chargeSeries n = q ^ (n ^ 2) * chargeSeries 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [charge_rec, ih, ← mul_assoc, ← pow_add]
      congr 2
      ring
  by_cases hj : 0 ≤ j
  · lift j to ℕ using hj
    simpa [sq] using h j
  · have hj' : 0 ≤ -j := by omega
    have hh : (-j : ℤ) = j.natAbs := by
      rw [← Int.natAbs_neg j, Int.natAbs_of_nonneg hj']
    rw [← charge_neg j, hh, h]
    rfl

lemma even_energy_at_zero (p : {p : OddPair // charge p = 0}) : 2 ∣ energy p.val := by
  have h (s : Finset ℕ) : oddWeight s = 2 * (∑ i ∈ s, i) + s.card := by
    simp [oddWeight, Finset.sum_add_distrib, Finset.mul_sum]
  have hp := p.prop
  unfold charge at hp
  obtain ⟨p, hp⟩ := p
  rw [energy, h, h, Nat.dvd_iff_mod_eq_zero]
  omega

lemma charge_zero_even : flip (chargeSeries 0) = chargeSeries 0 := by
  rw [chargeSeries, (charge_summable 0).map_tsum flip cont_flip]
  refine tsum_congr fun p => ?_
  have hp := even_energy_at_zero p
  obtain ⟨m, hm⟩ := hp
  rw [← mono_one, flip_mono, hm, pow_mul]
  norm_num

lemma energy_eq_zero (p : OddPair) : energy p = 0 ↔ p = (∅, ∅) := by
  have hw (s : Finset ℕ) (hs : oddWeight s = 0) : s = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    have h : 2 * i + 1 ≤ oddWeight s :=
      Finset.single_le_sum (f := fun j : ℕ => 2 * j + 1) (fun _ _ => Nat.zero_le _) hi
    omega
  constructor
  · intro h
    exact Prod.ext (hw _ (by simpa [energy] using (Nat.add_eq_zero_iff.mp h).1))
      (hw _ ((Nat.add_eq_zero_iff.mp h).2))
  · rintro rfl
    simp [energy, oddWeight]

lemma charge_zero_const : (chargeSeries 0).constantCoeff = 1 := by
  let p : {p : OddPair // charge p = 0} := ⟨(∅, ∅), by simp [charge]⟩
  rw [← coeff_zero_eq_constantCoeff_apply, chargeSeries,
    (charge_summable 0).map_tsum _ (continuous_coeff K 0)]
  rw [tsum_eq_single p]
  · simp [p, energy, oddWeight]
  · intro j hj
    have h : energy j.val ≠ 0 := fun h => hj (Subtype.ext ((energy_eq_zero _).mp h))
    simp [coeff_X_pow, h.symm]

lemma sum_energy : (∑' p : OddPair, q ^ energy p) = A * chargeSeries 0 := by
  let e := Equiv.sigmaFiberEquiv charge
  rw [← e.tsum_eq]
  have hs : Summable (fun p : (j : ℤ) × {p : OddPair // charge p = j} => q ^ energy (e p)) := by
    simp_rw [← mono_one]
    apply summable_mono
    intro n
    exact (finite_energy_le n).preimage e.injective.injOn
  have he : (∑' p : (j : ℤ) × {p : OddPair // charge p = j}, q ^ energy (e p)) =
      ∑' j : ℤ, chargeSeries j :=
    Summable.tsum_sigma'
      (f := fun p : (j : ℤ) × {p : OddPair // charge p = j} => q ^ energy p.2.val)
      charge_summable hs
  rw [he, show (∑' j : ℤ, chargeSeries j) = (∑' j : ℤ, q ^ sq j * chargeSeries 0) from
    tsum_congr charge_closed]
  have ha : Summable (fun j : ℤ => q ^ sq j) := by simpa only [mono_one] using summable_A
  simpa only [A, mono_one] using ha.tsum_mul_right (chargeSeries 0)

open Filter Topology

def pfactor (a : K) (d e i : ℕ) : S := 1 + mono (d * i + e) a
def pprod (a : K) (d e : ℕ) : S := ∏' i : ℕ, pfactor a d e i

lemma prod_terms_summable (a : K) (d e : ℕ) (hd : 0 < d) :
    Summable (fun s : Finset ℕ => ∏ i ∈ s, mono (d * i + e) a) := by
  apply WithPiTopology.summable_prod_of_tendsto_order_atTop_nhds_top
  refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun n =>
    Filter.eventually_atTop.mpr ⟨n + 1, fun i hi => ?_⟩
  have h : (↑(d * i + e) : ℕ∞) ≤ (mono (d * i + e) a).order := by
    rw [mono, monomial_eq_C_mul_X_pow]
    have := le_order_mul (C a) (q ^ (d * i + e))
    rw [order_X_pow] at this
    exact le_add_self.trans this
  refine lt_of_lt_of_le ?_ h
  exact_mod_cast (show n < d * i + e by
    have := Nat.le_mul_of_pos_left i hd
    omega)

lemma pprod_has (a : K) (d e : ℕ) (hd : 0 < d) :
    HasProd (pfactor a d e) (pprod a d e) :=
  (multipliable_one_add_of_summable_prod (prod_terms_summable a d e hd)).hasProd

lemma pprod_const (a : K) (d e : ℕ) (hd : 0 < d) (he : 0 < e) :
    (pprod a d e).constantCoeff = 1 := by
  unfold pprod
  rw [(pprod_has a d e hd).multipliable.map_tprod (constantCoeff (R := K))
    (continuous_constantCoeff K)]
  have hh (i : ℕ) : (pfactor a d e i).constantCoeff = 1 := by
    have hp : 0 ≠ d * i + e := by omega
    rw [pfactor, map_add, map_one, ← coeff_zero_eq_constantCoeff_apply, coeff_mono, if_neg hp, add_zero]
  simp [hh]

lemma pprod_V (a : K) (d e k : ℕ) (hd : 0 < d) (hk : k ≠ 0) :
    V k (pprod a d e) hk = pprod a (k * d) (k * e) := by
  unfold pprod V
  rw [(pprod_has a d e hd).multipliable.map_tprod (expand k hk) (cont_V k hk)]
  refine tprod_congr fun i => ?_
  simp [pfactor, mono, Nat.mul_add, Nat.mul_assoc]

lemma flip_V2 (f : S) : flip (V 2 f) = V 2 f := by
  ext n
  simp only [coeff_flip, coeff_v]
  by_cases h : 2 ∣ n
  · obtain ⟨j, rfl⟩ := h
    simp [pow_mul]
  · simp [h]

lemma odd_prod_flip : flip (pprod 1 2 1) = pprod (-1) 2 1 := by
  unfold pprod
  rw [(pprod_has 1 2 1 (by decide)).multipliable.map_tprod flip cont_flip]
  refine tprod_congr fun i => ?_
  simp [pfactor, flip_mono, pow_add, pow_mul]

lemma pprod_pm (d e : ℕ) (hd : 0 < d) :
    pprod 1 d e * pprod (-1) d e = V 2 (pprod (-1) d e) := by
  rw [pprod_V (-1) d e 2 hd (by decide)]
  symm
  apply HasProd.tprod_eq
  refine ((pprod_has 1 d e hd).mul (pprod_has (-1) d e hd)).congr_fun ?_
  intro i
  have hneg : mono (d * i + e) (-1) = -q ^ (d * i + e) := by
    simp [mono, monomial_eq_C_mul_X_pow]
  have hneg' : mono ((2 * d) * i + 2 * e) (-1) = -q ^ ((2 * d) * i + 2 * e) := by
    simp [mono, monomial_eq_C_mul_X_pow]
  rw [pfactor, pfactor, pfactor, mono_one, hneg, hneg',
    show 2 * d * i + 2 * e = (d * i + e) + (d * i + e) by ring, pow_add]
  ring

lemma pprod_split :
    pprod (-1) 1 1 = pprod (-1) 2 1 * V 2 (pprod (-1) 1 1) := by
  rw [pprod_V (-1) 1 1 2 (by decide) (by decide)]
  apply HasProd.tprod_eq
  have h₁ : HasProd (fun k : ℕ => pfactor (-1) 1 1 (2 * k)) (pprod (-1) 2 1) :=
    (pprod_has (-1) 2 1 (by decide)).congr_fun (fun i => by simp [pfactor])
  have h₂ : HasProd (fun k : ℕ => pfactor (-1) 1 1 (2 * k + 1)) (pprod (-1) (2 * 1) (2 * 1)) :=
    (pprod_has (-1) 2 2 (by decide)).congr_fun (fun i => by simp [pfactor, Nat.add_assoc])
  exact h₁.even_mul_odd h₂

lemma odd_plus_sq :
    pprod 1 2 1 ^ 2 = ∑' p : OddPair, q ^ energy p := by
  have hs : Summable (fun s : Finset ℕ => ∏ i ∈ s, mono (2 * i + 1)) :=
    prod_terms_summable 1 2 1 (by decide)
  have hterm (s : Finset ℕ) : (∏ i ∈ s, mono (2 * i + 1)) = q ^ oddWeight s := by
    simp [mono_one, oddWeight, Finset.prod_pow_eq_pow_sum]
  rw [pow_two, pprod, show pfactor 1 2 1 = (fun i => 1 + mono (2 * i + 1)) from rfl,
    tprod_one_add hs, Summable.tsum_mul_tsum hs hs]
  · refine tsum_congr fun p => ?_
    rw [hterm, hterm, energy, pow_add]
  · simpa only [hterm, ← pow_add, energy] using energy_summable

abbrev evProd : S := V 2 (pprod (-1) 1 1)
def plusProd : S := evProd * pprod 1 2 1 ^ 2
def minusProd : S := evProd * pprod (-1) 2 1 ^ 2

lemma prod_dup : plusProd * minusProd = (V 2 minusProd) ^ 2 := by
  have h₁ := pprod_pm 2 1 (by decide)
  have h₂ := congrArg (expand (R := K) 2 (by decide)) pprod_split
  change evProd = V 2 (pprod (-1) 2 1 * evProd) at h₂
  rw [V_prod] at h₂
  unfold plusProd minusProd
  simp only [V_prod, V_pow]
  calc
    _ = evProd ^ 2 * (pprod 1 2 1 * pprod (-1) 2 1) ^ 2 := by ring
    _ = (V 2 (pprod (-1) 2 1) * V 2 evProd) ^ 2 * (V 2 (pprod (-1) 2 1)) ^ 2 := by
      rw [h₁]
      conv_lhs => rw [h₂]
    _ = _ := by ring

lemma gauss_mod : minusProd = B := by
  let t := evProd * chargeSeries 0
  have h₁ : plusProd = A * t := by
    rw [plusProd, odd_plus_sq, sum_energy]
    unfold t
    ring
  have h₂ : minusProd = B * t := by
    have h := congrArg flip h₁
    simpa only [plusProd, minusProd, map_mul, map_pow, flip_V2, odd_prod_flip, B, t,
      charge_zero_even] using h
  have ht : t.constantCoeff = 1 := by
    simp [t, charge_zero_const, pprod_const (-1) 1 1 (by decide) (by decide)]
  have h := prod_dup
  rw [h₁, h₂, V_prod, mul_mul_mul_comm, dup_mul] at h
  have hfix : t ^ 2 = V 2 (t ^ 2) := by
    rw [V_pow]
    have hn : (V 2 B) ^ 2 ≠ 0 := by
      apply pow_ne_zero
      exact (PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [const_B])).ne_zero
    apply mul_left_cancel₀ hn
    rw [pow_two t]
    simpa only [mul_pow] using h
  have hs : t ^ 2 = 1 := by simpa [ht] using fix_expand2 _ hfix
  have ht1 : t = 1 := by
    have he : (t - 1) * (t + 1) = 0 := by linear_combination hs
    have hn : t + 1 ≠ 0 := by
      intro hzero
      have hh := congrArg (constantCoeff (R := K)) hzero
      simp only [map_add, map_one, map_zero, ht] at hh
      exact (by decide : (1 : K) + 1 ≠ 0) hh
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hn)
  simp [h₂, ht1]

def overG : S := Nat.Partition.genFun (fun _ _ => (2 : K))

lemma coeff_overG (n : ℕ) :
    coeff n overG = (OMA.S_arxiv_2603_08510.overpartitionCount n : K) := by
  simp [overG, OMA.S_arxiv_2603_08510.overpartitionCount, Finsupp.prod,
    Multiset.toFinsupp_support]

def localOver (i : ℕ) : S := 1 + ∑' j : ℕ, (2 : K) • q ^ ((i + 1) * (j + 1))

lemma localOver_mul (i : ℕ) : localOver i * pfactor (-1) 1 1 i = pfactor 1 1 1 i := by
  let f : S := q ^ (i + 1)
  have hc : f.constantCoeff = 0 := by
    simp [f, ← coeff_zero_eq_constantCoeff_apply, coeff_X_pow]
  have hs := WithPiTopology.summable_pow_of_constantCoeff_eq_zero hc
  have hg := WithPiTopology.one_sub_mul_tsum_pow_of_constantCoeff_eq_zero hc
  rw [hs.tsum_eq_zero_add, pow_zero] at hg
  have hf (j : ℕ) : q ^ ((i + 1) * (j + 1)) = f ^ (j + 1) := by rw [pow_mul]
  have hsm : ∑' j : ℕ, (2 : K) • q ^ ((i + 1) * (j + 1)) = 2 * ∑' j : ℕ, f ^ (j + 1) := by
    simp_rw [hf, Algebra.smul_def, map_ofNat]
    have hs' : Summable (fun j : ℕ => f ^ (j + 1)) := by
      simpa only [one_smul, hf] using
        (Nat.Partition.summable_genFun_term (R := K) (fun _ _ => (1 : K)) i)
    exact hs'.tsum_mul_left (2 : S)
  unfold localOver pfactor
  rw [hsm]
  simp only [one_mul, mono, monomial_eq_C_mul_X_pow, map_neg, map_one, one_mul]
  change (1 + 2 * ∑' j : ℕ, f ^ (j + 1)) * (1 + -f) = 1 + f
  linear_combination 2 * hg

lemma overG_mul_B : overG * B = 1 := by
  have hov : HasProd localOver overG := Nat.Partition.hasProd_genFun (fun _ _ => (2 : K))
  have hp := (hov.mul (pprod_has (-1) 1 1 (by decide))).congr_fun (fun i => (localOver_mul i).symm)
  have hprod : overG * pprod (-1) 1 1 = pprod 1 1 1 := hp.tprod_eq.symm
  have he : overG * (pprod (-1) 1 1) ^ 2 = evProd := by
    rw [pow_two, ← mul_assoc, hprod]
    exact pprod_pm 1 1 (by decide)
  have hn : evProd ≠ 0 := (PowerSeries.isUnit_iff_constantCoeff.mpr (by
    simp [pprod_const (-1) 1 1 (by decide) (by decide)])).ne_zero
  apply mul_left_cancel₀ hn
  rw [mul_one, ← gauss_mod, minusProd]
  calc
    _ = overG * (pprod (-1) 2 1 * evProd) ^ 2 := by ring
    _ = _ := by rw [← pprod_split, he]

lemma B_mul_U23_overG : B * U 23 overG = U 23 (B ^ 22) := by
  have h1 : overG * B ^ 23 = B ^ 22 := by
    calc overG * B ^ 23 = (overG * B) * B ^ 22 := by ring
      _ = B ^ 22 := by rw [overG_mul_B, one_mul]
  rw [frob B] at h1
  have h2 := congrArg (U 23) h1
  rw [U_mul_V 23 (by decide) overG B, mul_comm] at h2
  exact h2

/-! ### Support on residue classes modulo eight -/

def SupportedMod (m r : ℕ) (f : S) : Prop :=
  ∀ n : ℕ, n % m ≠ r → coeff n f = 0

lemma supportedMod_zero (m r : ℕ) : SupportedMod m r (0 : S) := by
  intro n _; simp

lemma supportedMod_one (m : ℕ) (_hm : 0 < m) : SupportedMod m 0 (1 : S) := by
  intro n hn
  have hn0 : n ≠ 0 := by intro h; subst h; exact hn (by simp)
  simp [coeff_one, hn0]

lemma supportedMod_add {m r : ℕ} {f g : S}
    (hf : SupportedMod m r f) (hg : SupportedMod m r g) : SupportedMod m r (f + g) := by
  intro n hn; simp [hf n hn, hg n hn]

lemma supportedMod_sub {m r : ℕ} {f g : S}
    (hf : SupportedMod m r f) (hg : SupportedMod m r g) : SupportedMod m r (f - g) := by
  intro n hn; simp [hf n hn, hg n hn]

lemma supportedMod_smul {m r : ℕ} {f : S} (c : K)
    (hf : SupportedMod m r f) : SupportedMod m r (C c * f) := by
  intro n hn; simp [coeff_C_mul, hf n hn]

lemma supportedMod_mul {m r1 r2 : ℕ} (_hm : 0 < m) {f g : S}
    (hf : SupportedMod m r1 f) (hg : SupportedMod m r2 g) :
    SupportedMod m ((r1 + r2) % m) (f * g) := by
  intro n hn
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hadd := HasAntidiagonal.mem_antidiagonal.mp hp
  by_cases h1 : p.1 % m = r1
  · by_cases h2 : p.2 % m = r2
    · exfalso; apply hn; rw [← hadd, Nat.add_mod, h1, h2]
    · simp [hg p.2 h2]
  · simp [hf p.1 h1]

lemma supportedMod_of_dvd {m1 m2 r : ℕ} (hd : m1 ∣ m2) {f : S}
    (hf : SupportedMod m2 r f) : SupportedMod m1 (r % m1) f := by
  intro n hn
  apply hf n
  intro h
  apply hn
  obtain ⟨k, rfl⟩ := hd
  rw [← h, Nat.mod_mul_right_mod]

lemma supportedMod_pow_zero {m : ℕ} (hm : 0 < m) {f : S}
    (hf : SupportedMod m 0 f) (k : ℕ) : SupportedMod m 0 (f ^ k) := by
  induction k with
  | zero => exact supportedMod_one m hm
  | succ k ih =>
    rw [pow_succ]
    simpa using supportedMod_mul hm ih hf

lemma supportedMod_V4_A : SupportedMod 4 0 (V 4 A) := by
  intro n hn
  rw [coeff_v]
  split_ifs with h
  · exfalso; apply hn; omega
  · rfl

lemma supportedMod_V16_A : SupportedMod 8 0 (V 16 A) := by
  intro n hn
  rw [coeff_v]
  split_ifs with h
  · exfalso; apply hn; omega
  · rfl

lemma sq_odd_mod8 (j : ℤ) (hj : ¬ (2 : ℤ) ∣ j) : sq j % 8 = 1 := by
  have h1 : (j ^ 2) % 8 = 1 := by
    have : j % 8 = 1 ∨ j % 8 = 3 ∨ j % 8 = 5 ∨ j % 8 = 7 := by omega
    rcases this with h | h | h | h <;> { rw [pow_two, Int.mul_emod, h]; norm_num }
  have h2 := cast_sq j
  omega

lemma coeff_V4_A (n : ℕ) :
    coeff n (V 4 A) = if 4 ∣ n then ∑' j : ℤ, if n = 4 * sq j then (1 : K) else 0 else 0 := by
  rw [coeff_v]
  split_ifs with h
  · rw [A, coeff_theta]
    refine tsum_congr fun j => ?_
    by_cases he : n / 4 = sq j
    · rw [if_pos he, if_pos (by obtain ⟨k, rfl⟩ := h; simp_all)]
    · rw [if_neg he, if_neg (by intro he2; apply he; omega)]
  · rfl

lemma tsum_even_of_zero {f : ℤ → K} (hodd : ∀ j : ℤ, ¬ (2 : ℤ) ∣ j → f j = 0) :
    (∑' j : ℤ, f j) = ∑' k : ℤ, f (2 * k) := by
  have h1 : (∑' j : ℤ, f j) = ∑' j : ℤ, Set.indicator {j : ℤ | (2 : ℤ) ∣ j} f j := by
    refine tsum_congr fun j => ?_
    by_cases h : (2 : ℤ) ∣ j <;> simp [Set.indicator, h, hodd]
  have h2 : (∑' j : ℤ, Set.indicator {j : ℤ | (2 : ℤ) ∣ j} f j) =
      ∑' j : {j : ℤ // (2 : ℤ) ∣ j}, f j.val :=
    (_root_.tsum_subtype {j : ℤ | (2 : ℤ) ∣ j} f).symm
  rw [h1, h2, ← evenInt.tsum_eq]
  rfl

lemma supportedMod_y : SupportedMod 8 1 (A - V 4 A) := by
  intro n hn
  rw [map_sub, coeff_V4_A, A, coeff_theta]
  by_cases h4 : 4 ∣ n
  · obtain ⟨k, rfl⟩ := h4
    rw [if_pos (dvd_mul_right 4 k)]
    have hsum : (∑' j : ℤ, if 4 * k = sq j then (1 : K) else 0) =
        ∑' j : ℤ, if 4 * k = 4 * sq j then (1 : K) else 0 := by
      rw [tsum_even_of_zero]
      · refine tsum_congr fun j => ?_
        have hj : sq (2 * j) = 4 * sq j := by
          exact_mod_cast (show (sq (2 * j) : ℤ) = 4 * (sq j : ℤ) by simp [cast_sq]; ring)
        rw [hj]
      · intro j hj
        rw [if_neg]
        intro he
        have : 2 ∣ sq j := by rw [← he]; exact ⟨2 * k, by ring⟩
        exact hj ((square_even_iff j).mp this)
    rw [hsum, sub_self]
  · rw [if_neg h4, sub_zero]
    rw [show (∑' j : ℤ, if n = sq j then (1 : K) else 0) = ∑' _ : ℤ, (0 : K) from by
      refine tsum_congr fun j => ?_
      split_ifs with he
      · exfalso
        by_cases hj : (2 : ℤ) ∣ j
        · have hsq : 4 ∣ sq j := by
            obtain ⟨m, rfl⟩ := hj
            have hm : sq (2 * m) = 4 * sq m := by
              exact_mod_cast (show (sq (2 * m) : ℤ) = 4 * (sq m : ℤ) by simp [cast_sq]; ring)
            rw [hm]; exact dvd_mul_right 4 _
          exact h4 (he ▸ hsq)
        · exact hn (he ▸ sq_odd_mod8 j hj)
      · rfl, tsum_zero]

lemma supportedMod_V4_y : SupportedMod 8 4 (V 4 (A - V 4 A)) := by
  intro n hn
  rw [coeff_v]
  split_ifs with h
  · obtain ⟨k, rfl⟩ := h
    rw [Nat.mul_div_cancel_left _ (by decide)]
    apply supportedMod_y
    intro hk; apply hn; omega
  · rfl

lemma supportedMod_x4 : SupportedMod 8 4 (V 4 A - V 16 A) := by
  have h : V 4 (A - V 4 A) = V 4 A - V 16 A := by
    rw [V_sub, V_mul]
  rw [← h]
  exact supportedMod_V4_y

lemma y_pow_four :
    let x0 := V 16 A
    let x4 := V 4 A - V 16 A
    let y := A - V 4 A
    y ^ 4 = 8 * x0 * x4 * (x0 ^ 2 + x4 ^ 2) := by
  intro x0 x4 y
  have hB : B = 2 * V 4 A - A := by linear_combination theta_add
  have h2x : V 4 A = x0 + x4 := by simp [x0, x4]
  have hV4B : V 4 B = x0 - x4 := by
    rw [hB, V_sub, V_prod, V_two, V_mul]
    change 2 * V 16 A - V 4 A = V 16 A - (V 4 A - V 16 A)
    ring
  have hdup4 := congrArg (expand (R := K) 4 (by decide)) dup_add
  simp only [V_add, V_pow, V_prod, V_two, V_mul] at hdup4
  change (V 4 A) ^ 2 + (V 4 B) ^ 2 = 2 * (V 8 A) ^ 2 at hdup4
  rw [h2x, hV4B] at hdup4
  have h8sq : 2 * (V 8 A) ^ 2 = 2 * (x0 ^ 2 + x4 ^ 2) := by linear_combination -hdup4
  have hy2 : y ^ 2 = 2 * V 8 A * (V 2 A - V 8 A) := by
    change (A - V 4 A) ^ 2 = 2 * V 8 A * (V 2 A - V 8 A)
    rw [odd_sq2, V_mul]
  have hy4_1 : y ^ 4 = 4 * (V 8 A) ^ 2 * V 2 (y ^ 2) := by
    calc y ^ 4 = (y ^ 2) ^ 2 := by ring
      _ = (2 * V 8 A * (V 2 A - V 8 A)) ^ 2 := by rw [hy2]
      _ = 4 * (V 8 A) ^ 2 * (V 2 A - V 8 A) ^ 2 := by ring
      _ = 4 * (V 8 A) ^ 2 * (V 2 y) ^ 2 := by
        have hv : V 2 y = V 2 A - V 8 A := by simp [y, V_sub, V_mul]
        rw [hv]
      _ = 4 * (V 8 A) ^ 2 * V 2 (y ^ 2) := by rw [V_pow]
  have hV2y2 : V 2 (y ^ 2) = 2 * x0 * x4 := by
    rw [hy2, V_prod, V_prod, V_two, V_mul, V_sub, V_mul, V_mul]
  rw [hy4_1, hV2y2]
  linear_combination 4 * x0 * x4 * h8sq


end
end WeiMod23
end

section
/-! Level-four norm argument adapted from @nanami233333, specialized to the weight-twelve comparison for Wei's modulo-23 conjecture. -/
namespace WeiLevelFour

open Complex UpperHalfPlane Filter Topology Asymptotics
open Matrix Matrix.SpecialLinearGroup ModularForm
open scoped Real MatrixGroups CongruenceSubgroup Manifold

noncomputable section

def Γ₀4 : Subgroup (GL (Fin 2) ℝ) :=
  ((CongruenceSubgroup.Gamma0 4 : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ))

instance : Γ₀4.IsArithmetic := by
  unfold Γ₀4
  infer_instance

lemma Gamma04_le_SL : Γ₀4 ≤ 𝒮ℒ := by
  rintro g ⟨γ, _, rfl⟩
  exact ⟨γ, rfl⟩

lemma one_mem_strictPeriods_Gamma04 : (1 : ℝ) ∈ Γ₀4.strictPeriods := by
  rw [Subgroup.mem_strictPeriods_iff]
  refine ⟨ModularGroup.T, ?_, ?_⟩
  · change ((ModularGroup.T 1 0 : ℤ) : ZMod 4) = 0
    decide
  · ext i j
    change ((ModularGroup.T i j : ℤ) : ℝ) = _
    fin_cases i <;> fin_cases j <;> simp [ModularGroup.T]

def g04Rep (i : Fin 6) : SL(2, ℤ) :=
  match i with
  | 0 => 1
  | 1 => ModularGroup.S
  | 2 => ModularGroup.T * ModularGroup.S
  | 3 => ModularGroup.T ^ 2 * ModularGroup.S
  | 4 => ModularGroup.T ^ 3 * ModularGroup.S
  | 5 => ⟨!![1, 0; 2, 1], by decide⟩

def g04RepInv (i : Fin 6) : SL(2, ℤ) :=
  match i with
  | 0 => 1
  | 1 => ⟨!![0, 1; -1, 0], by decide⟩
  | 2 => ⟨!![0, 1; -1, 1], by decide⟩
  | 3 => ⟨!![0, 1; -1, 2], by decide⟩
  | 4 => ⟨!![0, 1; -1, 3], by decide⟩
  | 5 => ⟨!![1, 0; -2, 1], by decide⟩

lemma g04Rep_mul_inv (i : Fin 6) : g04Rep i * g04RepInv i = 1 := by
  fin_cases i <;> decide

lemma mod4_coset_aux (a b c d : ZMod 4) (hdet : a * d - b * c = 1) :
    c = 0 ∨ (-a = 0) ∨ (-a + c = 0) ∨ (-a + 2 * c = 0) ∨ (-a + 3 * c = 0) ∨
      (-2 * a + c = 0) := by
  revert a b c d hdet
  decide

lemma g04Rep_surjective (γ : SL(2, ℤ)) :
    ∃ i : Fin 6, (g04Rep i)⁻¹ * γ ∈ CongruenceSubgroup.Gamma0 4 := by
  have hdet : ((γ 0 0 : ℤ) : ZMod 4) * ((γ 1 1 : ℤ) : ZMod 4) -
      ((γ 0 1 : ℤ) : ZMod 4) * ((γ 1 0 : ℤ) : ZMod 4) = 1 := by
    have hd := γ.det_coe
    rw [Matrix.det_fin_two] at hd
    have hc := congrArg (Int.cast : ℤ → ZMod 4) hd
    simpa using hc
  have inv_eq (i : Fin 6) : (g04Rep i)⁻¹ = g04RepInv i :=
    inv_eq_of_mul_eq_one_right (g04Rep_mul_inv i)
  rcases mod4_coset_aux (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1) hdet with h | h | h | h | h | h
  · refine ⟨0, ?_⟩
    rw [inv_eq 0]
    change (((g04RepInv 0 * γ) 1 0 : ℤ) : ZMod 4) = 0
    have hex : ((g04RepInv 0 * γ) 1 0 : ℤ) = γ 1 0 := by simp [g04RepInv]
    rw [hex]; exact h
  · refine ⟨1, ?_⟩
    rw [inv_eq 1]
    change (((g04RepInv 1 * γ) 1 0 : ℤ) : ZMod 4) = 0
    have hex : ((g04RepInv 1 * γ) 1 0 : ℤ) = -γ 0 0 := by
      change ((g04RepInv 1 : Matrix (Fin 2) (Fin 2) ℤ) * (γ : Matrix (Fin 2) (Fin 2) ℤ)) 1 0 = _
      simp [g04RepInv, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hex]; push_cast; exact h
  · refine ⟨2, ?_⟩
    rw [inv_eq 2]
    change (((g04RepInv 2 * γ) 1 0 : ℤ) : ZMod 4) = 0
    have hex : ((g04RepInv 2 * γ) 1 0 : ℤ) = -γ 0 0 + γ 1 0 := by
      change ((g04RepInv 2 : Matrix (Fin 2) (Fin 2) ℤ) * (γ : Matrix (Fin 2) (Fin 2) ℤ)) 1 0 = _
      simp [g04RepInv, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hex]; push_cast; exact h
  · refine ⟨3, ?_⟩
    rw [inv_eq 3]
    change (((g04RepInv 3 * γ) 1 0 : ℤ) : ZMod 4) = 0
    have hex : ((g04RepInv 3 * γ) 1 0 : ℤ) = -γ 0 0 + 2 * γ 1 0 := by
      change ((g04RepInv 3 : Matrix (Fin 2) (Fin 2) ℤ) * (γ : Matrix (Fin 2) (Fin 2) ℤ)) 1 0 = _
      simp [g04RepInv, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hex]; push_cast; exact h
  · refine ⟨4, ?_⟩
    rw [inv_eq 4]
    change (((g04RepInv 4 * γ) 1 0 : ℤ) : ZMod 4) = 0
    have hex : ((g04RepInv 4 * γ) 1 0 : ℤ) = -γ 0 0 + 3 * γ 1 0 := by
      change ((g04RepInv 4 : Matrix (Fin 2) (Fin 2) ℤ) * (γ : Matrix (Fin 2) (Fin 2) ℤ)) 1 0 = _
      simp [g04RepInv, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hex]; push_cast; exact h
  · refine ⟨5, ?_⟩
    rw [inv_eq 5]
    change (((g04RepInv 5 * γ) 1 0 : ℤ) : ZMod 4) = 0
    have hex : ((g04RepInv 5 * γ) 1 0 : ℤ) = -2 * γ 0 0 + γ 1 0 := by
      change ((g04RepInv 5 : Matrix (Fin 2) (Fin 2) ℤ) * (γ : Matrix (Fin 2) (Fin 2) ℤ)) 1 0 = _
      simp [g04RepInv, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hex]; push_cast; exact h

lemma card_quot_Gamma04_le :
    Nat.card (𝒮ℒ ⧸ Γ₀4.subgroupOf 𝒮ℒ) ≤ 6 := by
  classical
  let _ := Fintype.ofFinite (𝒮ℒ ⧸ Γ₀4.subgroupOf 𝒮ℒ)
  let f : Fin 6 → 𝒮ℒ ⧸ Γ₀4.subgroupOf 𝒮ℒ :=
    fun i => QuotientGroup.mk ⟨mapGL ℝ (g04Rep i), ⟨g04Rep i, rfl⟩⟩
  have hf : Function.Surjective f := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H g =>
      obtain ⟨γ, hg⟩ := g.prop
      obtain ⟨i, hi⟩ := g04Rep_surjective γ
      refine ⟨i, ?_⟩
      rw [QuotientGroup.eq]
      refine ⟨(g04Rep i)⁻¹ * γ, hi, ?_⟩
      apply Units.ext
      simp [← hg, map_mul]
  rw [Nat.card_eq_fintype_card]
  simpa using Fintype.card_le_of_surjective f hf

lemma isBigO_qParam_pow_of_coeff_zero {f : ModularForm Γ₀4 12}
    (h0 : ∀ n ≤ 6, (qExpansion 1 f).coeff n = 0) :
    (f : ℍ → ℂ) =O[atImInfty] fun τ : ℍ => Real.exp (-2 * π * 7 * τ.im) := by
  have hf := ModularForm.hasSum_qExpansion (f := f) one_pos one_mem_strictPeriods_Gamma04
  have hts : ∀ τ : ℍ, f τ = Function.Periodic.qParam 1 τ ^ 7 *
      ∑' m : ℕ, (qExpansion 1 f).coeff (m + 7) * Function.Periodic.qParam 1 τ ^ m := by
    intro τ
    have hsum := (hasSum_nat_add_iff' 7).mpr (hf τ)
    have hz : ∑ i ∈ Finset.range 7, (qExpansion 1 f).coeff i * Function.Periodic.qParam 1 τ ^ i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [h0 i (by rw [Finset.mem_range] at hi; omega), zero_mul]
    rw [hz, sub_zero] at hsum
    rw [← hsum.tsum_eq]
    have hs5 : Summable (fun m : ℕ => (qExpansion 1 f).coeff (m + 7) * Function.Periodic.qParam 1 τ ^ m) := by
      have hq : ‖Function.Periodic.qParam 1 τ‖ < 1 := Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos
      have hsum_cf := (UpperHalfPlane.hasSum_qExpansion_of_norm_lt one_pos
        (SlashInvariantFormClass.periodic_comp_ofComplex f one_mem_strictPeriods_Gamma04)
        f.holo' (ModularFormClass.bdd_at_infty f) hq).summable
      rw [← summable_nat_add_iff 7] at hsum_cf
      have hq1 : Function.Periodic.qParam 1 τ ≠ 0 := by
        simp [Function.Periodic.qParam, Complex.exp_ne_zero]
      have hs' := hsum_cf.mul_left ((Function.Periodic.qParam 1 τ ^ 7)⁻¹)
      refine hs'.congr fun m => ?_
      simp only [smul_eq_mul, pow_add]
      field_simp [hq1]
    rw [← hs5.tsum_mul_left]
    refine tsum_congr fun m => ?_
    rw [pow_add]
    ring
  have hqhalf : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hsum_half : Summable (fun m : ℕ => ‖(qExpansion 1 f).coeff (m + 7)‖ * (1 / 2 : ℝ) ^ m) := by
    have hs := (UpperHalfPlane.hasSum_qExpansion_of_norm_lt one_pos
      (SlashInvariantFormClass.periodic_comp_ofComplex f one_mem_strictPeriods_Gamma04)
      f.holo' (ModularFormClass.bdd_at_infty f) hqhalf).summable.norm
    rw [← summable_nat_add_iff 7] at hs
    have hs2 := hs.mul_left ((2 : ℝ) ^ 7)
    refine hs2.congr fun m => ?_
    simp only [smul_eq_mul, norm_mul, norm_pow, norm_div, norm_one, Complex.norm_two]
    ring
  set C := ∑' m : ℕ, ‖(qExpansion 1 f).coeff (m + 7)‖ * (1 / 2 : ℝ) ^ m
  refine Asymptotics.IsBigO.of_bound C ?_
  rw [atImInfty, Filter.eventually_comap, Filter.eventually_atTop]
  refine ⟨1, fun y hy τ hτ => ?_⟩
  have him : 1 ≤ τ.im := hτ ▸ hy
  have hnorm_q : ‖Function.Periodic.qParam 1 τ‖ = Real.exp (-2 * π * τ.im) := by
    rw [Function.Periodic.qParam, Complex.norm_exp]
    simp
  have hq_le : ‖Function.Periodic.qParam 1 τ‖ ≤ 1 / 2 := by
    rw [hnorm_q]
    have : -2 * π * τ.im ≤ -Real.log 2 := by
      have hp : 3 < π := Real.pi_gt_three
      have hl : Real.log 2 < 1 := by
        rw [Real.log_lt_iff_lt_exp zero_lt_two]
        linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
      nlinarith
    exact (Real.exp_le_exp.mpr this).trans (by rw [Real.exp_neg, Real.exp_log zero_lt_two]; ring_nf; rfl)
  rw [hts τ, norm_mul, norm_pow, hnorm_q, Real.norm_of_nonneg (Real.exp_pos _).le,
    ← Real.exp_nat_mul]
  have hrw : ((7 : ℕ) : ℝ) * (-2 * π * τ.im) = -2 * π * 7 * τ.im := by norm_num; ring
  rw [hrw, mul_comm C]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have hsub : ∀ m : ℕ, ‖(qExpansion 1 f).coeff (m + 7) * Function.Periodic.qParam 1 τ ^ m‖ ≤
      ‖(qExpansion 1 f).coeff (m + 7)‖ * (1 / 2 : ℝ) ^ m := by
    intro m
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hq_le m) (norm_nonneg _)
  have hs1 : Summable (fun m : ℕ => (qExpansion 1 f).coeff (m + 7) * Function.Periodic.qParam 1 τ ^ m) := by
    have hq : ‖Function.Periodic.qParam 1 τ‖ < 1 := Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos
    have hsum_cf := (UpperHalfPlane.hasSum_qExpansion_of_norm_lt one_pos
      (SlashInvariantFormClass.periodic_comp_ofComplex f one_mem_strictPeriods_Gamma04)
      f.holo' (ModularFormClass.bdd_at_infty f) hq).summable
    rw [← summable_nat_add_iff 7] at hsum_cf
    have hq1 : Function.Periodic.qParam 1 τ ≠ 0 := by
      simp [Function.Periodic.qParam, Complex.exp_ne_zero]
    have hs' := hsum_cf.mul_left ((Function.Periodic.qParam 1 τ ^ 7)⁻¹)
    refine hs'.congr fun m => ?_
    simp only [smul_eq_mul, pow_add]
    field_simp [hq1]
  have hs1n := hs1.norm
  exact (norm_tsum_le_tsum_norm hs1n).trans (hs1n.tsum_mono hsum_half hsub)

lemma sturm_bound_Gamma04 (f : ModularForm Γ₀4 12)
    (h0 : ∀ n ≤ 6, (qExpansion 1 f).coeff n = 0) : f = 0 := by
  rw [← DFunLike.coe_injective.eq_iff, FunLike.coe_zero, ← ModularForm.norm_eq_zero_iff (ℋ := 𝒮ℒ)]
  let d := Nat.card (𝒮ℒ ⧸ Γ₀4.subgroupOf 𝒮ℒ)
  let N : ModularForm 𝒮ℒ (12 * d) := ModularForm.norm 𝒮ℒ f
  change N = 0
  have hd : d ≤ 6 := card_quot_Gamma04_le
  have hwt : (12 * d : ℤ).toNat / 12 ≤ 6 := by
    have : 12 * d ≤ 72 := by omega
    rw [show (12 * (d : ℤ) : ℤ) = ↑(12 * d) from rfl, Int.toNat_natCast]
    omega
  have hcoeff0 : ∀ n ≤ 6, (qExpansion 1 N).coeff n = 0 := by
    have hdec : (N : ℍ → ℂ) =O[atImInfty] fun τ : ℍ => Real.exp (-2 * π * 7 * τ.im) := by
      classical
      let Q := 𝒮ℒ ⧸ Γ₀4.subgroupOf 𝒮ℒ
      let _ := Fintype.ofFinite Q
      have hquot_bdd : ∀ q : Q, (fun τ => SlashInvariantForm.quotientFunc f q τ) =O[atImInfty] (1 : ℍ → ℝ) := by
        intro q
        induction q using QuotientGroup.induction_on with
        | H r =>
          obtain ⟨γ, hγ⟩ := r.prop
          have hc : IsCusp (r.val⁻¹ • (OnePoint.infty : OnePoint ℝ)) Γ₀4 := by
            rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z, isCusp_SL2Z_iff']
            exact ⟨γ⁻¹, by simp [← hγ]⟩
          exact f.bdd_at_cusps' hc r.val⁻¹ rfl
      have hN_fn : (N : ℍ → ℂ) = fun τ =>
          SlashInvariantForm.quotientFunc f (⟦1⟧ : Q) τ *
            ∏ q ∈ Finset.univ.erase (⟦1⟧ : Q), SlashInvariantForm.quotientFunc f q τ := by
        ext τ
        dsimp only [N]
        rw [ModularForm.coe_norm]
        simp only [Finset.prod_apply]
        convert (Finset.mul_prod_erase Finset.univ (fun q => SlashInvariantForm.quotientFunc f q τ)
          (Finset.mem_univ (⟦1⟧ : Q))).symm
      have h1 : (fun τ => SlashInvariantForm.quotientFunc f (⟦1⟧ : Q) τ) =O[atImInfty]
          fun τ : ℍ => Real.exp (-2 * π * 7 * τ.im) := by
        have hq1 : (fun τ => SlashInvariantForm.quotientFunc f (⟦1⟧ : Q) τ) = (f : ℍ → ℂ) := by
          ext τ
          change ((f : ℍ → ℂ) ∣[(12 : ℤ)] (1 : GL (Fin 2) ℝ)⁻¹) τ = f τ
          simp
        rw [hq1]
        exact isBigO_qParam_pow_of_coeff_zero h0
      have hprod : (fun τ => ∏ q ∈ Finset.univ.erase (⟦1⟧ : Q), SlashInvariantForm.quotientFunc f q τ) =O[atImInfty]
          (1 : ℍ → ℝ) := by
        have hp := Asymptotics.IsBigO.finsetProd (s := Finset.univ.erase (⟦1⟧ : Q))
          (f := fun q τ => SlashInvariantForm.quotientFunc f q τ) (g := fun _ => (1 : ℍ → ℝ))
          fun q _ => hquot_bdd q
        exact hp.trans (Asymptotics.isBigO_of_le _ fun _ => by simp)
      rw [hN_fn]
      simpa using h1.mul hprod
    intro n hn
    obtain ⟨C, hC0, hCb⟩ := hdec.exists_pos
    rw [Asymptotics.IsBigOWith, atImInfty, Filter.eventually_comap, Filter.eventually_atTop] at hCb
    obtain ⟨T0, hT0⟩ := hCb
    have hbd : ∀ t : ℝ, max T0 1 ≤ t →
        ‖(qExpansion 1 N).coeff n‖ ≤ C * Real.exp (-2 * π * (7 - n : ℝ) * t) := by
      intro t ht
      have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right T0 1) ht)
      have hint := ModularFormClass.qExpansion_coeff_eq_intervalIntegral (f := N)
        one_pos one_mem_strictPeriods_SL n ht0
      rw [hint, show (1 : ℂ) / ↑(1 : ℝ) = 1 by norm_num, one_mul]
      have hle : ∀ u ∈ Set.Icc (0 : ℝ) 1,
          ‖1 / Function.Periodic.qParam 1 ((u : ℂ) + t * Complex.I) ^ n *
            N ⟨u + t * Complex.I, by simpa using ht0⟩‖ ≤
            C * Real.exp (-2 * π * (7 - n : ℝ) * t) := by
        intro u _
        have hnorm_q : ‖Function.Periodic.qParam 1 ((u : ℂ) + t * Complex.I)‖ = Real.exp (-2 * π * t) := by
          rw [Function.Periodic.qParam, Complex.norm_exp]
          have hre : (2 * ↑π * Complex.I * ((u : ℂ) + t * Complex.I) / ↑(1 : ℝ)).re = -2 * π * t := by
            simp [Complex.add_re]
          rw [hre]
        have hN_le := hT0 t (le_trans (le_max_left T0 1) ht) ⟨u + t * Complex.I, by simpa using ht0⟩
          (by simp)
        rw [Real.norm_of_nonneg (Real.exp_pos _).le] at hN_le
        have hN_le' : ‖N ⟨u + t * Complex.I, by simpa using ht0⟩‖ ≤ C * Real.exp (-2 * π * 7 * t) := by
          simpa using hN_le
        rw [norm_mul, norm_div, norm_one, norm_pow, hnorm_q, ← Real.exp_nat_mul]
        calc ((1 : ℝ) / Real.exp (↑n * (-2 * π * t))) * ‖N ⟨↑u + ↑t * Complex.I, _⟩‖
            ≤ Real.exp (2 * π * n * t) * (C * Real.exp (-2 * π * 7 * t)) := by
              refine mul_le_mul ?_ hN_le' (norm_nonneg _) (Real.exp_pos _).le
              simp only [one_div, ← Real.exp_neg]
              apply le_of_eq; congr 1; ring
          _ = C * Real.exp (-2 * π * (7 - n : ℝ) * t) := by
              rw [mul_left_comm, ← Real.exp_add]
              congr 2; ring
      have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (C := C * Real.exp (-2 * π * (7 - n : ℝ) * t)) fun u hu => by
          rw [Set.uIoc_of_le zero_le_one] at hu
          exact hle u ⟨hu.1.le, hu.2⟩
      simpa using hnorm_int
    have htend : Tendsto (fun t : ℝ => C * Real.exp (-2 * π * (7 - n : ℝ) * t)) atTop (𝓝 0) := by
      have hpos : 0 < 2 * π * (7 - n : ℝ) := by
        have h5n : (0 : ℝ) < 7 - n := by exact_mod_cast (show 0 < (7 : ℤ) - n by omega)
        positivity
      have hlim : Tendsto (fun t : ℝ => Real.exp (-(2 * π * (7 - n : ℝ) * t))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atBot_iff.mpr (tendsto_id.const_mul_atTop hpos))
      rw [show (fun t : ℝ => C * Real.exp (-2 * π * (7 - n : ℝ) * t)) =
          fun t => C * Real.exp (-(2 * π * (7 - n : ℝ) * t)) by ext t; ring_nf]
      simpa using hlim.const_mul C
    have hnorm0 : ‖(qExpansion 1 N).coeff n‖ ≤ 0 := by
      refine ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨max T0 1, fun t ht => hbd t ht⟩)
    exact norm_le_zero_iff.mp hnorm0
  refine ModularForm.sturm_bound_levelOne ?_
  have hlt : ((↑((12 * d : ℤ).toNat / 12) : ℕ∞)) < 7 := by
    exact_mod_cast (by omega : (12 * d : ℤ).toNat / 12 < 7)
  refine lt_of_lt_of_le hlt ?_
  exact PowerSeries.nat_le_order _ 7 fun i hi => hcoeff0 i (by omega)


end
end WeiLevelFour
end

section
/-! Level four theta transformation laws and cusp bounds adapted from @nanami233333, OMA 204131. -/
namespace WeiLevelFour
open Finset PowerSeries
open scoped PowerSeries.WithPiTopology
open Complex UpperHalfPlane Filter Topology Asymptotics
open Matrix Matrix.SpecialLinearGroup ModularForm
open scoped Real MatrixGroups CongruenceSubgroup Manifold
noncomputable section
def V_mat : SL(2, ℤ) := ⟨!![1, 0; 4, 1], by decide⟩

lemma V_mat_mem : V_mat ∈ CongruenceSubgroup.Gamma0 4 := by
  change ((V_mat 1 0 : ℤ) : ZMod 4) = 0
  decide

def A_fun (τ : ℍ) : ℂ := jacobiTheta (2 * (τ : ℂ))
def B_fun (τ : ℍ) : ℂ := jacobiTheta (2 * (τ : ℂ) + 1)

lemma mdiff_A_fun : MDiff A_fun := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  intro z hz
  have h2 : (2 * z).im > 0 := by simp; exact hz
  have hd : DifferentiableAt ℂ jacobiTheta (2 * z) := differentiableAt_jacobiTheta h2
  have hcomp : DifferentiableAt ℂ (fun w : ℂ => jacobiTheta (2 * w)) z :=
    hd.comp z (differentiableAt_id.const_mul 2)
  have hEq : (A_fun ∘ UpperHalfPlane.ofComplex) =ᶠ[𝓝 z] fun w => jacobiTheta (2 * w) := by
    filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz] with w hw
    simp [A_fun, UpperHalfPlane.ofComplex_apply_of_im_pos hw]
  exact (hcomp.congr_of_eventuallyEq hEq).differentiableWithinAt

lemma mdiff_B_fun : MDiff B_fun := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  intro z hz
  have h2 : (2 * z + 1).im > 0 := by simp; exact hz
  have hd : DifferentiableAt ℂ jacobiTheta (2 * z + 1) := differentiableAt_jacobiTheta h2
  have hcomp : DifferentiableAt ℂ (fun w : ℂ => jacobiTheta (2 * w + 1)) z :=
    hd.comp z ((differentiableAt_id.const_mul 2).add (differentiableAt_const 1))
  have hEq : (B_fun ∘ UpperHalfPlane.ofComplex) =ᶠ[𝓝 z] fun w => jacobiTheta (2 * w + 1) := by
    filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz] with w hw
    simp [B_fun, UpperHalfPlane.ofComplex_apply_of_im_pos hw]
  exact (hcomp.congr_of_eventuallyEq hEq).differentiableWithinAt

lemma A_fun_T (τ : ℍ) : A_fun (ModularGroup.T • τ) = A_fun τ := by
  simp only [A_fun, modular_T_smul, UpperHalfPlane.coe_vadd, ofReal_one]
  rw [show 2 * (1 + (τ : ℂ)) = 2 + 2 * (τ : ℂ) by ring]
  exact jacobiTheta_two_add _

lemma B_fun_T (τ : ℍ) : B_fun (ModularGroup.T • τ) = B_fun τ := by
  simp only [B_fun, modular_T_smul, UpperHalfPlane.coe_vadd, ofReal_one]
  rw [show 2 * (1 + (τ : ℂ)) + 1 = 2 + (2 * (τ : ℂ) + 1) by ring]
  exact jacobiTheta_two_add _

lemma cpow_half_sq {w : ℂ} (hw : w ≠ 0) : (w ^ (1 / 2 : ℂ)) ^ 2 = w := by
  rw [pow_two, ← Complex.cpow_add _ _ hw]
  norm_num

lemma cpow_half_re_pos_of_re_pos {w : ℂ} (hw : 0 < w.re) :
    0 < (w ^ (1 / 2 : ℂ)).re ∧ |(w ^ (1 / 2 : ℂ)).im| < (w ^ (1 / 2 : ℂ)).re := by
  have hne : w ≠ 0 := fun h => by subst h; simp at hw
  have harg : |w.arg| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw)
  have harg2 : w.arg / 2 ∈ Set.Ioo (-(π / 2)) (π / 2) := by
    rw [abs_lt] at harg
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcos : 0 < Real.cos (w.arg / 2) := Real.cos_pos_of_mem_Ioo harg2
  have hcp : w ^ (1 / 2 : ℂ) = Complex.exp (Complex.log w * (1 / 2 : ℂ)) :=
    Complex.cpow_def_of_ne_zero hne _
  have him : (Complex.log w * (1 / 2 : ℂ)).im = w.arg / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; norm_num, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.log_im]
    ring
  have hre_pos : 0 < (w ^ (1 / 2 : ℂ)).re := by
    rw [hcp, Complex.exp_re, him]
    exact mul_pos (Real.exp_pos _) hcos
  refine ⟨hre_pos, ?_⟩
  have hsq : ((w ^ (1 / 2 : ℂ)) ^ 2).re = w.re := by rw [cpow_half_sq hne]
  have hre2 : ((w ^ (1 / 2 : ℂ)) ^ 2).re = (w ^ (1 / 2 : ℂ)).re ^ 2 - (w ^ (1 / 2 : ℂ)).im ^ 2 := by
    rw [pow_two, Complex.mul_re]; ring
  rw [hre2] at hsq
  have hsq_lt : (w ^ (1 / 2 : ℂ)).im ^ 2 < (w ^ (1 / 2 : ℂ)).re ^ 2 := by linarith
  have hsq_abs : |(w ^ (1 / 2 : ℂ)).im| ^ 2 < (w ^ (1 / 2 : ℂ)).re ^ 2 := by simpa [sq_abs] using hsq_lt
  exact (abs_lt_of_sq_lt_sq' hsq_abs hre_pos.le).2

lemma cpow_half_pos_of_im_pos {w : ℂ} (hw : 0 < w.im) :
    0 < (w ^ (1 / 2 : ℂ)).re ∧ 0 < (w ^ (1 / 2 : ℂ)).im := by
  have hne : w ≠ 0 := fun h => by subst h; simp at hw
  have harg_eq : w.arg = Real.arccos (w.re / ‖w‖) := Complex.arg_of_im_pos hw
  have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hne
  have hlt1 : |w.re| < ‖w‖ := by
    have hsq : w.re ^ 2 < ‖w‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      nlinarith
    exact (abs_lt_of_sq_lt_sq' (by simpa [sq_abs] using hsq) hnorm_pos.le).2
  have hdiv_lt : w.re / ‖w‖ < 1 := (div_lt_one hnorm_pos).mpr ((le_abs_self _).trans_lt hlt1)
  have hdiv_gt : -1 < w.re / ‖w‖ := (lt_div_iff₀ hnorm_pos).mpr (by linarith [neg_abs_le w.re])
  have ha1 : 0 < w.arg := by rw [harg_eq, Real.arccos_pos]; exact hdiv_lt
  have ha2 : w.arg < π := by rw [harg_eq, Real.arccos_lt_pi]; exact hdiv_gt
  have hcp : w ^ (1 / 2 : ℂ) = Complex.exp (Complex.log w * (1 / 2 : ℂ)) :=
    Complex.cpow_def_of_ne_zero hne _
  have him : (Complex.log w * (1 / 2 : ℂ)).im = w.arg / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; norm_num, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.log_im]
    ring
  rw [hcp, Complex.exp_re, Complex.exp_im, him]
  refine ⟨mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩),
    mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))⟩

lemma eq_of_sq_eq_of_re_pos {u v w : ℂ} (hu : u ^ 2 = w) (hv : v ^ 2 = w)
    (hur : 0 < u.re) (hvr : 0 < v.re) : u = v := by
  have h : (u - v) * (u + v) = 0 := by linear_combination hu - hv
  have hne : u + v ≠ 0 := fun hz => by
    have := congrArg Complex.re hz
    simp only [Complex.add_re, Complex.zero_re] at this
    linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hne)

lemma mul_cpow_half_of_re_pos {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    0 < (a ^ (1 / 2 : ℂ) * b ^ (1 / 2 : ℂ)).re := by
  obtain ⟨har, hai⟩ := cpow_half_re_pos_of_re_pos ha
  obtain ⟨hbr, hbi⟩ := cpow_half_re_pos_of_re_pos hb
  rw [Complex.mul_re]
  have h1 : |(a ^ (1 / 2 : ℂ)).im| * |(b ^ (1 / 2 : ℂ)).im| <
      (a ^ (1 / 2 : ℂ)).re * (b ^ (1 / 2 : ℂ)).re := by
    nlinarith [abs_nonneg (a ^ (1 / 2 : ℂ)).im, abs_nonneg (b ^ (1 / 2 : ℂ)).im]
  have h2 : (a ^ (1 / 2 : ℂ)).im * (b ^ (1 / 2 : ℂ)).im ≤
      |(a ^ (1 / 2 : ℂ)).im| * |(b ^ (1 / 2 : ℂ)).im| := by
    simpa [abs_mul] using le_abs_self ((a ^ (1 / 2 : ℂ)).im * (b ^ (1 / 2 : ℂ)).im)
  linarith

lemma V_mat_smul (τ : ℍ) :
    ((V_mat • τ : ℍ) : ℂ) = (τ : ℂ) / (4 * (τ : ℂ) + 1) := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp [V_mat]

lemma A_fun_V (τ : ℍ) :
    A_fun (V_mat • τ) = (4 * (τ : ℂ) + 1) ^ (1 / 2 : ℂ) * A_fun τ := by
  have hτim : 0 < τ.im := τ.im_pos
  have hτne : (τ : ℂ) ≠ 0 := UpperHalfPlane.ne_zero τ
  have h4im : 0 < (4 * (τ : ℂ) + 1).im := by simp; linarith
  have h4ne : (4 * (τ : ℂ) + 1) ≠ 0 := fun h => by
    have := congrArg Complex.im h; simp at this; linarith
  have h2τ : 2 * (τ : ℂ) ≠ 0 := fun h => by
    have := congrArg Complex.im h; simp at this; linarith
  have hw1_im : 0 < (-2 + (-1 : ℂ) / (2 * (τ : ℂ))).im := by
    rw [Complex.add_im]
    simp only [Complex.neg_im, Complex.im_ofNat, neg_zero, zero_add, neg_div, one_div,
      Complex.inv_im, neg_neg]
    exact div_pos (by simp; exact hτim) (Complex.normSq_pos.mpr h2τ)
  let w2 : ℍ := ⟨2 * (τ : ℂ), by simp; exact hτim⟩
  let w1 : ℍ := ⟨-2 + (-1 : ℂ) / (2 * (τ : ℂ)), hw1_im⟩
  have hw1_val : (w1 : ℂ) = -2 + (-1 : ℂ) / (2 * (τ : ℂ)) := rfl
  have hw2_val : (w2 : ℂ) = 2 * (τ : ℂ) := rfl
  have hw1_simp : (w1 : ℂ) = -(4 * (τ : ℂ) + 1) / (2 * (τ : ℂ)) := by
    rw [hw1_val]
    field_simp [h2τ, hτne]
    ring
  have hSw1 : ((ModularGroup.S • w1 : ℍ) : ℂ) = -(w1 : ℂ)⁻¹ := by
    rw [modular_S_smul]; simp
  have hSw2 : ((ModularGroup.S • w2 : ℍ) : ℂ) = -(w2 : ℂ)⁻¹ := by
    rw [modular_S_smul]; simp
  have hV_eq : 2 * ((V_mat • τ : ℍ) : ℂ) = (ModularGroup.S • w1 : ℍ) := by
    rw [V_mat_smul, hSw1, hw1_simp, inv_div]
    field_simp [h4ne]
  rw [A_fun, hV_eq, jacobiTheta_S_smul w1]
  have htw : jacobiTheta (w1 : ℂ) = (-Complex.I * (2 * (τ : ℂ))) ^ (1 / 2 : ℂ) * A_fun τ := by
    have hw1_shift : (w1 : ℂ) + 2 = (ModularGroup.S • w2 : ℍ) := by
      rw [hSw2, hw1_val, hw2_val]
      simp only [neg_div, one_div]
      ring
    have ht1 : jacobiTheta (w1 : ℂ) = jacobiTheta (2 + (w1 : ℂ)) := (jacobiTheta_two_add _).symm
    rw [ht1, show (2 : ℂ) + (w1 : ℂ) = (w1 : ℂ) + 2 by ring, hw1_shift, jacobiTheta_S_smul w2]
    rfl
  rw [htw, ← mul_assoc]
  congr 1
  have hz1_re : 0 < (-Complex.I * (w1 : ℂ)).re := by
    have : (-Complex.I * (w1 : ℂ)).re = (w1 : ℂ).im := by simp [Complex.mul_re]
    rw [this]; exact w1.im_pos
  have hz2_re : 0 < (-Complex.I * (2 * (τ : ℂ))).re := by
    have : (-Complex.I * (2 * (τ : ℂ))).re = 2 * τ.im := by simp [Complex.mul_re]
    rw [this]; linarith
  have hprod_eq : (-Complex.I * (w1 : ℂ)) * (-Complex.I * (2 * (τ : ℂ))) = 4 * (τ : ℂ) + 1 := by
    have hmul : (-Complex.I * (w1 : ℂ)) * (-Complex.I * (2 * (τ : ℂ))) =
        Complex.I ^ 2 * ((w1 : ℂ) * (2 * (τ : ℂ))) := by ring
    have hw_mul : (w1 : ℂ) * (2 * (τ : ℂ)) = -(4 * (τ : ℂ) + 1) := by
      rw [hw1_val]; field_simp [h2τ, hτne]; ring
    rw [hmul, hw_mul, Complex.I_sq]; ring
  have hne1 : -Complex.I * (w1 : ℂ) ≠ 0 := fun h => by
    rw [h, Complex.zero_re] at hz1_re; exact lt_irrefl 0 hz1_re
  have hne2 : -Complex.I * (2 * (τ : ℂ)) ≠ 0 := fun h => by
    rw [h, Complex.zero_re] at hz2_re; exact lt_irrefl 0 hz2_re
  refine eq_of_sq_eq_of_re_pos ?_ (cpow_half_sq h4ne)
    (mul_cpow_half_of_re_pos hz1_re hz2_re) (cpow_half_pos_of_im_pos h4im).1
  rw [mul_pow, cpow_half_sq hne1, cpow_half_sq hne2, hprod_eq]

lemma B_fun_V (τ : ℍ) :
    B_fun (V_mat • τ) = -Complex.I * (4 * (τ : ℂ) + 1) ^ (1 / 2 : ℂ) * B_fun τ := by
  have hτim : 0 < τ.im := τ.im_pos
  have h4im : 0 < (4 * (τ : ℂ) + 1).im := by simp; linarith
  have h4ne : (4 * (τ : ℂ) + 1) ≠ 0 := fun h => by
    have := congrArg Complex.im h; simp at this; linarith
  have h2τ1 : 2 * (τ : ℂ) + 1 ≠ 0 := fun h => by
    have := congrArg Complex.im h; simp at this; linarith
  have hw1_im : 0 < (2 + (-1 : ℂ) / (2 * (τ : ℂ) + 1)).im := by
    rw [Complex.add_im]
    simp only [Complex.im_ofNat, zero_add, neg_div, Complex.neg_im, one_div, Complex.inv_im, neg_neg]
    exact div_pos (by simp; exact hτim) (Complex.normSq_pos.mpr h2τ1)
  let w2 : ℍ := ⟨2 * (τ : ℂ) + 1, by simp; exact hτim⟩
  let w1 : ℍ := ⟨2 + (-1 : ℂ) / (2 * (τ : ℂ) + 1), hw1_im⟩
  have hw1_val : (w1 : ℂ) = 2 + (-1 : ℂ) / (2 * (τ : ℂ) + 1) := rfl
  have hw2_val : (w2 : ℂ) = 2 * (τ : ℂ) + 1 := rfl
  have hw1_simp : (w1 : ℂ) = (4 * (τ : ℂ) + 1) / (2 * (τ : ℂ) + 1) := by
    rw [hw1_val]; field_simp [h2τ1]; ring
  have hSw1 : ((ModularGroup.S • w1 : ℍ) : ℂ) = -(w1 : ℂ)⁻¹ := by
    rw [modular_S_smul]; simp
  have hSw2 : ((ModularGroup.S • w2 : ℍ) : ℂ) = -(w2 : ℂ)⁻¹ := by
    rw [modular_S_smul]; simp
  have hV_eq : 2 * ((V_mat • τ : ℍ) : ℂ) + 1 = 2 + (ModularGroup.S • w1 : ℍ) := by
    rw [V_mat_smul, hSw1, hw1_simp, inv_div]
    apply mul_right_cancel₀ h4ne
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ h4ne, add_mul, neg_mul, div_mul_cancel₀ _ h4ne]
    ring
  rw [B_fun, hV_eq, jacobiTheta_two_add, jacobiTheta_S_smul w1]
  have htw : jacobiTheta (w1 : ℂ) = (-Complex.I * (2 * (τ : ℂ) + 1)) ^ (1 / 2 : ℂ) * B_fun τ := by
    have hw1_shift : (w1 : ℂ) = 2 + (ModularGroup.S • w2 : ℍ) := by
      rw [hSw2, hw1_val, hw2_val]
      simp only [neg_div, one_div]
    rw [hw1_shift, jacobiTheta_two_add, jacobiTheta_S_smul w2]
    rfl
  rw [htw, ← mul_assoc]
  have hz1_re : 0 < (-Complex.I * (w1 : ℂ)).re := by
    have : (-Complex.I * (w1 : ℂ)).re = (w1 : ℂ).im := by simp [Complex.mul_re]
    rw [this]; exact w1.im_pos
  have hz2_re : 0 < (-Complex.I * (2 * (τ : ℂ) + 1)).re := by
    have : (-Complex.I * (2 * (τ : ℂ) + 1)).re = 2 * τ.im := by simp [Complex.mul_re]
    rw [this]; linarith
  have hprod_eq : (-Complex.I * (w1 : ℂ)) * (-Complex.I * (2 * (τ : ℂ) + 1)) = -(4 * (τ : ℂ) + 1) := by
    have hmul : (-Complex.I * (w1 : ℂ)) * (-Complex.I * (2 * (τ : ℂ) + 1)) =
        Complex.I ^ 2 * ((w1 : ℂ) * (2 * (τ : ℂ) + 1)) := by ring
    have hw_mul : (w1 : ℂ) * (2 * (τ : ℂ) + 1) = 4 * (τ : ℂ) + 1 := by
      rw [hw1_val]; field_simp [h2τ1]; ring
    rw [hmul, hw_mul, Complex.I_sq]; ring
  have hne1 : -Complex.I * (w1 : ℂ) ≠ 0 := fun h => by
    rw [h, Complex.zero_re] at hz1_re; exact lt_irrefl 0 hz1_re
  have hne2 : -Complex.I * (2 * (τ : ℂ) + 1) ≠ 0 := fun h => by
    rw [h, Complex.zero_re] at hz2_re; exact lt_irrefl 0 hz2_re
  have hvr : 0 < (-Complex.I * (4 * (τ : ℂ) + 1) ^ (1 / 2 : ℂ)).re := by
    have : (-Complex.I * (4 * (τ : ℂ) + 1) ^ (1 / 2 : ℂ)).re =
        ((4 * (τ : ℂ) + 1) ^ (1 / 2 : ℂ)).im := by simp [Complex.mul_re]
    rw [this]; exact (cpow_half_pos_of_im_pos h4im).2
  have hsq1 : ((-Complex.I * (w1 : ℂ)) ^ (1 / 2 : ℂ) *
      (-Complex.I * (2 * (τ : ℂ) + 1)) ^ (1 / 2 : ℂ)) ^ 2 = -(4 * (τ : ℂ) + 1) := by
    rw [mul_pow, cpow_half_sq hne1, cpow_half_sq hne2, hprod_eq]
  have hsq2 : (-Complex.I * (4 * (τ : ℂ) + 1) ^ (1 / 2 : ℂ)) ^ 2 = -(4 * (τ : ℂ) + 1) := by
    rw [mul_pow, neg_sq, Complex.I_sq, cpow_half_sq h4ne]; ring
  have hmain := eq_of_sq_eq_of_re_pos hsq1 hsq2 (mul_cpow_half_of_re_pos hz1_re hz2_re) hvr
  exact congrArg (· * B_fun τ) hmain

lemma near_int_div (x y : ℤ) (hy : y ≠ 0) :
    ∃ k : ℤ, (x - k * y).natAbs ≤ y.natAbs / 2 := by
  have aux_pos : ∀ (a d : ℤ), 0 < d → ∃ k : ℤ, (a - k * d).natAbs ≤ d.natAbs / 2 := by
    intro a d hd
    let r : ℤ := a % d
    let q : ℤ := a / d
    have hr0 : 0 ≤ r := Int.emod_nonneg a (ne_of_gt hd)
    have hrlt : r < d := Int.emod_lt_of_pos a hd
    have hdecomp : q * d + r = a := Int.ediv_mul_add_emod a d
    by_cases hhalf : 2 * r ≤ d
    · refine ⟨q, ?_⟩
      have hdiff : a - q * d = r := by linarith
      rw [hdiff]
      omega
    · refine ⟨q + 1, ?_⟩
      have hdiff : a - (q + 1) * d = r - d := by linarith
      rw [hdiff]
      omega
  by_cases hypos : 0 < y
  · exact aux_pos x y hypos
  · have hyneg : 0 < -y := by omega
    obtain ⟨k, hk⟩ := aux_pos x (-y) hyneg
    refine ⟨-k, ?_⟩
    rw [show x - (-k) * y = x - k * (-y) by ring]
    simpa [Int.natAbs_neg] using hk

lemma SL2Z_coe_neg_one :
    ((-1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![(-1 : ℤ), 0; 0, -1] := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

def T_zpow_mat (k : ℤ) : SL(2, ℤ) :=
  ⟨!![1, k; 0, 1], by simp [Matrix.det_fin_two]⟩

lemma T_zpow_mat_eq (k : ℤ) : ModularGroup.T ^ k = T_zpow_mat k := by
  have h1 : T_zpow_mat 1 = ModularGroup.T := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have h0 : T_zpow_mat 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hadd : ∀ a b : ℤ, T_zpow_mat (a + b) = T_zpow_mat a * T_zpow_mat b := by
    intro a b
    ext i j
    change (T_zpow_mat (a + b) : Matrix (Fin 2) (Fin 2) ℤ) i j =
      ((T_zpow_mat a : Matrix (Fin 2) (Fin 2) ℤ) * (T_zpow_mat b : Matrix (Fin 2) (Fin 2) ℤ)) i j
    fin_cases i <;> fin_cases j <;>
      simp [T_zpow_mat, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hnat : ∀ n : ℕ, ModularGroup.T ^ n = T_zpow_mat (n : ℤ) := by
    intro n
    induction n with
    | zero => simpa using h0.symm
    | succ n ih =>
      rw [pow_succ, ih, h1.symm, ← hadd]
      push_cast; rfl
  cases k with
  | ofNat n => simpa using hnat n
  | negSucc n =>
    rw [zpow_negSucc, hnat (n + 1)]
    symm
    rw [_root_.eq_inv_iff_mul_eq_one, ← hadd, show (Int.negSucc n + ↑(n + 1) : ℤ) = 0 by omega]
    exact h0

def V_mat_zpow_mat (k : ℤ) : SL(2, ℤ) :=
  ⟨!![1, 0; 4 * k, 1], by simp [Matrix.det_fin_two]⟩

lemma V_mat_zpow_mat_eq (k : ℤ) : V_mat ^ k = V_mat_zpow_mat k := by
  have h1 : V_mat_zpow_mat 1 = V_mat := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have h0 : V_mat_zpow_mat 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hadd : ∀ a b : ℤ, V_mat_zpow_mat (a + b) = V_mat_zpow_mat a * V_mat_zpow_mat b := by
    intro a b
    ext i j
    change (V_mat_zpow_mat (a + b) : Matrix (Fin 2) (Fin 2) ℤ) i j =
      ((V_mat_zpow_mat a : Matrix (Fin 2) (Fin 2) ℤ) * (V_mat_zpow_mat b : Matrix (Fin 2) (Fin 2) ℤ)) i j
    fin_cases i <;> fin_cases j <;>
      simp [V_mat_zpow_mat, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hnat : ∀ n : ℕ, V_mat ^ n = V_mat_zpow_mat (n : ℤ) := by
    intro n
    induction n with
    | zero => simpa using h0.symm
    | succ n ih =>
      rw [pow_succ, ih, h1.symm, ← hadd]
      push_cast; rfl
  cases k with
  | ofNat n => simpa using hnat n
  | negSucc n =>
    rw [zpow_negSucc, hnat (n + 1)]
    symm
    rw [_root_.eq_inv_iff_mul_eq_one, ← hadd, show (Int.negSucc n + ↑(n + 1) : ℤ) = 0 by omega]
    exact h0

lemma SL2Z_generated :
    Subgroup.closure ({ModularGroup.S, ModularGroup.T} : Set SL(2, ℤ)) = ⊤ := by
  let H : Subgroup SL(2, ℤ) := Subgroup.closure {ModularGroup.S, ModularGroup.T}
  have hS : ModularGroup.S ∈ H := Subgroup.subset_closure (by simp)
  have hT : ModularGroup.T ∈ H := Subgroup.subset_closure (by simp)
  have hTz : ∀ k : ℤ, T_zpow_mat k ∈ H := fun k => by
    rw [← T_zpow_mat_eq k]
    exact Subgroup.zpow_mem H hT k
  have hneg1 : (-1 : SL(2, ℤ)) ∈ H := by
    have hSS : ModularGroup.S * ModularGroup.S = -1 := by
      ext i j; fin_cases i <;> fin_cases j <;> decide
    rw [← hSS]
    exact Subgroup.mul_mem H hS hS
  rw [eq_top_iff]
  intro γ _
  have aux : ∀ n : ℕ, ∀ g : SL(2, ℤ), (g 1 0).natAbs ≤ n → g ∈ H := by
    intro n
    induction n with
    | zero =>
      intro g hg
      have hc0 : g 1 0 = 0 := by omega
      have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
        have hd := g.det_coe
        rwa [Matrix.det_fin_two] at hd
      rw [hc0, mul_zero, sub_zero] at hdet
      have ha_abs : (g 0 0).natAbs * (g 1 1).natAbs = 1 := by
        rw [← Int.natAbs_mul, hdet]; rfl
      have hd0 : 0 < (g 1 1).natAbs := Nat.pos_of_ne_zero (fun h => by simp [h] at ha_abs)
      have h1 : (g 0 0).natAbs = 1 := by nlinarith
      have ha_cases : g 0 0 = 1 ∨ g 0 0 = -1 := by omega
      have had : (g 0 0 = 1 ∧ g 1 1 = 1) ∨ (g 0 0 = -1 ∧ g 1 1 = -1) := by
        rcases ha_cases with ha | ha
        · exact Or.inl ⟨ha, by rw [ha, one_mul] at hdet; exact hdet⟩
        · exact Or.inr ⟨ha, by rw [ha] at hdet; linarith⟩
      rcases had with ⟨ha, hd⟩ | ⟨ha, hd⟩
      · have hg_eq : g = T_zpow_mat (g 0 1) := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [T_zpow_mat, ha, hd, hc0]
        rw [hg_eq]
        exact hTz (g 0 1)
      · have hg_eq : g = (-1 : SL(2, ℤ)) * T_zpow_mat (-g 0 1) := by
          ext i j
          change (g : Matrix (Fin 2) (Fin 2) ℤ) i j =
            (((-1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
              (T_zpow_mat (-g 0 1) : Matrix (Fin 2) (Fin 2) ℤ)) i j
          rw [SL2Z_coe_neg_one]
          fin_cases i <;> fin_cases j <;>
            simp [T_zpow_mat, Matrix.mul_apply, Fin.sum_univ_two, ha, hd, hc0]
        rw [hg_eq]
        exact Subgroup.mul_mem H hneg1 (hTz (-g 0 1))
    | succ n ih =>
      intro g hg
      by_cases hc0 : (g 1 0).natAbs ≤ n
      · exact ih g hc0
      · have hcnz : g 1 0 ≠ 0 := by omega
        obtain ⟨k, hk⟩ := near_int_div (g 0 0) (g 1 0) hcnz
        let g1 : SL(2, ℤ) := ModularGroup.S * (T_zpow_mat (-k) * g)
        have hg1_c : g1 1 0 = g 0 0 - k * g 1 0 := by
          change ((ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ) *
            ((T_zpow_mat (-k) : Matrix (Fin 2) (Fin 2) ℤ) *
              (g : Matrix (Fin 2) (Fin 2) ℤ))) 1 0 = g 0 0 - k * g 1 0
          have hSmat : (ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ) = !![0, -1; 1, 0] := by
            ext i j; fin_cases i <;> fin_cases j <;> decide
          rw [hSmat]
          simp only [Matrix.mul_apply, Fin.sum_univ_two, T_zpow_mat, Matrix.of_apply,
            Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
          ring
        have hg1_abs : (g1 1 0).natAbs ≤ n := by
          rw [hg1_c]
          omega
        have hg1_mem : g1 ∈ H := ih g1 hg1_abs
        have hmul : g = T_zpow_mat k * (ModularGroup.S⁻¹ * g1) := by
          simp only [g1]
          rw [← mul_assoc ModularGroup.S⁻¹, inv_mul_cancel, one_mul, ← mul_assoc]
          have hTinv : T_zpow_mat k * T_zpow_mat (-k) = 1 := by
            rw [← T_zpow_mat_eq, ← T_zpow_mat_eq, ← _root_.zpow_add, add_neg_cancel, zpow_zero]
          rw [hTinv, one_mul]
        rw [hmul]
        exact Subgroup.mul_mem H (hTz k) (Subgroup.mul_mem H (Subgroup.inv_mem H hS) hg1_mem)
  exact aux (γ 1 0).natAbs γ le_rfl

lemma Gamma0_4_generated :
    Subgroup.closure
      ({⟨(-1 : SL(2, ℤ)), by change (((-1 : SL(2, ℤ)) 1 0 : ℤ) : ZMod 4) = 0; decide⟩,
        ⟨ModularGroup.T, by change ((ModularGroup.T 1 0 : ℤ) : ZMod 4) = 0; decide⟩,
        ⟨V_mat, V_mat_mem⟩} : Set (CongruenceSubgroup.Gamma0 4)) = ⊤ := by
  let N4 : CongruenceSubgroup.Gamma0 4 :=
    ⟨(-1 : SL(2, ℤ)), by change (((-1 : SL(2, ℤ)) 1 0 : ℤ) : ZMod 4) = 0; decide⟩
  let T4 : CongruenceSubgroup.Gamma0 4 :=
    ⟨ModularGroup.T, by change ((ModularGroup.T 1 0 : ℤ) : ZMod 4) = 0; decide⟩
  let V4 : CongruenceSubgroup.Gamma0 4 := ⟨V_mat, V_mat_mem⟩
  let K : Subgroup (CongruenceSubgroup.Gamma0 4) := Subgroup.closure {N4, T4, V4}
  have hneg1 : N4 ∈ K := Subgroup.subset_closure (by simp)
  have hT4 : T4 ∈ K := Subgroup.subset_closure (by simp)
  have hV4 : V4 ∈ K := Subgroup.subset_closure (by simp)
  have hTz : ∀ k : ℤ, (⟨T_zpow_mat k, by
      change ((T_zpow_mat k 1 0 : ℤ) : ZMod 4) = 0; simp [T_zpow_mat]⟩ : CongruenceSubgroup.Gamma0 4) ∈ K := by
    intro k
    have heq : (⟨T_zpow_mat k, by
        change ((T_zpow_mat k 1 0 : ℤ) : ZMod 4) = 0; simp [T_zpow_mat]⟩ :
        CongruenceSubgroup.Gamma0 4) = T4 ^ k := by
      apply Subtype.ext
      exact (T_zpow_mat_eq k).symm
    rw [heq]
    exact Subgroup.zpow_mem K hT4 k
  have hVz : ∀ k : ℤ, (⟨V_mat_zpow_mat k, by
      change ((V_mat_zpow_mat k 1 0 : ℤ) : ZMod 4) = 0
      simp only [V_mat_zpow_mat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
        Matrix.cons_val_zero, Int.cast_mul, Int.cast_ofNat]
      exact mul_eq_zero_of_left (by decide : ((4 : ℤ) : ZMod 4) = 0) (k : ZMod 4)⟩ :
      CongruenceSubgroup.Gamma0 4) ∈ K := by
    intro k
    have heq : (⟨V_mat_zpow_mat k, by
        change ((V_mat_zpow_mat k 1 0 : ℤ) : ZMod 4) = 0
        simp only [V_mat_zpow_mat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
          Matrix.cons_val_zero, Int.cast_mul, Int.cast_ofNat]
        exact mul_eq_zero_of_left (by decide : ((4 : ℤ) : ZMod 4) = 0) (k : ZMod 4)⟩ :
        CongruenceSubgroup.Gamma0 4) = V4 ^ k := by
      apply Subtype.ext
      exact (V_mat_zpow_mat_eq k).symm
    rw [heq]
    exact Subgroup.zpow_mem K hV4 k
  rw [eq_top_iff]
  intro γ _
  have aux : ∀ n : ℕ, ∀ g : CongruenceSubgroup.Gamma0 4,
      ((g : SL(2, ℤ)) 0 0).natAbs + ((g : SL(2, ℤ)) 1 0).natAbs ≤ n → g ∈ K := by
    intro n
    induction n with
    | zero =>
      intro g hg
      have ha0 : (g : SL(2, ℤ)) 0 0 = 0 := by omega
      have hc0 : (g : SL(2, ℤ)) 1 0 = 0 := by omega
      have hdet : (g : SL(2, ℤ)) 0 0 * (g : SL(2, ℤ)) 1 1 -
          (g : SL(2, ℤ)) 0 1 * (g : SL(2, ℤ)) 1 0 = 1 := by
        have hd := (g : SL(2, ℤ)).det_coe
        rwa [Matrix.det_fin_two] at hd
      rw [ha0, hc0] at hdet
      omega
    | succ n ih =>
      intro g hg
      let a : ℤ := (g : SL(2, ℤ)) 0 0
      let b : ℤ := (g : SL(2, ℤ)) 0 1
      let c : ℤ := (g : SL(2, ℤ)) 1 0
      let d : ℤ := (g : SL(2, ℤ)) 1 1
      have hc4 : (4 : ℤ) ∣ c := by
        have hm : ((c : ℤ) : ZMod 4) = 0 := g.prop
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd c 4).mp hm
      have hdet : a * d - b * c = 1 := by
        have hd := (g : SL(2, ℤ)).det_coe
        rwa [Matrix.det_fin_two] at hd
      by_cases hc0 : c = 0
      · rw [hc0, mul_zero, sub_zero] at hdet
        have ha_abs : a.natAbs * d.natAbs = 1 := by
          rw [← Int.natAbs_mul, hdet]; rfl
        have hd0 : 0 < d.natAbs := Nat.pos_of_ne_zero (fun h => by simp [h] at ha_abs)
        have h1 : a.natAbs = 1 := by nlinarith
        have ha_cases : a = 1 ∨ a = -1 := by omega
        have had : (a = 1 ∧ d = 1) ∨ (a = -1 ∧ d = -1) := by
          rcases ha_cases with ha | ha
          · exact Or.inl ⟨ha, by rw [ha, one_mul] at hdet; exact hdet⟩
          · exact Or.inr ⟨ha, by rw [ha] at hdet; linarith⟩
        rcases had with ⟨ha, hd⟩ | ⟨ha, hd⟩
        · have hg_eq : g = ⟨T_zpow_mat b, by
              change ((T_zpow_mat b 1 0 : ℤ) : ZMod 4) = 0; simp [T_zpow_mat]⟩ := by
            apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;>
              simp [T_zpow_mat, a, b, c, d, ha, hd, hc0]
          rw [hg_eq]
          exact hTz b
        · have hg_eq : g = N4 * ⟨T_zpow_mat (-b), by
              change ((T_zpow_mat (-b) 1 0 : ℤ) : ZMod 4) = 0; simp [T_zpow_mat]⟩ := by
            apply Subtype.ext; ext i j
            change ((g : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) i j =
              (((-1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
                (T_zpow_mat (-b) : Matrix (Fin 2) (Fin 2) ℤ)) i j
            rw [SL2Z_coe_neg_one]
            fin_cases i <;> fin_cases j <;>
              simp [T_zpow_mat, Matrix.mul_apply, Fin.sum_univ_two, a, b, c, d, ha, hd, hc0]
          rw [hg_eq]
          exact Subgroup.mul_mem K hneg1 (hTz (-b))
      · have ha0 : a ≠ 0 := by
          intro h0; rw [h0, zero_mul, zero_sub] at hdet
          rcases hc4 with ⟨c0, hc0_eq⟩
          rw [hc0_eq] at hdet
          have h4mul : 4 * (-(b * c0)) = 1 := by linear_combination hdet
          omega
        by_cases hcmp : c.natAbs / 2 < a.natAbs
        · obtain ⟨k, hk⟩ := near_int_div a c hc0
          let Tk : CongruenceSubgroup.Gamma0 4 := ⟨T_zpow_mat (-k), by
            change ((T_zpow_mat (-k) 1 0 : ℤ) : ZMod 4) = 0; simp [T_zpow_mat]⟩
          let g1 : CongruenceSubgroup.Gamma0 4 := Tk * g
          have ha1 : (g1 : SL(2, ℤ)) 0 0 = a - k * c := by
            change ((T_zpow_mat (-k) : Matrix (Fin 2) (Fin 2) ℤ) *
              ((g : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) 0 0 = a - k * c
            simp only [Matrix.mul_apply, Fin.sum_univ_two, T_zpow_mat, Matrix.of_apply,
              Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
            change 1 * a + (-k) * c = a - k * c
            ring
          have hc1 : (g1 : SL(2, ℤ)) 1 0 = c := by
            change ((T_zpow_mat (-k) : Matrix (Fin 2) (Fin 2) ℤ) *
              ((g : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) 1 0 = c
            simp only [Matrix.mul_apply, Fin.sum_univ_two, T_zpow_mat, Matrix.of_apply,
              Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
            change 0 * a + 1 * c = c
            ring
          have hsum : ((g1 : SL(2, ℤ)) 0 0).natAbs + ((g1 : SL(2, ℤ)) 1 0).natAbs ≤ n := by
            rw [ha1, hc1]
            change a.natAbs + c.natAbs ≤ n + 1 at hg
            omega
          have hg1 : g1 ∈ K := ih g1 hsum
          have hg_eq : g = ⟨T_zpow_mat k, by
              change ((T_zpow_mat k 1 0 : ℤ) : ZMod 4) = 0; simp [T_zpow_mat]⟩ * g1 := by
            apply Subtype.ext
            change (g : SL(2, ℤ)) = T_zpow_mat k * (T_zpow_mat (-k) * (g : SL(2, ℤ)))
            rw [← mul_assoc, ← T_zpow_mat_eq, ← T_zpow_mat_eq, ← _root_.zpow_add, add_neg_cancel,
              zpow_zero, one_mul]
          rw [hg_eq]
          exact Subgroup.mul_mem K (hTz k) hg1
        · rcases hc4 with ⟨c0, hc_eq⟩
          obtain ⟨k, hk⟩ := near_int_div c0 a ha0
          let Vk : CongruenceSubgroup.Gamma0 4 := ⟨V_mat_zpow_mat (-k), by
            change ((V_mat_zpow_mat (-k) 1 0 : ℤ) : ZMod 4) = 0
            simp only [V_mat_zpow_mat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
              Matrix.cons_val_zero, Int.cast_mul, Int.cast_ofNat, Int.cast_neg]
            exact mul_eq_zero_of_left (by decide : ((4 : ℤ) : ZMod 4) = 0) (-k : ZMod 4)⟩
          let g1 : CongruenceSubgroup.Gamma0 4 := Vk * g
          have ha1 : (g1 : SL(2, ℤ)) 0 0 = a := by
            change ((V_mat_zpow_mat (-k) : Matrix (Fin 2) (Fin 2) ℤ) *
              ((g : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) 0 0 = a
            simp only [Matrix.mul_apply, Fin.sum_univ_two, V_mat_zpow_mat, Matrix.of_apply,
              Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
            change 1 * a + 0 * c = a
            ring
          have hc1 : (g1 : SL(2, ℤ)) 1 0 = 4 * (c0 - k * a) := by
            change ((V_mat_zpow_mat (-k) : Matrix (Fin 2) (Fin 2) ℤ) *
              ((g : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) 1 0 = 4 * (c0 - k * a)
            simp only [Matrix.mul_apply, Fin.sum_univ_two, V_mat_zpow_mat, Matrix.of_apply,
              Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
            change (4 * (-k)) * a + 1 * c = 4 * (c0 - k * a)
            rw [hc_eq]; ring
          have ha_odd : a.natAbs % 2 = 1 := by
            by_contra hev
            have ha2 : 2 * (a / 2) = a := by omega
            have h2mul : 2 * ((a / 2) * d - b * (2 * c0)) = 1 := by
              calc 2 * ((a / 2) * d - b * (2 * c0))
                  = (2 * (a / 2)) * d - b * (4 * c0) := by ring
                _ = a * d - b * c := by rw [ha2, ← hc_eq]
                _ = 1 := hdet
            omega
          have hc_big : 2 * a.natAbs ≤ c.natAbs := by omega
          have hk4 : 4 * (c0 - k * a).natAbs < c.natAbs := by omega
          have hc1_abs : ((g1 : SL(2, ℤ)) 1 0).natAbs = 4 * (c0 - k * a).natAbs := by
            rw [hc1, Int.natAbs_mul]; rfl
          have hsum : ((g1 : SL(2, ℤ)) 0 0).natAbs + ((g1 : SL(2, ℤ)) 1 0).natAbs ≤ n := by
            rw [ha1, hc1_abs]
            change a.natAbs + c.natAbs ≤ n + 1 at hg
            omega
          have hg1 : g1 ∈ K := ih g1 hsum
          have hg_eq : g = ⟨V_mat_zpow_mat k, by
              change ((V_mat_zpow_mat k 1 0 : ℤ) : ZMod 4) = 0
              simp only [V_mat_zpow_mat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
                Matrix.cons_val_zero, Int.cast_mul, Int.cast_ofNat]
              exact mul_eq_zero_of_left (by decide : ((4 : ℤ) : ZMod 4) = 0) (k : ZMod 4)⟩ * g1 := by
            apply Subtype.ext
            change (g : SL(2, ℤ)) = V_mat_zpow_mat k * (V_mat_zpow_mat (-k) * (g : SL(2, ℤ)))
            rw [← mul_assoc, ← V_mat_zpow_mat_eq, ← V_mat_zpow_mat_eq, ← _root_.zpow_add,
              add_neg_cancel, zpow_zero, one_mul]
          rw [hg_eq]
          exact Subgroup.mul_mem K (hVz k) hg1
  exact aux (((γ : SL(2, ℤ)) 0 0).natAbs + ((γ : SL(2, ℤ)) 1 0).natAbs) γ le_rfl

lemma slash_SL2Z_apply (k : ℤ) (f : ℍ → ℂ) (γ : SL(2, ℤ)) (τ : ℍ) :
    (f ∣[k] γ) τ = ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) ^ (-k) * f (γ • τ) := by
  rw [ModularForm.SL_slash]
  set g : GL (Fin 2) ℝ := SpecialLinearGroup.toGL ((SpecialLinearGroup.map (Int.castRingHom ℝ)) γ)
  rw [ModularForm.slash_apply]
  have hdet_mat : (↑g : Matrix (Fin 2) (Fin 2) ℝ).det = 1 :=
    ((SpecialLinearGroup.map (Int.castRingHom ℝ)) γ).det_coe
  have hdet : (↑(Matrix.GeneralLinearGroup.det g) : ℝ) = 1 := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, hdet_mat]
  have hσ : UpperHalfPlane.σ g = ContinuousAlgEquiv.refl ℝ ℂ := by
    unfold UpperHalfPlane.σ
    exact if_pos (by rw [hdet]; norm_num)
  have hdenom : UpperHalfPlane.denom g (τ : ℂ) = (γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ) := by
    simp only [UpperHalfPlane.denom]
    change ↑(((SpecialLinearGroup.map (Int.castRingHom ℝ)) γ : Matrix (Fin 2) (Fin 2) ℝ) 1 0) * (τ : ℂ) +
      ↑(((SpecialLinearGroup.map (Int.castRingHom ℝ)) γ : Matrix (Fin 2) (Fin 2) ℝ) 1 1) = _
    simp
  have hsmul : g • τ = γ • τ := rfl
  rw [hσ, ContinuousAlgEquiv.refl_apply, hdet, abs_one, Complex.ofReal_one, _root_.one_zpow,
    mul_one, hdenom, hsmul, mul_comm]

lemma neg_one_SL_smul (τ : ℍ) : (-1 : SL(2, ℤ)) • τ = τ := by
  ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp [eq_intCast]

lemma mapGL_mem_Gamma04_iff (g : GL (Fin 2) ℝ) :
    g ∈ Γ₀4 ↔ ∃ γ ∈ CongruenceSubgroup.Gamma0 4, SpecialLinearGroup.mapGL ℝ γ = g := by
  rfl

def mkModularForm_Gamma04 {k : ℤ} (hk_even : Even k) (f : ℍ → ℂ)
    (hf_T : ∀ τ, f (ModularGroup.T • τ) = f τ)
    (hf_V : ∀ τ, f (V_mat • τ) = (4 * (τ : ℂ) + 1) ^ k * f τ)
    (hf_holo : MDiff f)
    (hf_bdd : ∀ γ : SL(2, ℤ), IsBoundedAtImInfty (f ∣[k] γ)) :
    ModularForm Γ₀4 k where
  toFun := f
  slash_action_eq' g hg := by
    obtain ⟨γ, hγ_mem, rfl⟩ := (mapGL_mem_Gamma04_iff g).mp hg
    change f ∣[k] γ = f
    let K : Subgroup (CongruenceSubgroup.Gamma0 4) :=
      { carrier := {x | f ∣[k] (x : SL(2, ℤ)) = f}
        mul_mem' := fun {x y} hx hy => by
          change f ∣[k] ((x : SL(2, ℤ)) * (y : SL(2, ℤ))) = f
          rw [SlashAction.slash_mul, hx, hy]
        one_mem' := SlashAction.slash_one k f
        inv_mem' := fun {x} hx => by
          have h1 : f ∣[k] ((x : SL(2, ℤ)) * (x : SL(2, ℤ))⁻¹) = f := by
            rw [mul_inv_cancel, SlashAction.slash_one]
          rw [SlashAction.slash_mul, hx] at h1
          exact h1 }
    have hK_top : K = ⊤ := by
      rw [eq_top_iff, ← Gamma0_4_generated, Subgroup.closure_le]
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · ext τ
        change (f ∣[k] (-1 : SL(2, ℤ))) τ = f τ
        rw [slash_SL2Z_apply, neg_one_SL_smul]
        simp only [SL2Z_coe_neg_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Int.cast_zero, zero_mul, Int.cast_neg, Int.cast_one, zero_add]
        have hneg : (-1 : ℂ) ^ (-k) = 1 := by
          obtain ⟨m, rfl⟩ := hk_even
          rw [show -(m + m) = 2 * (-m) by ring, _root_.zpow_mul]
          norm_num
        rw [hneg, one_mul]
      · ext τ
        change (f ∣[k] ModularGroup.T) τ = f τ
        rw [slash_SL2Z_apply, hf_T]
        have hT10 : (ModularGroup.T 1 0 : ℂ) = 0 := by
          exact_mod_cast (by decide : (ModularGroup.T 1 0 : ℤ) = 0)
        have hT11 : (ModularGroup.T 1 1 : ℂ) = 1 := by
          exact_mod_cast (by decide : (ModularGroup.T 1 1 : ℤ) = 1)
        rw [hT10, hT11]
        simp
      · ext τ
        change (f ∣[k] V_mat) τ = f τ
        rw [slash_SL2Z_apply, hf_V]
        have hV10 : (V_mat 1 0 : ℂ) = 4 := by
          exact_mod_cast (by decide : (V_mat 1 0 : ℤ) = 4)
        have hV11 : (V_mat 1 1 : ℂ) = 1 := by
          exact_mod_cast (by decide : (V_mat 1 1 : ℤ) = 1)
        rw [hV10, hV11]
        have h4ne : (4 : ℂ) * (τ : ℂ) + 1 ≠ 0 := fun h => by
          have := congrArg Complex.im h; simp at this; linarith [τ.im_pos]
        rw [← mul_assoc, ← zpow_add₀ h4ne, neg_add_cancel, zpow_zero, one_mul]
    have hmem : (⟨γ, hγ_mem⟩ : CongruenceSubgroup.Gamma0 4) ∈ K := by rw [hK_top]; trivial
    exact hmem
  holo' := hf_holo
  bdd_at_cusps' hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z Γ₀4] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    exact fun γ _ => hf_bdd γ

def intSplitNat : ℕ ⊕ ℕ ≃ ℤ where
  toFun s := match s with
    | Sum.inl m => (m : ℤ)
    | Sum.inr m => -((m + 1 : ℕ) : ℤ)
  invFun n := if 0 ≤ n then Sum.inl n.toNat else Sum.inr (-n - 1).toNat
  left_inv s := by
    rcases s with m | m
    · simp
    · have hneg : ¬ (0 : ℤ) ≤ -((m + 1 : ℕ) : ℤ) := by omega
      dsimp only
      rw [if_neg hneg]
      simp
  right_inv n := by
    by_cases h : 0 ≤ n
    · simp [h, Int.toNat_of_nonneg h]
    · simp only [h, ↓reduceIte, Int.natCast_add, Int.natCast_one]
      have : ((-n - 1).toNat : ℤ) = -n - 1 := Int.toNat_of_nonneg (by omega)
      omega

lemma norm_jacobiTheta_term_eq (n : ℤ) (z : ℂ) :
    ‖Complex.exp (↑Real.pi * Complex.I * ↑n ^ 2 * z)‖ =
      Real.exp (-Real.pi * (n : ℝ) ^ 2 * z.im) := by
  rw [Complex.norm_exp]
  congr 1
  rw [show (↑n : ℂ) ^ 2 = ((n ^ 2 : ℤ) : ℂ) by push_cast; ring]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im]
  push_cast
  ring

lemma summable_jacobiTheta_bound {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : c ≤ z.im) :
    Summable (fun n : ℤ => Complex.exp (↑Real.pi * Complex.I * ↑n ^ 2 * z)) ∧
      ‖jacobiTheta z‖ ≤ 2 * (1 - Real.exp (-Real.pi * c))⁻¹ := by
  let r : ℝ := Real.exp (-Real.pi * c)
  have hr0 : 0 ≤ r := Real.exp_nonneg _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hgeom : Summable (fun m : ℕ => r ^ m) := summable_geometric_of_lt_one hr0 hr1
  have hle_pos : ∀ m : ℕ, ‖Complex.exp (↑Real.pi * Complex.I * ↑(m : ℤ) ^ 2 * z)‖ ≤ r ^ m := by
    intro m
    rw [norm_jacobiTheta_term_eq]
    have hnat : m ≤ m ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) m
    have hm : (m : ℝ) ≤ (m : ℝ) ^ 2 := by exact_mod_cast hnat
    have hexp : -Real.pi * (m : ℝ) ^ 2 * z.im ≤ (m : ℝ) * (-Real.pi * c) := by
      rw [mul_comm (m : ℝ) (-Real.pi * c)]
      have hpos : Real.pi * (m : ℝ) * c ≤ Real.pi * (m : ℝ) ^ 2 * z.im := by
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        have hpi0 : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
        calc Real.pi * (m : ℝ) * c
            ≤ Real.pi * (m : ℝ) ^ 2 * c :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hpi0) hc.le
          _ ≤ Real.pi * (m : ℝ) ^ 2 * z.im :=
              mul_le_mul_of_nonneg_left hz (mul_nonneg hpi0 (sq_nonneg _))
      linarith
    have hpow_int : ((m : ℤ) : ℝ) ^ 2 = (m : ℝ) ^ 2 := by norm_cast
    rw [hpow_int]
    calc Real.exp (-Real.pi * (m : ℝ) ^ 2 * z.im)
        ≤ Real.exp ((m : ℝ) * (-Real.pi * c)) := Real.exp_le_exp.mpr hexp
      _ = r ^ m := by rw [Real.exp_nat_mul]
  have hle_neg : ∀ m : ℕ,
      ‖Complex.exp (↑Real.pi * Complex.I * ↑(-((m + 1 : ℕ) : ℤ)) ^ 2 * z)‖ ≤ r ^ m := by
    intro m
    rw [norm_jacobiTheta_term_eq]
    have h1 : m ≤ (m + 1) ^ 2 := Nat.le_trans (Nat.le_succ m) (Nat.le_self_pow (by decide : 2 ≠ 0) (m + 1))
    have hm : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast h1
    have hexp : -Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * z.im ≤ (m : ℝ) * (-Real.pi * c) := by
      rw [mul_comm (m : ℝ) (-Real.pi * c)]
      have hpos : Real.pi * (m : ℝ) * c ≤ Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * z.im := by
        have hpi0 : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
        calc Real.pi * (m : ℝ) * c
            ≤ Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * c :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hpi0) hc.le
          _ ≤ Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * z.im :=
              mul_le_mul_of_nonneg_left hz (mul_nonneg hpi0 (sq_nonneg _))
      linarith
    rw [Int.cast_neg, neg_sq, Int.cast_natCast]
    calc Real.exp (-Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * z.im)
        ≤ Real.exp ((m : ℝ) * (-Real.pi * c)) := Real.exp_le_exp.mpr hexp
      _ = r ^ m := by rw [Real.exp_nat_mul]
  let t : ℤ → ℂ := fun n => Complex.exp (↑Real.pi * Complex.I * ↑n ^ 2 * z)
  have hs_inl : Summable (fun m : ℕ => t (intSplitNat (Sum.inl m))) :=
    Summable.of_norm_bounded hgeom hle_pos
  have hs_inr : Summable (fun m : ℕ => t (intSplitNat (Sum.inr m))) :=
    Summable.of_norm_bounded hgeom hle_neg
  have hs_sum : Summable (fun s : ℕ ⊕ ℕ => t (intSplitNat s)) :=
    Summable.sum (f := fun s : ℕ ⊕ ℕ => t (intSplitNat s)) hs_inl hs_inr
  have hs : Summable t :=
    (Equiv.summable_iff intSplitNat).mp hs_sum
  refine ⟨hs, ?_⟩
  have hn_inl : ∑' m : ℕ, ‖t (intSplitNat (Sum.inl m))‖ ≤ (1 - r)⁻¹ := by
    calc ∑' m : ℕ, ‖t (intSplitNat (Sum.inl m))‖
        ≤ ∑' m : ℕ, r ^ m := (hs_inl.norm).tsum_le_tsum hle_pos hgeom
      _ = (1 - r)⁻¹ := tsum_geometric_of_lt_one hr0 hr1
  have hn_inr : ∑' m : ℕ, ‖t (intSplitNat (Sum.inr m))‖ ≤ (1 - r)⁻¹ := by
    calc ∑' m : ℕ, ‖t (intSplitNat (Sum.inr m))‖
        ≤ ∑' m : ℕ, r ^ m := (hs_inr.norm).tsum_le_tsum hle_neg hgeom
      _ = (1 - r)⁻¹ := tsum_geometric_of_lt_one hr0 hr1
  have htsum_split : (∑' n : ℤ, t n) =
      (∑' m : ℕ, t (intSplitNat (Sum.inl m))) + (∑' m : ℕ, t (intSplitNat (Sum.inr m))) := by
    rw [← Equiv.tsum_eq intSplitNat t]
    exact Summable.tsum_sum (f := fun s => t (intSplitNat s)) hs_inl hs_inr
  calc ‖jacobiTheta z‖
      = ‖(∑' m : ℕ, t (intSplitNat (Sum.inl m))) + (∑' m : ℕ, t (intSplitNat (Sum.inr m)))‖ := by
        change ‖∑' n : ℤ, t n‖ = _; rw [htsum_split]
    _ ≤ ‖∑' m : ℕ, t (intSplitNat (Sum.inl m))‖ + ‖∑' m : ℕ, t (intSplitNat (Sum.inr m))‖ :=
        norm_add_le _ _
    _ ≤ (∑' m : ℕ, ‖t (intSplitNat (Sum.inl m))‖) + (∑' m : ℕ, ‖t (intSplitNat (Sum.inr m))‖) :=
        add_le_add (norm_tsum_le_tsum_norm hs_inl.norm) (norm_tsum_le_tsum_norm hs_inr.norm)
    _ ≤ (1 - r)⁻¹ + (1 - r)⁻¹ := add_le_add hn_inl hn_inr
    _ = 2 * (1 - r)⁻¹ := by ring

lemma summable_jacobiTheta {z : ℂ} (hz : 0 < z.im) :
    Summable (fun n : ℤ => Complex.exp (↑Real.pi * Complex.I * ↑n ^ 2 * z)) :=
  (summable_jacobiTheta_bound hz le_rfl).1

lemma norm_jacobiTheta_le_of_im_ge {c : ℝ} (hc : 0 < c) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℂ, c ≤ z.im → ‖jacobiTheta z‖ ≤ B :=
  ⟨2 * (1 - Real.exp (-Real.pi * c))⁻¹,
    mul_nonneg (by norm_num) (inv_nonneg.mpr (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])))),
    fun _ hz => (summable_jacobiTheta_bound hc hz).2⟩

def intEvenOddEquiv : ℤ ⊕ ℤ ≃ ℤ where
  toFun s := match s with
    | Sum.inl k => 2 * k
    | Sum.inr k => 2 * k + 1
  invFun n := if n % 2 = 0 then Sum.inl (n / 2) else Sum.inr ((n - 1) / 2)
  left_inv s := by rcases s with k | k <;> simp
  right_inv n := by by_cases h : n % 2 = 0 <;> simp [h] <;> omega

lemma jacobiTheta_split {z : ℂ} (hz : 0 < z.im) :
    jacobiTheta z = jacobiTheta (4 * z) +
      ∑' k : ℤ, Complex.exp (↑Real.pi * Complex.I * ↑(2 * k + 1) ^ 2 * z) := by
  let t : ℤ → ℂ := fun n => Complex.exp (↑Real.pi * Complex.I * ↑n ^ 2 * z)
  have hs : Summable t := summable_jacobiTheta hz
  have hs_sum : Summable (fun s : ℤ ⊕ ℤ => t (intEvenOddEquiv s)) :=
    (Equiv.summable_iff intEvenOddEquiv).mpr hs
  have hs_even : Summable (fun k : ℤ => t (intEvenOddEquiv (Sum.inl k))) :=
    hs_sum.comp_injective Sum.inl_injective
  have hs_odd : Summable (fun k : ℤ => t (intEvenOddEquiv (Sum.inr k))) :=
    hs_sum.comp_injective Sum.inr_injective
  have hsum_eq : (∑' n : ℤ, t n) =
      (∑' k : ℤ, t (intEvenOddEquiv (Sum.inl k))) +
        (∑' k : ℤ, t (intEvenOddEquiv (Sum.inr k))) := by
    rw [← Equiv.tsum_eq intEvenOddEquiv t]
    exact Summable.tsum_sum (f := fun s => t (intEvenOddEquiv s)) hs_even hs_odd
  have heven_eq : (∑' k : ℤ, t (intEvenOddEquiv (Sum.inl k))) = jacobiTheta (4 * z) := by
    unfold jacobiTheta
    congr 1
    ext k
    simp only [t, intEvenOddEquiv, Equiv.coe_fn_mk]
    congr 1
    push_cast
    ring
  change (∑' n : ℤ, t n) = jacobiTheta (4 * z) + ∑' k : ℤ, t (intEvenOddEquiv (Sum.inr k))
  rw [hsum_eq, heven_eq]

lemma jacobiTheta_one_add_eq {z : ℂ} (hz : 0 < z.im) :
    jacobiTheta (z + 1) = 2 * jacobiTheta (4 * z) - jacobiTheta z := by
  have hz1 : 0 < (z + 1).im := by simp; exact hz
  have h1 := jacobiTheta_split hz1
  have h2 := jacobiTheta_split hz
  have he4 : jacobiTheta (4 * (z + 1)) = jacobiTheta (4 * z) := by
    rw [show 4 * (z + 1) = 2 + (2 + 4 * z) by ring, jacobiTheta_two_add, jacobiTheta_two_add]
  have hodd : (∑' k : ℤ, Complex.exp (↑Real.pi * Complex.I * ↑(2 * k + 1) ^ 2 * (z + 1))) =
      -(∑' k : ℤ, Complex.exp (↑Real.pi * Complex.I * ↑(2 * k + 1) ^ 2 * z)) := by
    rw [← tsum_neg]
    congr 1
    ext k
    have hexp : ↑Real.pi * Complex.I * ↑(2 * k + 1) ^ 2 * (z + 1) =
        (↑Real.pi * Complex.I * ↑(2 * k + 1) ^ 2 * z) +
          ((2 * (k ^ 2 + k) : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) + ↑Real.pi * Complex.I := by
      push_cast; ring
    rw [hexp, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
      Complex.exp_pi_mul_I, mul_neg_one]
  rw [he4, hodd] at h1
  linear_combination h1 + h2

def θ₃ (τ : ℍ) : ℂ := jacobiTheta (τ : ℂ)
def θ₄ (τ : ℍ) : ℂ := jacobiTheta ((τ : ℂ) + 1)
def θ₂ (τ : ℍ) : ℂ := jacobiTheta ((τ : ℂ) / 4) - jacobiTheta (τ : ℂ)

lemma θ₃_T (τ : ℍ) : θ₃ (ModularGroup.T • τ) = θ₄ τ := by
  simp only [θ₃, θ₄, modular_T_smul, UpperHalfPlane.coe_vadd, ofReal_one, add_comm]

lemma θ₄_T (τ : ℍ) : θ₄ (ModularGroup.T • τ) = θ₃ τ := by
  simp only [θ₄, θ₃, modular_T_smul, UpperHalfPlane.coe_vadd, ofReal_one]
  rw [show 1 + (τ : ℂ) + 1 = 2 + (τ : ℂ) by ring]
  exact jacobiTheta_two_add _

lemma θ₂_eq_odd_tsum (τ : ℍ) :
    θ₂ τ = ∑' k : ℤ, Complex.exp (↑Real.pi * Complex.I * ↑(2 * k + 1) ^ 2 * ((τ : ℂ) / 4)) := by
  have hz4 : 0 < ((τ : ℂ) / 4).im := by simp; linarith [τ.im_pos]
  have hs := jacobiTheta_split hz4
  have h4 : 4 * ((τ : ℂ) / 4) = (τ : ℂ) := by ring
  rw [h4] at hs
  unfold θ₂
  linear_combination hs

lemma θ₂_T (τ : ℍ) :
    θ₂ (ModularGroup.T • τ) = Complex.exp (↑Real.pi * Complex.I / 4) * θ₂ τ := by
  rw [θ₂_eq_odd_tsum, θ₂_eq_odd_tsum, ← tsum_mul_left]
  congr 1
  ext k
  have hsm : ((ModularGroup.T • τ : ℍ) : ℂ) = (τ : ℂ) + 1 := by
    simp only [modular_T_smul, UpperHalfPlane.coe_vadd, ofReal_one, add_comm]
  rw [hsm]
  have hexp : ↑Real.pi * Complex.I * ↑(2 * k + 1) ^ 2 * (((τ : ℂ) + 1) / 4) =
      ↑Real.pi * Complex.I / 4 + ↑Real.pi * Complex.I * ↑(2 * k + 1) ^ 2 * ((τ : ℂ) / 4) +
        ((k * (k + 1) : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) / 2 := by
    push_cast; ring
  have hk_even : ∃ m : ℤ, k * (k + 1) = 2 * m := by
    by_cases h : k % 2 = 0
    · exact ⟨(k / 2) * (k + 1), by
        have hk : 2 * (k / 2) = k := by omega
        calc k * (k + 1) = (2 * (k / 2)) * (k + 1) := by rw [hk]
          _ = 2 * ((k / 2) * (k + 1)) := by ring⟩
    · exact ⟨k * ((k + 1) / 2), by
        have hk : 2 * ((k + 1) / 2) = k + 1 := by omega
        calc k * (k + 1) = k * (2 * ((k + 1) / 2)) := by rw [hk]
          _ = 2 * (k * ((k + 1) / 2)) := by ring⟩
  rcases hk_even with ⟨m, hm⟩
  have hexp2 : ↑Real.pi * Complex.I * ↑(2 * k + 1) ^ 2 * (((τ : ℂ) + 1) / 4) =
      ↑Real.pi * Complex.I / 4 + ↑Real.pi * Complex.I * ↑(2 * k + 1) ^ 2 * ((τ : ℂ) / 4) +
        (m : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    have hmC : ((k * (k + 1) : ℤ) : ℂ) = 2 * (m : ℂ) := by exact_mod_cast hm
    rw [hexp, hmC]; ring
  rw [hexp2, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma θ₃_S (τ : ℍ) :
    θ₃ (ModularGroup.S • τ) = (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) * θ₃ τ :=
  jacobiTheta_S_smul τ

lemma θ₄_S (τ : ℍ) :
    θ₄ (ModularGroup.S • τ) = (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) * θ₂ τ := by
  have himS : 0 < ((ModularGroup.S • τ : ℍ) : ℂ).im := (ModularGroup.S • τ).im_pos
  have hτim : 0 < τ.im := τ.im_pos
  have hScoe : ((ModularGroup.S • τ : ℍ) : ℂ) = -(τ : ℂ)⁻¹ := by rw [modular_S_smul]; simp
  let w4 : ℍ := ⟨(τ : ℂ) / 4, by simp; exact hτim⟩
  have hw4_S : 4 * ((ModularGroup.S • τ : ℍ) : ℂ) = ((ModularGroup.S • w4 : ℍ) : ℂ) := by
    rw [hScoe, modular_S_smul]; simp [w4]; ring
  rw [θ₄, jacobiTheta_one_add_eq himS, hw4_S, jacobiTheta_S_smul w4, jacobiTheta_S_smul τ]
  have hhalf_eq : 2 * (-Complex.I * (w4 : ℂ)) ^ (1 / 2 : ℂ) = (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) := by
    have hz1 : 0 < (-Complex.I * (w4 : ℂ)).re := by
      have : (-Complex.I * (w4 : ℂ)).re = (w4 : ℂ).im := by simp [Complex.mul_re]
      rw [this]; exact w4.im_pos
    have hz2 : 0 < (-Complex.I * (τ : ℂ)).re := by
      have : (-Complex.I * (τ : ℂ)).re = (τ : ℂ).im := by simp [Complex.mul_re]
      rw [this]; exact hτim
    have hw4ne : -Complex.I * (w4 : ℂ) ≠ 0 := fun h => by
      rw [h, Complex.zero_re] at hz1; exact lt_irrefl 0 hz1
    have hτne : -Complex.I * (τ : ℂ) ≠ 0 := fun h => by
      rw [h, Complex.zero_re] at hz2; exact lt_irrefl 0 hz2
    refine eq_of_sq_eq_of_re_pos (w := -Complex.I * (τ : ℂ)) ?_ (cpow_half_sq hτne) ?_
      (cpow_half_re_pos_of_re_pos hz2).1
    · rw [mul_pow, cpow_half_sq hw4ne]
      change (2 : ℂ) ^ 2 * (-Complex.I * ((τ : ℂ) / 4)) = -Complex.I * (τ : ℂ)
      ring
    · rw [show (2 : ℂ) * (-Complex.I * (w4 : ℂ)) ^ (1 / 2 : ℂ) =
          ((2 : ℝ) : ℂ) * (-Complex.I * (w4 : ℂ)) ^ (1 / 2 : ℂ) by norm_cast,
        Complex.re_ofReal_mul]
      exact mul_pos (by norm_num) (cpow_half_re_pos_of_re_pos hz1).1
  rw [← mul_assoc, hhalf_eq, ← mul_sub]
  rfl

lemma S_smul_S (τ : ℍ) : ModularGroup.S • (ModularGroup.S • τ) = τ := by
  have hS : ∀ w : ℍ, ((ModularGroup.S • w : ℍ) : ℂ) = -(w : ℂ)⁻¹ := fun w => by
    rw [modular_S_smul]; simp
  ext
  rw [hS, hS, inv_neg, neg_neg, inv_inv]

lemma θ₂_S (τ : ℍ) :
    θ₂ (ModularGroup.S • τ) = (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) * θ₄ τ := by
  have h := θ₄_S (ModularGroup.S • τ)
  rw [S_smul_S] at h
  have h1 : 0 < (-Complex.I * ((ModularGroup.S • τ : ℍ) : ℂ)).re := by
    have : (-Complex.I * ((ModularGroup.S • τ : ℍ) : ℂ)).re = ((ModularGroup.S • τ : ℍ) : ℂ).im := by
      simp [Complex.mul_re]
    rw [this]; exact (ModularGroup.S • τ).im_pos
  have h2 : 0 < (-Complex.I * (τ : ℂ)).re := by
    have : (-Complex.I * (τ : ℂ)).re = (τ : ℂ).im := by simp [Complex.mul_re]
    rw [this]; exact τ.im_pos
  have hne1 : -Complex.I * ((ModularGroup.S • τ : ℍ) : ℂ) ≠ 0 := fun hz => by
    rw [hz, Complex.zero_re] at h1; exact lt_irrefl 0 h1
  have hne2 : -Complex.I * (τ : ℂ) ≠ 0 := fun hz => by
    rw [hz, Complex.zero_re] at h2; exact lt_irrefl 0 h2
  have hprod : (-Complex.I * ((ModularGroup.S • τ : ℍ) : ℂ)) * (-Complex.I * (τ : ℂ)) = 1 := by
    have hScoe : ((ModularGroup.S • τ : ℍ) : ℂ) = -(τ : ℂ)⁻¹ := by rw [modular_S_smul]; simp
    have hτne : (τ : ℂ) ≠ 0 := UpperHalfPlane.ne_zero τ
    rw [hScoe]
    calc (-Complex.I * -(τ : ℂ)⁻¹) * (-Complex.I * (τ : ℂ))
        = -(Complex.I * Complex.I) * ((τ : ℂ)⁻¹ * (τ : ℂ)) := by ring
      _ = -(-1) * 1 := by rw [Complex.I_mul_I, inv_mul_cancel₀ hτne]
      _ = 1 := by ring
  have hinv : (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) *
      (-Complex.I * ((ModularGroup.S • τ : ℍ) : ℂ)) ^ (1 / 2 : ℂ) = 1 := by
    refine eq_of_sq_eq_of_re_pos (w := 1) ?_ (by norm_num) (mul_cpow_half_of_re_pos h2 h1)
      (by norm_num)
    rw [mul_pow, cpow_half_sq hne2, cpow_half_sq hne1, mul_comm, hprod]
  calc θ₂ (ModularGroup.S • τ)
      = 1 * θ₂ (ModularGroup.S • τ) := (one_mul _).symm
    _ = ((-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) *
          (-Complex.I * ((ModularGroup.S • τ : ℍ) : ℂ)) ^ (1 / 2 : ℂ)) * θ₂ (ModularGroup.S • τ) := by
        rw [hinv]
    _ = (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) *
          ((-Complex.I * ((ModularGroup.S • τ : ℍ) : ℂ)) ^ (1 / 2 : ℂ) * θ₂ (ModularGroup.S • τ)) := by
        ring
    _ = (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) * θ₄ τ := by rw [← h]

def Θ4 (i : Fin 3) (τ : ℍ) : ℂ :=
  match i with
  | 0 => (θ₃ τ) ^ 4
  | 1 => (θ₄ τ) ^ 4
  | 2 => (θ₂ τ) ^ 4

lemma cpow_half_pow_four {w : ℂ} (hw : w ≠ 0) :
    (w ^ (1 / 2 : ℂ)) ^ 4 = w ^ 2 := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, cpow_half_sq hw]

lemma Θ4_slash_scale {c : ℂ} {f : ℍ → ℂ} {γ : SL(2, ℤ)} :
    ((fun τ => c * f τ) ∣[(2 : ℤ)] γ) = fun τ => c * (f ∣[(2 : ℤ)] γ) τ := by
  ext τ
  simp only [slash_SL2Z_apply]
  ring

lemma Θ4_SL2Z_perm (γ : SL(2, ℤ)) :
    ∃ (σ : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℂ),
      (∀ i, ‖ε i‖ = 1) ∧ ∀ i τ, (Θ4 i ∣[(2 : ℤ)] γ) τ = ε i * Θ4 (σ i) τ := by
  let H : Subgroup SL(2, ℤ) :=
    { carrier := {g | ∃ (σ : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℂ),
        (∀ i, ‖ε i‖ = 1) ∧ ∀ i τ, (Θ4 i ∣[(2 : ℤ)] g) τ = ε i * Θ4 (σ i) τ}
      one_mem' := ⟨1, fun _ => 1, fun _ => norm_one, fun i τ => by
        rw [SlashAction.slash_one]; simp⟩
      mul_mem' := fun {g₁ g₂} h₁ h₂ => by
        rcases h₁ with ⟨σ₁, ε₁, hnorm₁, heq₁⟩
        rcases h₂ with ⟨σ₂, ε₂, hnorm₂, heq₂⟩
        refine ⟨σ₁.trans σ₂, fun i => ε₁ i * ε₂ (σ₁ i), fun i => by
          rw [norm_mul, hnorm₁ i, hnorm₂ (σ₁ i), mul_one], fun i τ => ?_⟩
        rw [SlashAction.slash_mul]
        have hfun : (Θ4 i ∣[(2 : ℤ)] g₁) = fun w => ε₁ i * Θ4 (σ₁ i) w := funext (heq₁ i)
        rw [hfun]
        have hsc := congrFun (Θ4_slash_scale (c := ε₁ i) (f := Θ4 (σ₁ i)) (γ := g₂)) τ
        rw [hsc, heq₂ (σ₁ i) τ]
        simp only [Equiv.trans_apply]
        ring
      inv_mem' := fun {g} hg => by
        rcases hg with ⟨σ, ε, hnorm, heq⟩
        refine ⟨σ.symm, fun i => (ε (σ.symm i))⁻¹, fun i => by
          rw [norm_inv, hnorm (σ.symm i), inv_one], fun i τ => ?_⟩
        let j := σ.symm i
        have hfun : (Θ4 j ∣[(2 : ℤ)] g) = fun w => ε j * Θ4 i w := by
          funext w
          simpa [j, Equiv.apply_symm_apply] using heq j w
        have h1 : (Θ4 j ∣[(2 : ℤ)] (g * g⁻¹)) τ = Θ4 j τ := by
          rw [mul_inv_cancel, SlashAction.slash_one]
        rw [SlashAction.slash_mul, hfun] at h1
        have hsc := congrFun (Θ4_slash_scale (c := ε j) (f := Θ4 i) (γ := g⁻¹)) τ
        rw [hsc] at h1
        have hεne : ε j ≠ 0 := by
          intro hz
          have := hnorm j
          rw [hz, norm_zero] at this
          norm_num at this
        have hmul := congrArg (fun x => (ε j)⁻¹ * x) h1
        rw [← mul_assoc, inv_mul_cancel₀ hεne, one_mul] at hmul
        exact hmul }
  have hS_mem : ModularGroup.S ∈ H := by
    let σS : Equiv.Perm (Fin 3) :=
      { toFun := ![0, 2, 1]
        invFun := ![0, 2, 1]
        left_inv := fun i => by fin_cases i <;> rfl
        right_inv := fun i => by fin_cases i <;> rfl }
    refine ⟨σS, fun _ => -1, fun _ => by simp, fun i τ => ?_⟩
    rw [slash_SL2Z_apply]
    have hS10 : (ModularGroup.S 1 0 : ℂ) = 1 := by
      exact_mod_cast (by decide : (ModularGroup.S 1 0 : ℤ) = 1)
    have hS11 : (ModularGroup.S 1 1 : ℂ) = 0 := by
      exact_mod_cast (by decide : (ModularGroup.S 1 1 : ℤ) = 0)
    rw [hS10, hS11, one_mul, add_zero]
    have hτne : (τ : ℂ) ≠ 0 := UpperHalfPlane.ne_zero τ
    have hIτne : -Complex.I * (τ : ℂ) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hτne
    have hpow4 : ((-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ)) ^ 4 = -(τ : ℂ) ^ 2 := by
      rw [cpow_half_pow_four hIτne, mul_pow, neg_sq, Complex.I_sq]; ring
    fin_cases i
    · change (τ : ℂ) ^ (-2 : ℤ) * (θ₃ (ModularGroup.S • τ)) ^ 4 = (-1 : ℂ) * (θ₃ τ) ^ 4
      rw [θ₃_S, mul_pow, hpow4, _root_.zpow_neg, zpow_two]
      field_simp [hτne]
    · change (τ : ℂ) ^ (-2 : ℤ) * (θ₄ (ModularGroup.S • τ)) ^ 4 = (-1 : ℂ) * (θ₂ τ) ^ 4
      rw [θ₄_S, mul_pow, hpow4, _root_.zpow_neg, zpow_two]
      field_simp [hτne]
    · change (τ : ℂ) ^ (-2 : ℤ) * (θ₂ (ModularGroup.S • τ)) ^ 4 = (-1 : ℂ) * (θ₄ τ) ^ 4
      rw [θ₂_S, mul_pow, hpow4, _root_.zpow_neg, zpow_two]
      field_simp [hτne]
  have hT_mem : ModularGroup.T ∈ H := by
    let σT : Equiv.Perm (Fin 3) :=
      { toFun := ![1, 0, 2]
        invFun := ![1, 0, 2]
        left_inv := fun i => by fin_cases i <;> rfl
        right_inv := fun i => by fin_cases i <;> rfl }
    refine ⟨σT, ![1, 1, -1], fun i => by fin_cases i <;> simp, fun i τ => ?_⟩
    rw [slash_SL2Z_apply]
    have hT10 : (ModularGroup.T 1 0 : ℂ) = 0 := by
      exact_mod_cast (by decide : (ModularGroup.T 1 0 : ℤ) = 0)
    have hT11 : (ModularGroup.T 1 1 : ℂ) = 1 := by
      exact_mod_cast (by decide : (ModularGroup.T 1 1 : ℤ) = 1)
    rw [hT10, hT11, zero_mul, zero_add, _root_.one_zpow, one_mul]
    fin_cases i
    · change (θ₃ (ModularGroup.T • τ)) ^ 4 = 1 * (θ₄ τ) ^ 4
      rw [θ₃_T, one_mul]
    · change (θ₄ (ModularGroup.T • τ)) ^ 4 = 1 * (θ₃ τ) ^ 4
      rw [θ₄_T, one_mul]
    · change (θ₂ (ModularGroup.T • τ)) ^ 4 = (-1 : ℂ) * (θ₂ τ) ^ 4
      rw [θ₂_T, mul_pow, ← Complex.exp_nat_mul]
      rw [show (↑(4 : ℕ) : ℂ) * (↑Real.pi * Complex.I / 4) = ↑Real.pi * Complex.I by push_cast; ring,
        Complex.exp_pi_mul_I]
  have hH_top : H = ⊤ := by
    rw [eq_top_iff, ← SL2Z_generated, Subgroup.closure_le]
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl
    · exact hS_mem
    · exact hT_mem
  have : γ ∈ H := by rw [hH_top]; trivial
  exact this

lemma exists_SL2Z_upper_tri (P : Matrix (Fin 2) (Fin 2) ℤ) (hdet : 0 < P.det) :
    ∃ (σ : SL(2, ℤ)) (a b d : ℤ), 0 < a ∧ 0 < d ∧
      P = (σ : Matrix (Fin 2) (Fin 2) ℤ) * !![a, b; 0, d] := by
  have aux : ∀ n : ℕ, ∀ M : Matrix (Fin 2) (Fin 2) ℤ, 0 < M.det → (M 1 0).natAbs ≤ n →
      ∃ (σ : SL(2, ℤ)) (a b d : ℤ), 0 < a ∧ 0 < d ∧
        M = (σ : Matrix (Fin 2) (Fin 2) ℤ) * !![a, b; 0, d] := by
    intro n
    induction n with
    | zero =>
      intro M hM hc0_le
      have hc0 : M 1 0 = 0 := by omega
      have hMd : M 0 0 * M 1 1 = M.det := by
        rw [Matrix.det_fin_two, hc0, mul_zero, sub_zero]
      by_cases ha : 0 < M 0 0
      · have hd : 0 < M 1 1 := by nlinarith
        refine ⟨1, M 0 0, M 0 1, M 1 1, ha, hd, ?_⟩
        ext i j; fin_cases i <;> fin_cases j <;> simp [hc0]
      · have ha0 : M 0 0 ≠ 0 := fun h => by rw [h, zero_mul] at hMd; linarith
        have haneg : M 0 0 < 0 := by omega
        have hdneg : M 1 1 < 0 := by nlinarith
        refine ⟨-1, -M 0 0, -M 0 1, -M 1 1, by omega, by omega, ?_⟩
        rw [SL2Z_coe_neg_one]
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hc0]
    | succ n ih =>
      intro M hM hc_le
      by_cases hle : (M 1 0).natAbs ≤ n
      · exact ih M hM hle
      · have hcnz : M 1 0 ≠ 0 := by omega
        obtain ⟨k, hk⟩ := near_int_div (M 0 0) (M 1 0) hcnz
        let M' : Matrix (Fin 2) (Fin 2) ℤ :=
          (ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ) * ((T_zpow_mat (-k) : Matrix (Fin 2) (Fin 2) ℤ) * M)
        have hM'_det : 0 < M'.det := by
          dsimp only [M']
          rw [Matrix.det_mul, Matrix.det_mul, ModularGroup.S.det_coe,
            (T_zpow_mat (-k)).det_coe, one_mul, one_mul]
          exact hM
        have hM'_c : M' 1 0 = M 0 0 - k * M 1 0 := by
          have hSmat : (ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ) = !![0, -1; 1, 0] := by
            ext i j; fin_cases i <;> fin_cases j <;> decide
          dsimp only [M']
          rw [hSmat]
          simp only [Matrix.mul_apply, Fin.sum_univ_two, T_zpow_mat, Matrix.of_apply,
            Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
          ring
        have hM'_abs : (M' 1 0).natAbs ≤ n := by rw [hM'_c]; omega
        obtain ⟨σ', a, b, d, ha, hd, hM'_eq⟩ := ih M' hM'_det hM'_abs
        refine ⟨T_zpow_mat k * (ModularGroup.S⁻¹ * σ'), a, b, d, ha, hd, ?_⟩
        have hTinv : (T_zpow_mat k : Matrix (Fin 2) (Fin 2) ℤ) *
            (T_zpow_mat (-k) : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
          have h1 : T_zpow_mat k * T_zpow_mat (-k) = 1 := by
            rw [← T_zpow_mat_eq, ← T_zpow_mat_eq, ← _root_.zpow_add, add_neg_cancel, zpow_zero]
          change ((T_zpow_mat k * T_zpow_mat (-k) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
            ((1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)
          rw [h1]
        have hSinv : ((ModularGroup.S⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
            (ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
          change (((ModularGroup.S⁻¹ * ModularGroup.S : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) =
            ((1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)
          rw [inv_mul_cancel]
        calc M = 1 * M := (one_mul M).symm
          _ = ((T_zpow_mat k : Matrix (Fin 2) (Fin 2) ℤ) * (T_zpow_mat (-k) : Matrix (Fin 2) (Fin 2) ℤ)) * M := by
              rw [hTinv]
          _ = (T_zpow_mat k : Matrix (Fin 2) (Fin 2) ℤ) *
                (((ModularGroup.S⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
                  (ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ)) *
                ((T_zpow_mat (-k) : Matrix (Fin 2) (Fin 2) ℤ) * M) := by
              rw [hSinv, mul_one, mul_assoc]
          _ = (T_zpow_mat k : Matrix (Fin 2) (Fin 2) ℤ) *
                (((ModularGroup.S⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * M') := by
              simp only [M', mul_assoc]
          _ = (((T_zpow_mat k * (ModularGroup.S⁻¹ * σ') : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) *
                !![a, b; 0, d] := by
              rw [hM'_eq]
              change (T_zpow_mat k : Matrix (Fin 2) (Fin 2) ℤ) *
                  (((ModularGroup.S⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
                    ((σ' : Matrix (Fin 2) (Fin 2) ℤ) * !![a, b; 0, d])) =
                ((T_zpow_mat k : Matrix (Fin 2) (Fin 2) ℤ) *
                  (((ModularGroup.S⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
                    (σ' : Matrix (Fin 2) (Fin 2) ℤ))) * !![a, b; 0, d]
              simp only [mul_assoc]
  exact aux (P 1 0).natAbs P hdet le_rfl

lemma mat_denom_ne_zero (P : Matrix (Fin 2) (Fin 2) ℤ) (hdet : 0 < P.det) (τ : ℍ) :
    (P 1 0 : ℂ) * (τ : ℂ) + (P 1 1 : ℂ) ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
    add_zero, Complex.zero_im] at him
  have hc0 : P 1 0 = 0 := by
    by_contra hnz
    have hτ0 : τ.im = 0 := (mul_eq_zero.mp him).resolve_left (Int.cast_ne_zero.mpr hnz)
    linarith [τ.im_pos]
  rw [hc0, Int.cast_zero, zero_mul, zero_add] at h
  have hd0 : P 1 1 = 0 := Int.cast_eq_zero.mp h
  rw [Matrix.det_fin_two, hc0, hd0, mul_zero, mul_zero, sub_zero] at hdet
  exact lt_irrefl 0 hdet

lemma mat_act_im_pos (P : Matrix (Fin 2) (Fin 2) ℤ) (hdet : 0 < P.det) (τ : ℍ) :
    0 < (((P 0 0 : ℂ) * (τ : ℂ) + (P 0 1 : ℂ)) /
      ((P 1 0 : ℂ) * (τ : ℂ) + (P 1 1 : ℂ))).im := by
  have hdne := mat_denom_ne_zero P hdet τ
  rw [Complex.div_im]
  have hτre : ((τ : ℂ)).im = τ.im := rfl
  have hnum : (((P 0 0 : ℂ) * (τ : ℂ) + (P 0 1 : ℂ)).im *
      ((P 1 0 : ℂ) * (τ : ℂ) + (P 1 1 : ℂ)).re -
      ((P 0 0 : ℂ) * (τ : ℂ) + (P 0 1 : ℂ)).re *
      ((P 1 0 : ℂ) * (τ : ℂ) + (P 1 1 : ℂ)).im) = (P.det : ℝ) * τ.im := by
    rw [Matrix.det_fin_two]
    simp only [Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re,
      Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero, sub_zero]
    push_cast
    rw [hτre]
    ring
  rw [← sub_div, hnum]
  exact div_pos (mul_pos (Int.cast_pos.mpr hdet) τ.im_pos) (Complex.normSq_pos.mpr hdne)

def matAct (P : Matrix (Fin 2) (Fin 2) ℤ) (hdet : 0 < P.det) (τ : ℍ) : ℍ :=
  ⟨((P 0 0 : ℂ) * (τ : ℂ) + (P 0 1 : ℂ)) / ((P 1 0 : ℂ) * (τ : ℂ) + (P 1 1 : ℂ)),
    mat_act_im_pos P hdet τ⟩

lemma matAct_SL2Z (γ : SL(2, ℤ)) (τ : ℍ) :
    matAct (γ : Matrix (Fin 2) (Fin 2) ℤ) (by rw [γ.det_coe]; norm_num) τ = γ • τ := by
  ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  rfl

lemma matAct_mul (P Q : Matrix (Fin 2) (Fin 2) ℤ) (hP : 0 < P.det) (hQ : 0 < Q.det) (τ : ℍ) :
    matAct (P * Q) (by rw [Matrix.det_mul]; exact mul_pos hP hQ) τ =
      matAct P hP (matAct Q hQ τ) := by
  ext
  change (((P * Q) 0 0 : ℂ) * (τ : ℂ) + ((P * Q) 0 1 : ℂ)) /
      (((P * Q) 1 0 : ℂ) * (τ : ℂ) + ((P * Q) 1 1 : ℂ)) =
    ((P 0 0 : ℂ) * (((Q 0 0 : ℂ) * (τ : ℂ) + (Q 0 1 : ℂ)) /
      ((Q 1 0 : ℂ) * (τ : ℂ) + (Q 1 1 : ℂ))) + (P 0 1 : ℂ)) /
    ((P 1 0 : ℂ) * (((Q 0 0 : ℂ) * (τ : ℂ) + (Q 0 1 : ℂ)) /
      ((Q 1 0 : ℂ) * (τ : ℂ) + (Q 1 1 : ℂ))) + (P 1 1 : ℂ))
  have hQne := mat_denom_ne_zero Q hQ τ
  have hPQne := mat_denom_ne_zero (P * Q) (by rw [Matrix.det_mul]; exact mul_pos hP hQ) τ
  have hPne := mat_denom_ne_zero P hP (matAct Q hQ τ)
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul]
  field_simp [hQne]
  ring

lemma norm_jacobiTheta_matAct_le (P : Matrix (Fin 2) (Fin 2) ℤ) (hdet : 0 < P.det) :
    ∃ C A : ℝ, 0 ≤ C ∧ 0 < A ∧ ∀ τ : ℍ, A ≤ τ.im →
      ‖jacobiTheta (matAct P hdet τ : ℂ)‖ ≤
        C * ‖(P 1 0 : ℂ) * (τ : ℂ) + (P 1 1 : ℂ)‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨B, hB0, hB⟩ := norm_jacobiTheta_le_of_im_ge (c := (1 / 4 : ℝ)) (by norm_num)
  have hΘ4_bdd : ∀ j : Fin 3, ∀ z : ℍ, 1 ≤ z.im → ‖Θ4 j z‖ ≤ (2 * B) ^ 4 := by
    intro j z hz
    have hzim : 1 ≤ (z : ℂ).im := hz
    have h14 : (1 / 4 : ℝ) ≤ (z : ℂ).im := by linarith
    have h14p : (1 / 4 : ℝ) ≤ ((z : ℂ) + 1).im := by simp; linarith
    have h14d : (1 / 4 : ℝ) ≤ ((z : ℂ) / 4).im := by simp; linarith
    have h3 : ‖θ₃ z‖ ≤ 2 * B := (hB z h14).trans (by linarith)
    have h4 : ‖θ₄ z‖ ≤ 2 * B := (hB _ h14p).trans (by linarith)
    have h2 : ‖θ₂ z‖ ≤ 2 * B := by
      calc ‖jacobiTheta ((z : ℂ) / 4) - jacobiTheta (z : ℂ)‖
          ≤ ‖jacobiTheta ((z : ℂ) / 4)‖ + ‖jacobiTheta (z : ℂ)‖ := norm_sub_le _ _
        _ ≤ B + B := add_le_add (hB _ h14d) (hB _ h14)
        _ = 2 * B := by ring
    fin_cases j
    · simpa [Θ4, norm_pow] using pow_le_pow_left₀ (norm_nonneg _) h3 4
    · simpa [Θ4, norm_pow] using pow_le_pow_left₀ (norm_nonneg _) h4 4
    · simpa [Θ4, norm_pow] using pow_le_pow_left₀ (norm_nonneg _) h2 4
  obtain ⟨σ, a, b, d, ha, hd, hPeq⟩ := exists_SL2Z_upper_tri P hdet
  obtain ⟨p, ε, hε, hσ⟩ := Θ4_SL2Z_perm σ
  let U : Matrix (Fin 2) (Fin 2) ℤ := !![a, b; 0, d]
  have hUdet : 0 < U.det := by rw [Matrix.det_fin_two]; simp [U]; exact mul_pos ha hd
  have hσdet : 0 < (σ : Matrix (Fin 2) (Fin 2) ℤ).det := by rw [σ.det_coe]; norm_num
  have hApos : 0 < max 1 ((d : ℝ) / a) := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let M₀ : ℝ := (2 * B) ^ 4
  have hM0 : 0 ≤ M₀ := pow_nonneg (mul_nonneg (by norm_num) hB0) 4
  let C : ℝ := (M₀ / (d : ℝ) ^ 2) ^ (1 / 4 : ℝ)
  refine ⟨C, max 1 ((d : ℝ) / a), Real.rpow_nonneg (div_nonneg hM0 (sq_nonneg _)) _, hApos, fun τ hτ => ?_⟩
  let z : ℍ := matAct U hUdet τ
  have hz_im : 1 ≤ z.im := by
    have hzval : (z : ℂ) = ((a : ℂ) * (τ : ℂ) + (b : ℂ)) / (d : ℂ) := by
      simp [z, matAct, U]
    have hzim_eq : z.im = ((a : ℝ) * τ.im) / (d : ℝ) := by
      rw [show z.im = (z : ℂ).im from rfl, hzval, show (d : ℂ) = ((d : ℝ) : ℂ) by norm_cast,
        Complex.div_ofReal_im]
      simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
        add_zero]
      rfl
    rw [hzim_eq, le_div_iff₀ (Int.cast_pos.mpr hd)]
    have hτda : (d : ℝ) / a ≤ τ.im := (le_max_right 1 _).trans hτ
    calc (1 : ℝ) * (d : ℝ) = (a : ℝ) * ((d : ℝ) / a) := by
          field_simp [ne_of_gt (Int.cast_pos.mpr ha)]
      _ ≤ (a : ℝ) * τ.im := mul_le_mul_of_nonneg_left hτda (le_of_lt (Int.cast_pos.mpr ha))
  have hact_eq : matAct P hdet τ = σ • z := by
    have heq := matAct_mul (σ : Matrix (Fin 2) (Fin 2) ℤ) U hσdet hUdet τ
    have h1 : matAct P hdet τ = matAct ((σ : Matrix (Fin 2) (Fin 2) ℤ) * U)
        (by rw [Matrix.det_mul]; exact mul_pos hσdet hUdet) τ := by
      ext
      simp only [matAct, UpperHalfPlane.coe_mk, hPeq, U]
    rw [h1, heq, matAct_SL2Z]
  have hden_eq : (P 1 0 : ℂ) * (τ : ℂ) + (P 1 1 : ℂ) =
      (d : ℂ) * ((σ 1 0 : ℂ) * (z : ℂ) + (σ 1 1 : ℂ)) := by
    have hd0 : (d : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt hd)
    have hzval : (z : ℂ) = ((a : ℂ) * (τ : ℂ) + (b : ℂ)) / (d : ℂ) := by
      simp [z, matAct, U]
    have hP10 : (P 1 0 : ℂ) = (σ 1 0 : ℂ) * (a : ℂ) := by
      rw [hPeq]; simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hP11 : (P 1 1 : ℂ) = (σ 1 0 : ℂ) * (b : ℂ) + (σ 1 1 : ℂ) * (d : ℂ) := by
      rw [hPeq]; simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [hP10, hP11, hzval]
    field_simp [hd0]
    ring
  have h4 := hσ 0 z
  rw [slash_SL2Z_apply] at h4
  have hθ0 : (Θ4 0 (σ • z)) = (jacobiTheta (matAct P hdet τ : ℂ)) ^ 4 := by
    simp [Θ4, θ₃, hact_eq]
  have hdenσ_ne : (σ 1 0 : ℂ) * (z : ℂ) + (σ 1 1 : ℂ) ≠ 0 :=
    mat_denom_ne_zero (σ : Matrix (Fin 2) (Fin 2) ℤ) hσdet z
  have h4_rearr : (jacobiTheta (matAct P hdet τ : ℂ)) ^ 4 =
      ((σ 1 0 : ℂ) * (z : ℂ) + (σ 1 1 : ℂ)) ^ 2 * (ε 0 * Θ4 (p 0) z) := by
    rw [← hθ0, ← h4, ← mul_assoc]
    have hp2 : ((σ 1 0 : ℂ) * (z : ℂ) + (σ 1 1 : ℂ)) ^ (2 : ℤ) *
        ((σ 1 0 : ℂ) * (z : ℂ) + (σ 1 1 : ℂ)) ^ (-2 : ℤ) = 1 := by
      rw [← zpow_add₀ hdenσ_ne, add_neg_cancel, zpow_zero]
    rw [show ((σ 1 0 : ℂ) * (z : ℂ) + (σ 1 1 : ℂ)) ^ 2 =
        ((σ 1 0 : ℂ) * (z : ℂ) + (σ 1 1 : ℂ)) ^ (2 : ℤ) by norm_cast, hp2, one_mul]
  have hnorm4 : ‖jacobiTheta (matAct P hdet τ : ℂ)‖ ^ 4 ≤
      (M₀ / (d : ℝ) ^ 2) * ‖(P 1 0 : ℂ) * (τ : ℂ) + (P 1 1 : ℂ)‖ ^ 2 := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := Int.cast_pos.mpr hd
    have hden_norm : ‖(σ 1 0 : ℂ) * (z : ℂ) + (σ 1 1 : ℂ)‖ =
        ‖(P 1 0 : ℂ) * (τ : ℂ) + (P 1 1 : ℂ)‖ / (d : ℝ) := by
      rw [hden_eq, norm_mul, Complex.norm_intCast, abs_of_pos (by exact_mod_cast hd_pos)]
      field_simp [ne_of_gt hd_pos]
    calc ‖jacobiTheta (matAct P hdet τ : ℂ)‖ ^ 4
        = ‖(jacobiTheta (matAct P hdet τ : ℂ)) ^ 4‖ := (norm_pow _ 4).symm
      _ = ‖(σ 1 0 : ℂ) * (z : ℂ) + (σ 1 1 : ℂ)‖ ^ 2 * (‖ε 0‖ * ‖Θ4 (p 0) z‖) := by
          rw [h4_rearr, norm_mul, norm_pow, norm_mul]
      _ ≤ (‖(P 1 0 : ℂ) * (τ : ℂ) + (P 1 1 : ℂ)‖ / (d : ℝ)) ^ 2 * (1 * M₀) := by
          rw [hden_norm, hε 0]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hΘ4_bdd (p 0) z hz_im) (by norm_num))
            (sq_nonneg _)
      _ = (M₀ / (d : ℝ) ^ 2) * ‖(P 1 0 : ℂ) * (τ : ℂ) + (P 1 1 : ℂ)‖ ^ 2 := by ring
  have h14pow : ‖jacobiTheta (matAct P hdet τ : ℂ)‖ =
      (‖jacobiTheta (matAct P hdet τ : ℂ)‖ ^ 4) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_natCast ‖jacobiTheta _‖ 4, ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  rw [h14pow]
  calc (‖jacobiTheta (matAct P hdet τ : ℂ)‖ ^ 4) ^ (1 / 4 : ℝ)
      ≤ ((M₀ / (d : ℝ) ^ 2) * ‖(P 1 0 : ℂ) * (τ : ℂ) + (P 1 1 : ℂ)‖ ^ 2) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (pow_nonneg (norm_nonneg _) 4) hnorm4 (by norm_num)
    _ = C * (‖(P 1 0 : ℂ) * (τ : ℂ) + (P 1 1 : ℂ)‖ ^ 2) ^ (1 / 4 : ℝ) :=
        Real.mul_rpow (div_nonneg hM0 (sq_nonneg _)) (sq_nonneg _)
    _ = C * ‖(P 1 0 : ℂ) * (τ : ℂ) + (P 1 1 : ℂ)‖ ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast ‖_‖ 2, ← Real.rpow_mul (norm_nonneg _)]
        norm_num

lemma upper_tri_factor_bound
    (M : Matrix (Fin 2) (Fin 2) ℤ) (hM0 : 0 < M 0 0) (hMd : 0 < M 1 1) (hMc : M 1 0 = 0)
    (isB : Bool) (γ : SL(2, ℤ)) :
    ∃ C A : ℝ, 0 ≤ C ∧ 0 < A ∧ ∀ τ : ℍ, A ≤ τ.im →
      ‖(if isB then B_fun else A_fun) (matAct M (by rw [Matrix.det_fin_two, hMc]; simp; exact mul_pos hM0 hMd) (γ • τ))‖ ≤
        C * ‖(γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)‖ ^ (1 / 2 : ℝ) := by
  let K : Matrix (Fin 2) (Fin 2) ℤ := if isB then !![2, 1; 0, 1] else !![2, 0; 0, 1]
  have hKdet : 0 < K.det := by cases isB <;> simp [K, Matrix.det_fin_two]
  have hMdet : 0 < M.det := by rw [Matrix.det_fin_two, hMc]; simp; exact mul_pos hM0 hMd
  have hγdet : 0 < (γ : Matrix (Fin 2) (Fin 2) ℤ).det := by rw [γ.det_coe]; norm_num
  let P : Matrix (Fin 2) (Fin 2) ℤ := K * (M * (γ : Matrix (Fin 2) (Fin 2) ℤ))
  have hPdet : 0 < P.det := by
    dsimp only [P]
    rw [Matrix.det_mul, Matrix.det_mul]; exact mul_pos hKdet (mul_pos hMdet hγdet)
  obtain ⟨C₀, A, hC₀, hA, hbdd⟩ := norm_jacobiTheta_matAct_le P hPdet
  have hfun_eq : ∀ τ : ℍ,
      (if isB then B_fun else A_fun) (matAct M hMdet (γ • τ)) =
        jacobiTheta (matAct P hPdet τ : ℂ) := by
    intro τ
    have hact : matAct P hPdet τ = matAct K hKdet (matAct M hMdet (γ • τ)) := by
      rw [← matAct_SL2Z γ τ]
      have hMγdet : 0 < (M * (γ : Matrix (Fin 2) (Fin 2) ℤ)).det := by
        rw [Matrix.det_mul]; exact mul_pos hMdet hγdet
      have h1 : matAct P hPdet τ = matAct (K * (M * (γ : Matrix (Fin 2) (Fin 2) ℤ)))
          (by rw [Matrix.det_mul]; exact mul_pos hKdet hMγdet) τ := by
        ext; rfl
      rw [h1, matAct_mul K (M * (γ : Matrix (Fin 2) (Fin 2) ℤ)) hKdet hMγdet τ,
        matAct_mul M (γ : Matrix (Fin 2) (Fin 2) ℤ) hMdet hγdet τ]
    cases isB
    · change A_fun (matAct M hMdet (γ • τ)) = jacobiTheta (matAct P hPdet τ : ℂ)
      rw [hact, A_fun]
      congr 1
      simp [matAct, K]
    · change B_fun (matAct M hMdet (γ • τ)) = jacobiTheta (matAct P hPdet τ : ℂ)
      rw [hact, B_fun]
      congr 1
      simp [matAct, K]
  have hden_eq : ∀ τ : ℍ, (P 1 0 : ℂ) * (τ : ℂ) + (P 1 1 : ℂ) =
      (M 1 1 : ℂ) * ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) := by
    intro τ
    have hK10 : K 1 0 = 0 := by cases isB <;> rfl
    have hK11 : K 1 1 = 1 := by cases isB <;> rfl
    have hP10 : (P 1 0 : ℂ) = (M 1 1 : ℂ) * (γ 1 0 : ℂ) := by
      simp [P, Matrix.mul_apply, Fin.sum_univ_two, hK10, hK11, hMc]
    have hP11 : (P 1 1 : ℂ) = (M 1 1 : ℂ) * (γ 1 1 : ℂ) := by
      simp [P, Matrix.mul_apply, Fin.sum_univ_two, hK10, hK11, hMc]
    rw [hP10, hP11]; ring
  let d : ℝ := (M 1 1 : ℝ)
  have hd_pos : 0 < d := Int.cast_pos.mpr hMd
  refine ⟨C₀ * d ^ (1 / 2 : ℝ), A, mul_nonneg hC₀ (Real.rpow_nonneg (le_of_lt hd_pos) _), hA,
    fun τ hτ => ?_⟩
  rw [hfun_eq τ]
  calc ‖jacobiTheta (matAct P hPdet τ : ℂ)‖
      ≤ C₀ * ‖(P 1 0 : ℂ) * (τ : ℂ) + (P 1 1 : ℂ)‖ ^ (1 / 2 : ℝ) := hbdd τ hτ
    _ = C₀ * (d * ‖(γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)‖) ^ (1 / 2 : ℝ) := by
        rw [hden_eq, norm_mul, Complex.norm_intCast, abs_of_pos hd_pos]
    _ = (C₀ * d ^ (1 / 2 : ℝ)) * ‖(γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)‖ ^ (1 / 2 : ℝ) := by
        rw [Real.mul_rpow (le_of_lt hd_pos) (norm_nonneg _), mul_assoc]

lemma isBoundedAtImInfty_slash_of_bound {k : ℤ} {f : ℍ → ℂ} {γ : SL(2, ℤ)}
    {C A : ℝ} (_hC : 0 ≤ C)
    (hA : ∀ τ : ℍ, A ≤ τ.im → ‖f (γ • τ)‖ ≤ C * ‖(γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)‖ ^ (k : ℝ)) :
    IsBoundedAtImInfty (f ∣[k] γ) := by
  rw [UpperHalfPlane.isBoundedAtImInfty_iff]
  refine ⟨C, A, fun τ hτ => ?_⟩
  rw [slash_SL2Z_apply, norm_mul, norm_zpow]
  have hγdet : 0 < (γ : Matrix (Fin 2) (Fin 2) ℤ).det := by rw [γ.det_coe]; norm_num
  have hden0 : (γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ) ≠ 0 :=
    mat_denom_ne_zero (γ : Matrix (Fin 2) (Fin 2) ℤ) hγdet τ
  have hden_pos : 0 < ‖(γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)‖ := norm_pos_iff.mpr hden0
  calc ‖(γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)‖ ^ (-k) * ‖f (γ • τ)‖
      ≤ ‖(γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)‖ ^ (-k) *
          (C * ‖(γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)‖ ^ (k : ℝ)) :=
        mul_le_mul_of_nonneg_left (hA τ hτ) (zpow_nonneg (norm_nonneg _) _)
    _ = C * (‖(γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)‖ ^ ((-k : ℤ) : ℝ) *
          ‖(γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)‖ ^ (k : ℝ)) := by
        rw [← Real.rpow_intCast _ (-k)]; ring
    _ = C * ‖(γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)‖ ^ (((-k : ℤ) : ℝ) + (k : ℝ)) := by
        rw [← Real.rpow_add hden_pos]
    _ = C := by
        rw [Int.cast_neg, neg_add_cancel, Real.rpow_zero, mul_one]

lemma isBoundedAtImInfty_add {f g : ℍ → ℂ}
    (hf : IsBoundedAtImInfty f) (hg : IsBoundedAtImInfty g) :
    IsBoundedAtImInfty (f + g) := by
  rw [UpperHalfPlane.isBoundedAtImInfty_iff] at hf hg ⊢
  obtain ⟨M₁, A₁, h₁⟩ := hf
  obtain ⟨M₂, A₂, h₂⟩ := hg
  refine ⟨M₁ + M₂, max A₁ A₂, fun τ hτ => ?_⟩
  exact (norm_add_le (f τ) (g τ)).trans
    (add_le_add (h₁ τ ((le_max_left _ _).trans hτ)) (h₂ τ ((le_max_right _ _).trans hτ)))

lemma isBoundedAtImInfty_smul (c : ℂ) {f : ℍ → ℂ} (hf : IsBoundedAtImInfty f) :
    IsBoundedAtImInfty (c • f) := by
  rw [UpperHalfPlane.isBoundedAtImInfty_iff] at hf ⊢
  obtain ⟨M, A, h⟩ := hf
  refine ⟨‖c‖ * M, A, fun τ hτ => ?_⟩
  change ‖c * f τ‖ ≤ ‖c‖ * M
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (h τ hτ) (norm_nonneg _)

lemma isBoundedAtImInfty_sum {ι : Type*} (s : Finset ι) (F : ι → ℍ → ℂ)
    (hF : ∀ i ∈ s, IsBoundedAtImInfty (F i)) :
    IsBoundedAtImInfty (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [UpperHalfPlane.isBoundedAtImInfty_iff]
    exact ⟨0, 0, fun _ _ => by simp⟩
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isBoundedAtImInfty_add (hF a (Finset.mem_insert_self _ _))
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

def A4_mf : ModularForm Γ₀4 2 :=
  mkModularForm_Gamma04 ⟨1, rfl⟩ (fun τ => (A_fun τ) ^ 4)
    (fun τ => by rw [A_fun_T])
    (fun τ => by
      rw [A_fun_V, mul_pow]
      have h4ne : (4 : ℂ) * (τ : ℂ) + 1 ≠ 0 := fun h => by
        have := congrArg Complex.im h; simp at this; linarith [τ.im_pos]
      rw [cpow_half_pow_four h4ne, show ((4 * (τ : ℂ) + 1) ^ (2 : ℤ)) = (4 * (τ : ℂ) + 1) ^ 2 by norm_cast])
    (fun τ => (mdiff_A_fun τ).pow 4)
    (fun γ => by
      obtain ⟨C, A, hC, _, hbdd⟩ := upper_tri_factor_bound (1 : Matrix (Fin 2) (Fin 2) ℤ)
        (by decide) (by decide) (by decide) false γ
      refine isBoundedAtImInfty_slash_of_bound (k := 2) (A := A) (pow_nonneg hC 4) fun τ hτ => ?_
      have hact : matAct (1 : Matrix (Fin 2) (Fin 2) ℤ) (by decide) (γ • τ) = γ • τ := by
        ext; simp [matAct]
      have hb := hbdd τ hτ
      simp only [Bool.false_eq_true, ↓reduceIte, hact] at hb
      calc ‖(A_fun (γ • τ)) ^ 4‖ = ‖A_fun (γ • τ)‖ ^ 4 := norm_pow _ 4
        _ ≤ (C * ‖(γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)‖ ^ (1 / 2 : ℝ)) ^ 4 :=
          pow_le_pow_left₀ (norm_nonneg _) hb 4
        _ = C ^ 4 * (‖(γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)‖ ^ (1 / 2 : ℝ)) ^ 4 := mul_pow _ _ _
        _ = C ^ 4 * ‖(γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)‖ ^ ((2 : ℤ) : ℝ) := by
          congr 1
          rw [← Real.rpow_natCast (_ ^ (1 / 2 : ℝ)) 4, ← Real.rpow_mul (norm_nonneg _)]
          norm_num)

def B4_mf : ModularForm Γ₀4 2 :=
  mkModularForm_Gamma04 ⟨1, rfl⟩ (fun τ => (B_fun τ) ^ 4)
    (fun τ => by rw [B_fun_T])
    (fun τ => by
      rw [B_fun_V, mul_pow, mul_pow]
      have h4ne : (4 : ℂ) * (τ : ℂ) + 1 ≠ 0 := fun h => by
        have := congrArg Complex.im h; simp at this; linarith [τ.im_pos]
      have hI4 : (-Complex.I) ^ 4 = 1 := by
        calc (-Complex.I) ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
          _ = (-1) ^ 2 := by rw [Complex.I_sq]
          _ = 1 := by norm_num
      rw [hI4, one_mul, cpow_half_pow_four h4ne,
        show ((4 * (τ : ℂ) + 1) ^ (2 : ℤ)) = (4 * (τ : ℂ) + 1) ^ 2 by norm_cast])
    (fun τ => (mdiff_B_fun τ).pow 4)
    (fun γ => by
      obtain ⟨C, A, hC, _, hbdd⟩ := upper_tri_factor_bound (1 : Matrix (Fin 2) (Fin 2) ℤ)
        (by decide) (by decide) (by decide) true γ
      refine isBoundedAtImInfty_slash_of_bound (k := 2) (A := A) (pow_nonneg hC 4) fun τ hτ => ?_
      have hact : matAct (1 : Matrix (Fin 2) (Fin 2) ℤ) (by decide) (γ • τ) = γ • τ := by
        ext; simp [matAct]
      have hb := hbdd τ hτ
      simp only [↓reduceIte, hact] at hb
      calc ‖(B_fun (γ • τ)) ^ 4‖ = ‖B_fun (γ • τ)‖ ^ 4 := norm_pow _ 4
        _ ≤ (C * ‖(γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)‖ ^ (1 / 2 : ℝ)) ^ 4 :=
          pow_le_pow_left₀ (norm_nonneg _) hb 4
        _ = C ^ 4 * (‖(γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)‖ ^ (1 / 2 : ℝ)) ^ 4 := mul_pow _ _ _
        _ = C ^ 4 * ‖(γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)‖ ^ ((2 : ℤ) : ℝ) := by
          congr 1
          rw [← Real.rpow_natCast (_ ^ (1 / 2 : ℝ)) 4, ← Real.rpow_mul (norm_nonneg _)]
          norm_num)

def sqFib (m : ℕ) : Finset ℤ :=
  (Finset.Icc (-(m : ℤ)) (m : ℤ)).filter (fun j => j.natAbs ^ 2 = m)

lemma mem_sqFib {m : ℕ} {j : ℤ} : j ∈ sqFib m ↔ j.natAbs ^ 2 = m := by
  simp only [sqFib, Finset.mem_filter, Finset.mem_Icc, and_iff_right_iff_imp]
  intro h
  have hle : j.natAbs ≤ j.natAbs ^ 2 := by
    cases hz : j.natAbs with
    | zero => simp
    | succ k => nlinarith
  omega

lemma sqFib_disjoint {m n : ℕ} (h : m ≠ n) : Disjoint (sqFib m) (sqFib n) := by
  rw [Finset.disjoint_left]
  intro j hm hn
  rw [mem_sqFib] at hm hn
  exact h (hm.symm.trans hn)

def aZ (m : ℕ) : ℤ := ∑ _j ∈ sqFib m, (1 : ℤ)
def bZ (m : ℕ) : ℤ := ∑ j ∈ sqFib m, (-1 : ℤ) ^ j.natAbs

lemma norm_aZ_le (m : ℕ) : ‖(aZ m : ℂ)‖ ≤ 2 * (m : ℝ) + 1 := by
  have hcard : (sqFib m).card ≤ 2 * m + 1 := by
    calc (sqFib m).card ≤ (Finset.Icc (-(m : ℤ)) (m : ℤ)).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
      _ = 2 * m + 1 := by rw [Int.card_Icc]; omega
  have ha : aZ m = ((sqFib m).card : ℤ) := by simp [aZ]
  rw [ha, Complex.norm_intCast]
  push_cast
  have hreal : ((sqFib m).card : ℝ) ≤ (2 * m + 1 : ℕ) := by exact_mod_cast hcard
  simpa using hreal

lemma norm_bZ_le (m : ℕ) : ‖(bZ m : ℂ)‖ ≤ 2 * (m : ℝ) + 1 := by
  have hcard : (sqFib m).card ≤ 2 * m + 1 := by
    calc (sqFib m).card ≤ (Finset.Icc (-(m : ℤ)) (m : ℤ)).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
      _ = 2 * m + 1 := by rw [Int.card_Icc]; omega
  have hb : |bZ m| ≤ ((sqFib m).card : ℤ) := by
    calc |bZ m| = |∑ j ∈ sqFib m, (-1 : ℤ) ^ j.natAbs| := rfl
      _ ≤ ∑ j ∈ sqFib m, |(-1 : ℤ) ^ j.natAbs| := Finset.abs_sum_le_sum_abs _ _
      _ = ((sqFib m).card : ℤ) := by simp
  rw [Complex.norm_intCast]
  have h1 : (|bZ m| : ℝ) ≤ (2 * m + 1 : ℕ) := by exact_mod_cast (hb.trans (by exact_mod_cast hcard))
  push_cast at h1
  simpa using h1

lemma norm_qParam_lt_one (τ : ℍ) : ‖Function.Periodic.qParam (1 : ℝ) (τ : ℂ)‖ < 1 := by
  rw [Function.Periodic.qParam, Complex.ofReal_one, div_one, Complex.norm_exp]
  have him : (2 * ↑Real.pi * Complex.I * (τ : ℂ)).re = -2 * Real.pi * τ.im := by
    simp [Complex.mul_re]
  rw [him, Real.exp_lt_one_iff]
  nlinarith [Real.pi_pos, τ.im_pos]

lemma qParam_pow_hasSum_of_tsum {w : ℤ → ℂ} {c : ℕ → ℂ} {τ : ℍ} {Sval : ℂ}
    (hsum : HasSum (fun j : ℤ => w j * (Function.Periodic.qParam (1 : ℝ) (τ : ℂ)) ^ (j.natAbs ^ 2)) Sval)
    (hc : ∀ m : ℕ, c m = ∑ j ∈ sqFib m, w j) :
    HasSum (fun m : ℕ => c m • (Function.Periodic.qParam (1 : ℝ) (τ : ℂ)) ^ m) Sval := by
  change Filter.Tendsto (fun s : Finset ℤ =>
    ∑ j ∈ s, w j * (Function.Periodic.qParam (1 : ℝ) (τ : ℂ)) ^ (j.natAbs ^ 2))
    Filter.atTop (𝓝 Sval) at hsum
  change Filter.Tendsto (fun s : Finset ℕ =>
    ∑ m ∈ s, c m • (Function.Periodic.qParam (1 : ℝ) (τ : ℂ)) ^ m)
    Filter.atTop (𝓝 Sval)
  rw [Filter.tendsto_atTop'] at hsum ⊢
  intro U hU
  obtain ⟨F, hF⟩ := hsum U hU
  refine ⟨F.image (fun j => j.natAbs ^ 2), fun M hM => ?_⟩
  let G : Finset ℤ := M.biUnion sqFib
  have hFG : F ⊆ G := by
    intro j hj
    exact Finset.mem_biUnion.mpr ⟨j.natAbs ^ 2, hM (Finset.mem_image_of_mem _ hj), mem_sqFib.mpr rfl⟩
  have hsum_eq : ∑ m ∈ M, c m • (Function.Periodic.qParam (1 : ℝ) (τ : ℂ)) ^ m =
      ∑ j ∈ G, w j * (Function.Periodic.qParam (1 : ℝ) (τ : ℂ)) ^ (j.natAbs ^ 2) := by
    dsimp only [G]
    rw [Finset.sum_biUnion (fun m _ n _ hmn => sqFib_disjoint hmn)]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hc m, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [mem_sqFib.mp hj]
  rw [hsum_eq]
  exact hF G hFG

lemma int_sq_cast_C (j : ℤ) : (j : ℂ) ^ 2 = ((j.natAbs ^ 2 : ℕ) : ℂ) := by
  have h : (j : ℤ) ^ 2 = ((j.natAbs ^ 2 : ℕ) : ℤ) := by
    rcases Int.natAbs_eq j with hj | hj
    · conv_lhs => rw [hj]
      norm_cast
    · conv_lhs => rw [hj]
      rw [neg_sq]
      norm_cast
  simpa only [Int.cast_pow, Int.cast_natCast] using congrArg (Int.cast : ℤ → ℂ) h

lemma A_fun_hasSum (τ : ℍ) :
    HasSum (fun m : ℕ => ((aZ m : ℤ) : ℂ) • (Function.Periodic.qParam (1 : ℝ) (τ : ℂ)) ^ m) (A_fun τ) := by
  refine qParam_pow_hasSum_of_tsum (w := fun _ => 1) ?_ (fun m => by simp [aZ])
  have hs := summable_jacobiTheta (by simp; exact τ.im_pos : 0 < (2 * (τ : ℂ)).im)
  have hterm : ∀ j : ℤ, Complex.exp (↑Real.pi * Complex.I * ↑j ^ 2 * (2 * (τ : ℂ))) =
      1 * (Function.Periodic.qParam (1 : ℝ) (τ : ℂ)) ^ (j.natAbs ^ 2) := by
    intro j
    rw [one_mul, Function.Periodic.qParam, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul,
      int_sq_cast_C j]
    congr 1
    push_cast
    ring
  simp_rw [← hterm]
  exact hs.hasSum

lemma B_fun_hasSum (τ : ℍ) :
    HasSum (fun m : ℕ => ((bZ m : ℤ) : ℂ) • (Function.Periodic.qParam (1 : ℝ) (τ : ℂ)) ^ m) (B_fun τ) := by
  refine qParam_pow_hasSum_of_tsum (w := fun j => ((-1 : ℤ) ^ j.natAbs : ℂ)) ?_
    (fun m => by simp [bZ])
  have hs := summable_jacobiTheta (by simp; exact τ.im_pos : 0 < (2 * (τ : ℂ) + 1).im)
  have hterm : ∀ j : ℤ, Complex.exp (↑Real.pi * Complex.I * ↑j ^ 2 * (2 * (τ : ℂ) + 1)) =
      ((-1 : ℤ) ^ j.natAbs : ℂ) * (Function.Periodic.qParam (1 : ℝ) (τ : ℂ)) ^ (j.natAbs ^ 2) := by
    intro j
    rw [Function.Periodic.qParam, Complex.ofReal_one, div_one]
    have hj_mod : j.natAbs ^ 2 % 2 = j.natAbs % 2 := by
      cases Nat.mod_two_eq_zero_or_one j.natAbs with
      | inl h => simp [pow_two, Nat.mul_mod, h]
      | inr h => simp [pow_two, Nat.mul_mod, h]
    have hj_pow : ((-1 : ℂ) ^ (j.natAbs ^ 2)) = (-1 : ℂ) ^ j.natAbs := by
      rw [← Nat.div_add_mod (j.natAbs ^ 2) 2, hj_mod, pow_add, pow_mul]
      conv_rhs => rw [← Nat.div_add_mod j.natAbs 2, pow_add, pow_mul]
      simp
    have hj_int : (j : ℂ) ^ 2 = ((j.natAbs ^ 2 : ℕ) : ℂ) := int_sq_cast_C j
    rw [hj_int, show ↑Real.pi * Complex.I * ↑(j.natAbs ^ 2) * (2 * (τ : ℂ) + 1) =
        ↑(j.natAbs ^ 2) * (2 * ↑Real.pi * Complex.I * (τ : ℂ)) +
          ↑(j.natAbs ^ 2) * (↑Real.pi * Complex.I) by ring,
      Complex.exp_add, Complex.exp_nat_mul, Complex.exp_nat_mul, Complex.exp_pi_mul_I, hj_pow]
    push_cast
    ring
  simp_rw [← hterm]
  exact hs.hasSum

def intCauchyMul (u v : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ p ∈ HasAntidiagonal.antidiagonal n, u p.1 * v p.2

def intCauchyPow4 (u : ℕ → ℤ) : ℕ → ℤ :=
  intCauchyMul (intCauchyMul u u) (intCauchyMul u u)

lemma summable_norm_linear_qParam {u : ℕ → ℤ}
    (hu : ∀ m : ℕ, ‖(u m : ℂ)‖ ≤ 2 * (m : ℝ) + 1) {x : ℂ} (hx : ‖x‖ < 1) :
    Summable (fun m : ℕ => ‖(u m : ℂ) * x ^ m‖) := by
  have h1 : Summable (fun m : ℕ => (m : ℝ) ^ 1 * ‖x‖ ^ m) :=
    summable_pow_mul_geometric_of_norm_lt_one 1 (by simpa using hx)
  have h0 : Summable (fun m : ℕ => (m : ℝ) ^ 0 * ‖x‖ ^ m) :=
    summable_pow_mul_geometric_of_norm_lt_one 0 (by simpa using hx)
  have hsum : Summable (fun m : ℕ => (2 * (m : ℝ) + 1) * ‖x‖ ^ m) := by
    simpa [add_mul, mul_assoc, pow_one, pow_zero, one_mul] using (h1.mul_left 2).add h0
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hsum
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (hu m) (pow_nonneg (norm_nonneg _) m)

lemma hasSum_intCauchyMul {u v : ℕ → ℤ} {x A B : ℂ}
    (hu : HasSum (fun m => (u m : ℂ) • x ^ m) A)
    (hv : HasSum (fun m => (v m : ℂ) • x ^ m) B)
    (hun : Summable (fun m => ‖(u m : ℂ) * x ^ m‖))
    (hvn : Summable (fun m => ‖(v m : ℂ) * x ^ m‖)) :
    HasSum (fun n => (intCauchyMul u v n : ℂ) • x ^ n) (A * B) ∧
      Summable (fun n => ‖(intCauchyMul u v n : ℂ) * x ^ n‖) := by
  let f : ℕ → ℂ := fun m => (u m : ℂ) * x ^ m
  let g : ℕ → ℂ := fun m => (v m : ℂ) * x ^ m
  have hu' : HasSum f A := by simpa only [f, smul_eq_mul] using hu
  have hv' : HasSum g B := by simpa only [g, smul_eq_mul] using hv
  have hun' : Summable (fun m => ‖f m‖) := hun
  have hvn' : Summable (fun m => ‖g m‖) := hvn
  have huv : Summable (fun p : ℕ × ℕ => f p.1 * g p.2) :=
    summable_mul_of_summable_norm hun' hvn'
  have huv_norm : Summable (fun p : ℕ × ℕ => ‖f p.1‖ * ‖g p.2‖) :=
    summable_mul_of_summable_norm hun'.norm hvn'.norm
  have htsum : (∑' m : ℕ, f m) * (∑' m : ℕ, g m) =
      ∑' n : ℕ, ∑ kl ∈ HasAntidiagonal.antidiagonal n, f kl.1 * g kl.2 :=
    hu'.summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal hv'.summable huv
  have hs_anti : Summable (fun n : ℕ => ∑ kl ∈ HasAntidiagonal.antidiagonal n, f kl.1 * g kl.2) :=
    summable_sum_mul_antidiagonal_of_summable_mul huv
  have heq : ∀ n : ℕ, ∑ kl ∈ HasAntidiagonal.antidiagonal n, f kl.1 * g kl.2 =
      (intCauchyMul u v n : ℂ) • x ^ n := by
    intro n
    unfold intCauchyMul
    rw [Int.cast_sum, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl => ?_
    rw [Int.cast_mul, ← HasAntidiagonal.mem_antidiagonal.mp hkl, pow_add]
    dsimp only [f, g]
    ring
  have htsum2 : (∑' m : ℕ, f m) * (∑' m : ℕ, g m) =
      ∑' n : ℕ, (intCauchyMul u v n : ℂ) • x ^ n := by
    rw [htsum]
    congr 1
    ext n
    exact heq n
  have hs_anti2 : Summable (fun n : ℕ => (intCauchyMul u v n : ℂ) • x ^ n) := by
    rw [show (fun n : ℕ => (intCauchyMul u v n : ℂ) • x ^ n) =
        fun n => ∑ kl ∈ HasAntidiagonal.antidiagonal n, f kl.1 * g kl.2
      from funext fun n => (heq n).symm]
    exact hs_anti
  refine ⟨?_, ?_⟩
  · rw [← hu'.tsum_eq, ← hv'.tsum_eq, htsum2]
    exact hs_anti2.hasSum
  · have hbound : Summable (fun n : ℕ => ∑ kl ∈ HasAntidiagonal.antidiagonal n, ‖f kl.1‖ * ‖g kl.2‖) :=
      summable_sum_mul_antidiagonal_of_summable_mul (f := fun m => ‖f m‖) (g := fun m => ‖g m‖) huv_norm
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hbound
    rw [← smul_eq_mul, ← heq n]
    calc ‖∑ kl ∈ HasAntidiagonal.antidiagonal n, f kl.1 * g kl.2‖
        ≤ ∑ kl ∈ HasAntidiagonal.antidiagonal n, ‖f kl.1 * g kl.2‖ := norm_sum_le _ _
      _ = ∑ kl ∈ HasAntidiagonal.antidiagonal n, ‖f kl.1‖ * ‖g kl.2‖ := by
          refine Finset.sum_congr rfl fun _ _ => norm_mul _ _

lemma hasSum_intCauchyPow4 {u : ℕ → ℤ} {x A : ℂ}
    (hu : HasSum (fun m => (u m : ℂ) • x ^ m) A)
    (hun : Summable (fun m => ‖(u m : ℂ) * x ^ m‖)) :
    HasSum (fun n => (intCauchyPow4 u n : ℂ) • x ^ n) (A ^ 4) := by
  obtain ⟨h2, hn2⟩ := hasSum_intCauchyMul hu hu hun hun
  obtain ⟨h4, _⟩ := hasSum_intCauchyMul h2 h2 hn2 hn2
  simpa only [intCauchyPow4, show (A * A) * (A * A) = A ^ 4 by ring] using h4

lemma qExpansion_coeff_A4_mf (m : ℕ) :
    PowerSeries.coeff m (qExpansion 1 A4_mf) = (intCauchyPow4 aZ m : ℂ) := by
  symm
  refine ModularFormClass.qExpansion_coeff_unique (F := ModularForm Γ₀4 2)
    (c := fun n => (intCauchyPow4 aZ n : ℂ)) (f := A4_mf)
    one_pos one_mem_strictPeriods_Gamma04 (fun τ => ?_) m
  exact hasSum_intCauchyPow4 (A_fun_hasSum τ)
    (summable_norm_linear_qParam norm_aZ_le (norm_qParam_lt_one τ))

lemma qExpansion_coeff_B4_mf (m : ℕ) :
    PowerSeries.coeff m (qExpansion 1 B4_mf) = (intCauchyPow4 bZ m : ℂ) := by
  symm
  refine ModularFormClass.qExpansion_coeff_unique (F := ModularForm Γ₀4 2)
    (c := fun n => (intCauchyPow4 bZ n : ℂ)) (f := B4_mf)
    one_pos one_mem_strictPeriods_Gamma04 (fun τ => ?_) m
  exact hasSum_intCauchyPow4 (B_fun_hasSum τ)
    (summable_norm_linear_qParam norm_bZ_le (norm_qParam_lt_one τ))

lemma aZ_cast_mod23 (m : ℕ) :
    ((aZ m : ℤ) : ZMod 23) = PowerSeries.coeff m WeiMod23.A := by
  rw [WeiMod23.A, WeiMod23.coeff_theta]
  have hfin : (∑' j : ℤ, if m = WeiMod23.sq j then (1 : ZMod 23) else 0) =
      ∑ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), if m = WeiMod23.sq j then (1 : ZMod 23) else 0 := by
    refine tsum_eq_sum fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    have hne : m ≠ WeiMod23.sq j := by
      intro heq
      have hle : j.natAbs ≤ WeiMod23.sq j := WeiMod23.abs_le_sq j
      rw [← heq] at hle
      exact hj (by omega)
    simp [hne]
  rw [hfin, aZ, sqFib, Int.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : j.natAbs ^ 2 = m
  · have hsq : m = WeiMod23.sq j := h.symm
    simp [h, hsq]
  · have hsq : m ≠ WeiMod23.sq j := fun heq => h heq.symm
    simp [h, hsq]

lemma bZ_cast_mod23 (m : ℕ) :
    ((bZ m : ℤ) : ZMod 23) = PowerSeries.coeff m WeiMod23.B := by
  rw [WeiMod23.B_sum, WeiMod23.coeff_theta]
  have hfin : (∑' j : ℤ, if m = WeiMod23.sq j then ((-1 : ZMod 23) ^ WeiMod23.sq j) else 0) =
      ∑ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
        if m = WeiMod23.sq j then ((-1 : ZMod 23) ^ WeiMod23.sq j) else 0 := by
    refine tsum_eq_sum fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    have hne : m ≠ WeiMod23.sq j := by
      intro heq
      have hle : j.natAbs ≤ WeiMod23.sq j := WeiMod23.abs_le_sq j
      rw [← heq] at hle
      exact hj (by omega)
    simp [hne]
  rw [hfin, bZ, sqFib, Int.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : j.natAbs ^ 2 = m
  · have hsq : m = WeiMod23.sq j := h.symm
    have hmod : j.natAbs % 2 = (WeiMod23.sq j) % 2 := by
      rw [WeiMod23.sq]
      cases Nat.mod_two_eq_zero_or_one j.natAbs with
      | inl hm => simp [pow_two, Nat.mul_mod, hm]
      | inr hm => simp [pow_two, Nat.mul_mod, hm]
    have hpow : (-1 : ZMod 23) ^ WeiMod23.sq j = (-1 : ZMod 23) ^ j.natAbs :=
      (WeiMod23.sign_congr hmod).symm
    simp [h, hsq, hpow]
  · have hsq : m ≠ WeiMod23.sq j := fun heq => h heq.symm
    simp [h, hsq]

lemma intCauchyMul_cast_mod23 (u v : ℕ → ℤ) (U V : PowerSeries (ZMod 23))
    (hu : ∀ m, ((u m : ℤ) : ZMod 23) = PowerSeries.coeff m U)
    (hv : ∀ m, ((v m : ℤ) : ZMod 23) = PowerSeries.coeff m V) (n : ℕ) :
    ((intCauchyMul u v n : ℤ) : ZMod 23) = PowerSeries.coeff n (U * V) := by
  rw [intCauchyMul, Int.cast_sum, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Int.cast_mul, hu p.1, hv p.2]

lemma intCauchyPow4_aZ_cast_mod23 (n : ℕ) :
    ((intCauchyPow4 aZ n : ℤ) : ZMod 23) = PowerSeries.coeff n (WeiMod23.A ^ 4) := by
  have h2 := intCauchyMul_cast_mod23 aZ aZ WeiMod23.A WeiMod23.A aZ_cast_mod23 aZ_cast_mod23
  have h4 := intCauchyMul_cast_mod23 _ _ (WeiMod23.A * WeiMod23.A) (WeiMod23.A * WeiMod23.A) h2 h2 n
  simpa only [intCauchyPow4, show (WeiMod23.A * WeiMod23.A) * (WeiMod23.A * WeiMod23.A) =
    WeiMod23.A ^ 4 by ring] using h4

lemma intCauchyPow4_bZ_cast_mod23 (n : ℕ) :
    ((intCauchyPow4 bZ n : ℤ) : ZMod 23) = PowerSeries.coeff n (WeiMod23.B ^ 4) := by
  have h2 := intCauchyMul_cast_mod23 bZ bZ WeiMod23.B WeiMod23.B bZ_cast_mod23 bZ_cast_mod23
  have h4 := intCauchyMul_cast_mod23 _ _ (WeiMod23.B * WeiMod23.B) (WeiMod23.B * WeiMod23.B) h2 h2 n
  simpa only [intCauchyPow4, show (WeiMod23.B * WeiMod23.B) * (WeiMod23.B * WeiMod23.B) =
    WeiMod23.B ^ 4 by ring] using h4

lemma cpow_half_pos_of_im_neg {w : ℂ} (hw : w.im < 0) :
    0 < (w ^ (1 / 2 : ℂ)).re ∧ (w ^ (1 / 2 : ℂ)).im < 0 := by
  have hne : w ≠ 0 := fun h => by subst h; simp at hw
  have hneg_im : 0 < (-w).im := by simp; linarith
  have hnorm_pos : 0 < ‖-w‖ := norm_pos_iff.mpr (neg_ne_zero.mpr hne)
  have hlt1 : |(-w).re| < ‖-w‖ := by
    have hsq : (-w).re ^ 2 < ‖-w‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      nlinarith
    exact (abs_lt_of_sq_lt_sq' (by simpa [sq_abs] using hsq) hnorm_pos.le).2
  have hdiv_lt : (-w).re / ‖-w‖ < 1 := (div_lt_one hnorm_pos).mpr ((le_abs_self _).trans_lt hlt1)
  have hdiv_gt : -1 < (-w).re / ‖-w‖ := (lt_div_iff₀ hnorm_pos).mpr (by linarith [neg_abs_le (-w).re])
  have harg_eq : (-w).arg = Real.arccos ((-w).re / ‖-w‖) :=
    Complex.arg_of_im_pos hneg_im
  have ha1 : 0 < (-w).arg := by rw [harg_eq, Real.arccos_pos]; exact hdiv_lt
  have ha2 : (-w).arg < Real.pi := by rw [harg_eq, Real.arccos_lt_pi]; exact hdiv_gt
  have harg_neg : (-w).arg = w.arg + Real.pi := Complex.arg_neg_eq_arg_add_pi_of_im_neg hw
  have hwa : -(Real.pi / 2) < w.arg / 2 ∧ w.arg / 2 < 0 := ⟨by linarith, by linarith⟩
  have hcos : 0 < Real.cos (w.arg / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsin : Real.sin (w.arg / 2) < 0 := by
    have hs : 0 < Real.sin (-(w.arg / 2)) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    rw [Real.sin_neg] at hs
    linarith
  have hcp : w ^ (1 / 2 : ℂ) = Complex.exp (Complex.log w * (1 / 2 : ℂ)) :=
    Complex.cpow_def_of_ne_zero hne _
  have him : (Complex.log w * (1 / 2 : ℂ)).im = w.arg / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; norm_num, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.log_im]
    ring
  rw [hcp, Complex.exp_re, Complex.exp_im, him]
  exact ⟨mul_pos (Real.exp_pos _) hcos, mul_neg_of_pos_of_neg (Real.exp_pos _) hsin⟩

lemma mul_cpow_half_eq_of_im_neg_pos {u v : ℂ} (hu : u.im < 0) (hv : 0 < v.im)
    (huv_re : (u * v).im ≠ 0 ∨ 0 < (u * v).re) :
    u ^ (1 / 2 : ℂ) * v ^ (1 / 2 : ℂ) = (u * v) ^ (1 / 2 : ℂ) := by
  have hu_ne : u ≠ 0 := fun h => by rw [h, Complex.zero_im] at hu; exact lt_irrefl 0 hu
  have hv_ne : v ≠ 0 := fun h => by rw [h, Complex.zero_im] at hv; exact lt_irrefl 0 hv
  have huv_ne : u * v ≠ 0 := mul_ne_zero hu_ne hv_ne
  obtain ⟨hur, hui⟩ := cpow_half_pos_of_im_neg hu
  obtain ⟨hvr, hvi⟩ := cpow_half_pos_of_im_pos hv
  have hlhs_re : 0 < (u ^ (1 / 2 : ℂ) * v ^ (1 / 2 : ℂ)).re := by
    rw [Complex.mul_re]
    nlinarith
  have hrhs_re : 0 < ((u * v) ^ (1 / 2 : ℂ)).re := by
    rcases huv_re with him | hre
    · rcases lt_or_gt_of_ne him with hlt | hgt
      · exact (cpow_half_pos_of_im_neg hlt).1
      · exact (cpow_half_pos_of_im_pos hgt).1
    · exact (cpow_half_re_pos_of_re_pos hre).1
  refine eq_of_sq_eq_of_re_pos (w := u * v) ?_ (cpow_half_sq huv_ne) hlhs_re hrhs_re
  rw [mul_pow, cpow_half_sq hu_ne, cpow_half_sq hv_ne]

lemma mul_cpow_half_eq_of_im_pos_pos {u v : ℂ} (hu : 0 < u.im) (hv : 0 < v.im)
    (huv : 0 < (u * v).im) :
    u ^ (1 / 2 : ℂ) * v ^ (1 / 2 : ℂ) = (u * v) ^ (1 / 2 : ℂ) := by
  have hu_ne : u ≠ 0 := fun h => by rw [h, Complex.zero_im] at hu; exact lt_irrefl 0 hu
  have hv_ne : v ≠ 0 := fun h => by rw [h, Complex.zero_im] at hv; exact lt_irrefl 0 hv
  have huv_ne : u * v ≠ 0 := mul_ne_zero hu_ne hv_ne
  obtain ⟨hur, hui⟩ := cpow_half_pos_of_im_pos hu
  obtain ⟨hvr, hvi⟩ := cpow_half_pos_of_im_pos hv
  have hw_im : 0 < (u ^ (1 / 2 : ℂ) * v ^ (1 / 2 : ℂ)).im := by
    rw [Complex.mul_im]; nlinarith
  have hw_sq_im : ((u ^ (1 / 2 : ℂ) * v ^ (1 / 2 : ℂ)) ^ 2).im = (u * v).im := by
    rw [mul_pow, cpow_half_sq hu_ne, cpow_half_sq hv_ne]
  have hw2_im : ((u ^ (1 / 2 : ℂ) * v ^ (1 / 2 : ℂ)) ^ 2).im =
      2 * (u ^ (1 / 2 : ℂ) * v ^ (1 / 2 : ℂ)).re * (u ^ (1 / 2 : ℂ) * v ^ (1 / 2 : ℂ)).im := by
    rw [pow_two, Complex.mul_im]; ring
  have hlhs_re : 0 < (u ^ (1 / 2 : ℂ) * v ^ (1 / 2 : ℂ)).re := by
    rw [hw2_im] at hw_sq_im
    nlinarith
  refine eq_of_sq_eq_of_re_pos (w := u * v) ?_ (cpow_half_sq huv_ne) hlhs_re
    (cpow_half_pos_of_im_pos huv).1
  rw [mul_pow, cpow_half_sq hu_ne, cpow_half_sq hv_ne]

lemma neg_cpow_half_eq_I_mul_of_im_neg {w : ℂ} (hw : w.im < 0) :
    (-w) ^ (1 / 2 : ℂ) = Complex.I * w ^ (1 / 2 : ℂ) := by
  have hne : w ≠ 0 := fun h => by rw [h, Complex.zero_im] at hw; exact lt_irrefl 0 hw
  have hneg_im : 0 < (-w).im := by simp; linarith
  obtain ⟨hwr, hwi⟩ := cpow_half_pos_of_im_neg hw
  have hI_re : 0 < (Complex.I * w ^ (1 / 2 : ℂ)).re := by
    simp [Complex.mul_re]; linarith
  refine eq_of_sq_eq_of_re_pos (w := -w) (cpow_half_sq (neg_ne_zero.mpr hne)) ?_
    (cpow_half_pos_of_im_pos hneg_im).1 hI_re
  rw [mul_pow, Complex.I_sq, cpow_half_sq hne]; ring

def eps4 (d : ℤ) : ℂ := if d % 4 = 1 then 1 else Complex.I

lemma eps4_one : eps4 1 = 1 := by unfold eps4; norm_num

lemma eps4_ne_zero (d : ℤ) : eps4 d ≠ 0 := by
  unfold eps4
  split_ifs <;> simp [Complex.I_ne_zero]

lemma gamma0_4_bottom_odd (γ : CongruenceSubgroup.Gamma0 4) :
    Odd ((γ : SL(2, ℤ)) 1 1) := by
  have hdet := (γ : SL(2, ℤ)).det_coe
  rw [Matrix.det_fin_two] at hdet
  have hc4 : (4 : ℤ) ∣ (γ : SL(2, ℤ)) 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp γ.prop
  rcases hc4 with ⟨c0, hc0⟩
  refine ⟨((γ : SL(2, ℤ)) 1 1 - 1) / 2, ?_⟩
  by_contra hne
  have hd2 : 2 * (((γ : SL(2, ℤ)) 1 1) / 2) = (γ : SL(2, ℤ)) 1 1 := by omega
  have hbad : 2 * ((γ : SL(2, ℤ)) 0 0 * ((γ : SL(2, ℤ)) 1 1 / 2) -
      (γ : SL(2, ℤ)) 0 1 * (2 * c0)) = 1 := by
    calc 2 * ((γ : SL(2, ℤ)) 0 0 * ((γ : SL(2, ℤ)) 1 1 / 2) - (γ : SL(2, ℤ)) 0 1 * (2 * c0))
        = (γ : SL(2, ℤ)) 0 0 * (2 * ((γ : SL(2, ℤ)) 1 1 / 2)) - (γ : SL(2, ℤ)) 0 1 * (4 * c0) := by ring
      _ = (γ : SL(2, ℤ)) 0 0 * (γ : SL(2, ℤ)) 1 1 - (γ : SL(2, ℤ)) 0 1 * (γ : SL(2, ℤ)) 1 0 := by
          rw [hd2, ← hc0]
      _ = 1 := hdet
  omega

def j_theta_sign (γ : CongruenceSubgroup.Gamma0 4) : ℤ :=
  if 0 < (γ : SL(2, ℤ)) 1 1 then 1 else -1

def j_theta_c (γ : CongruenceSubgroup.Gamma0 4) : ℤ :=
  j_theta_sign γ * (γ : SL(2, ℤ)) 1 0

def j_theta_d (γ : CongruenceSubgroup.Gamma0 4) : ℤ :=
  j_theta_sign γ * (γ : SL(2, ℤ)) 1 1

lemma j_theta_d_pos (γ : CongruenceSubgroup.Gamma0 4) : 0 < j_theta_d γ := by
  have hodd := gamma0_4_bottom_odd γ
  have hne : (γ : SL(2, ℤ)) 1 1 ≠ 0 := by
    rcases hodd with ⟨k, hk⟩; omega
  unfold j_theta_d j_theta_sign
  split_ifs with h
  · simpa using h
  · omega

lemma j_theta_d_odd (γ : CongruenceSubgroup.Gamma0 4) : Odd (j_theta_d γ).toNat := by
  have hodd := gamma0_4_bottom_odd γ
  have hpos := j_theta_d_pos γ
  rw [Nat.odd_iff]
  unfold j_theta_d j_theta_sign at hpos ⊢
  rcases hodd with ⟨k, hk⟩
  split_ifs at hpos ⊢ <;> omega

lemma j_theta_c_dvd (γ : CongruenceSubgroup.Gamma0 4) : (4 : ℤ) ∣ j_theta_c γ := by
  have hc4 : (4 : ℤ) ∣ (γ : SL(2, ℤ)) 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp γ.prop
  exact dvd_mul_of_dvd_right hc4 _

def j_theta (γ : CongruenceSubgroup.Gamma0 4) (τ : ℍ) : ℂ :=
  (eps4 (j_theta_d γ))⁻¹ * (jacobiSym (j_theta_c γ) (j_theta_d γ).toNat : ℂ) *
    ((j_theta_c γ : ℂ) * (τ : ℂ) + (j_theta_d γ : ℂ)) ^ (1 / 2 : ℂ)

def Gamma0_4_neg1 : CongruenceSubgroup.Gamma0 4 :=
  ⟨(-1 : SL(2, ℤ)), by change (((-1 : SL(2, ℤ)) 1 0 : ℤ) : ZMod 4) = 0; decide⟩

def Gamma0_4_T : CongruenceSubgroup.Gamma0 4 :=
  ⟨ModularGroup.T, by change ((ModularGroup.T 1 0 : ℤ) : ZMod 4) = 0; decide⟩

def Gamma0_4_V : CongruenceSubgroup.Gamma0 4 := ⟨V_mat, V_mat_mem⟩

lemma Gamma0_4_neg1_mul_self : Gamma0_4_neg1 * Gamma0_4_neg1 = 1 := by
  apply Subtype.ext
  ext i j
  change (((-1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
      ((-1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) i j =
    ((1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) i j
  rw [SL2Z_coe_neg_one]
  fin_cases i <;> fin_cases j <;> decide

lemma j_theta_neg (γ : CongruenceSubgroup.Gamma0 4) (τ : ℍ) :
    j_theta (Gamma0_4_neg1 * γ) τ = j_theta γ τ := by
  have hc_neg : ((Gamma0_4_neg1 * γ : CongruenceSubgroup.Gamma0 4) : SL(2, ℤ)) 1 0 =
      -((γ : SL(2, ℤ)) 1 0) := by
    change (((-1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
      ((γ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) 1 0 = _
    rw [SL2Z_coe_neg_one]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hd_neg : ((Gamma0_4_neg1 * γ : CongruenceSubgroup.Gamma0 4) : SL(2, ℤ)) 1 1 =
      -((γ : SL(2, ℤ)) 1 1) := by
    change (((-1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
      ((γ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) 1 1 = _
    rw [SL2Z_coe_neg_one]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hodd := gamma0_4_bottom_odd γ
  have hne : (γ : SL(2, ℤ)) 1 1 ≠ 0 := by rcases hodd with ⟨k, hk⟩; omega
  have hsign : j_theta_sign (Gamma0_4_neg1 * γ) = -j_theta_sign γ := by
    unfold j_theta_sign
    rw [hd_neg]
    split_ifs with h1 h2 <;> omega
  have hceq : j_theta_c (Gamma0_4_neg1 * γ) = j_theta_c γ := by
    unfold j_theta_c; rw [hsign, hc_neg]; ring
  have hdeq : j_theta_d (Gamma0_4_neg1 * γ) = j_theta_d γ := by
    unfold j_theta_d; rw [hsign, hd_neg]; ring
  unfold j_theta
  rw [hceq, hdeq]

lemma j_theta_one (τ : ℍ) : j_theta 1 τ = 1 := by
  have hc : j_theta_c 1 = 0 := by simp [j_theta_c, j_theta_sign]
  have hd : j_theta_d 1 = 1 := by simp [j_theta_d, j_theta_sign]
  have hjac : jacobiSym (0 : ℤ) 1 = 1 := jacobiSym.one_right 0
  unfold j_theta
  rw [hc, hd, eps4_one]
  norm_num [hjac]

lemma j_theta_T (τ : ℍ) : j_theta Gamma0_4_T τ = 1 := by
  have hc : j_theta_c Gamma0_4_T = 0 := by
    have hT10 : (ModularGroup.T 1 0 : ℤ) = 0 := by decide
    simp [j_theta_c, Gamma0_4_T, hT10]
  have hd : j_theta_d Gamma0_4_T = 1 := by
    have hT11 : (ModularGroup.T 1 1 : ℤ) = 1 := by decide
    simp [j_theta_d, j_theta_sign, Gamma0_4_T, hT11]
  have hjac : jacobiSym (0 : ℤ) 1 = 1 := jacobiSym.one_right 0
  unfold j_theta
  rw [hc, hd, eps4_one]
  norm_num [hjac]

lemma j_theta_V (τ : ℍ) : j_theta Gamma0_4_V τ = (4 * (τ : ℂ) + 1) ^ (1 / 2 : ℂ) := by
  have hc : j_theta_c Gamma0_4_V = 4 := by
    have hV10 : (V_mat 1 0 : ℤ) = 4 := by decide
    have hV11 : (V_mat 1 1 : ℤ) = 1 := by decide
    simp [j_theta_c, j_theta_sign, Gamma0_4_V, hV10, hV11]
  have hd : j_theta_d Gamma0_4_V = 1 := by
    have hV11 : (V_mat 1 1 : ℤ) = 1 := by decide
    simp [j_theta_d, j_theta_sign, Gamma0_4_V, hV11]
  have hjac : jacobiSym (4 : ℤ) 1 = 1 := jacobiSym.one_right 4
  unfold j_theta
  rw [hc, hd, eps4_one]
  norm_num [hjac]

lemma natCast_zmod_eq_of_mod {m n r : ℕ} (h : n % m = r) :
    (n : ZMod m) = (r : ZMod m) := by
  conv_lhs => rw [← Nat.div_add_mod n m, h]
  push_cast
  rw [ZMod.natCast_self, zero_mul, zero_add]

lemma jacobiSym_gamma_ne_zero (γ : CongruenceSubgroup.Gamma0 4) :
    jacobiSym (j_theta_c γ) (j_theta_d γ).toNat ≠ 0 := by
  intro h0
  let s := j_theta_sign γ
  let a := s * (γ : SL(2, ℤ)) 0 0
  let b := s * (γ : SL(2, ℤ)) 0 1
  let c := j_theta_c γ
  let d := j_theta_d γ
  have hdet : a * d - b * c = 1 := by
    have hs2 : s * s = 1 := by unfold s j_theta_sign; split_ifs <;> norm_num
    have hd0 := (γ : SL(2, ℤ)).det_coe
    rw [Matrix.det_fin_two] at hd0
    calc a * d - b * c
        = (s * s) * ((γ : SL(2, ℤ)) 0 0 * (γ : SL(2, ℤ)) 1 1 -
            (γ : SL(2, ℤ)) 0 1 * (γ : SL(2, ℤ)) 1 0) := by
          dsimp [a, b, c, d, j_theta_c, j_theta_d]; ring
      _ = 1 := by rw [hs2, hd0, one_mul]
  have hmod : jacobiSym (-1 : ℤ) d.toNat = jacobiSym (b * c) d.toNat := by
    have hcongr : (-1 : ℤ) % (d.toNat : ℤ) = (b * c) % (d.toNat : ℤ) := by
      have hdpos := j_theta_d_pos γ
      have hdn : (d.toNat : ℤ) = d := Int.toNat_of_nonneg hdpos.le
      rw [hdn]
      have heq : b * c = (-1 : ℤ) + a * d := by linarith
      rw [heq, Int.add_mul_emod_self_right]
    rw [jacobiSym.mod_left (-1) d.toNat, jacobiSym.mod_left (b * c) d.toNat, hcongr]
  have hmul : jacobiSym (b * c) d.toNat = 0 := by
    rw [jacobiSym.mul_left, h0, mul_zero]
  have hneg1 : jacobiSym (-1 : ℤ) d.toNat ≠ 0 := by
    rw [jacobiSym.at_neg_one (j_theta_d_odd γ)]
    have hodd := j_theta_d_odd γ
    have h4 : (d.toNat : ZMod 4) = 1 ∨ (d.toNat : ZMod 4) = 3 := by
      rcases hodd with ⟨k, hk⟩
      have h2 : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases h2 with h | h
      · left; exact natCast_zmod_eq_of_mod (by omega : d.toNat % 4 = 1)
      · right; exact natCast_zmod_eq_of_mod (by omega : d.toNat % 4 = 3)
    rcases h4 with h | h <;> rw [h] <;> decide
  exact hneg1 (hmod.trans hmul)

lemma j_theta_ne_zero (γ : CongruenceSubgroup.Gamma0 4) (τ : ℍ) : j_theta γ τ ≠ 0 := by
  unfold j_theta
  refine mul_ne_zero (mul_ne_zero (inv_ne_zero (eps4_ne_zero _))
    (Int.cast_ne_zero.mpr (jacobiSym_gamma_ne_zero γ))) ?_
  have hden : (j_theta_c γ : ℂ) * (τ : ℂ) + (j_theta_d γ : ℂ) ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
      add_zero, Complex.zero_im] at him
    by_cases hc : j_theta_c γ = 0
    · rw [hc, Int.cast_zero, zero_mul, zero_add] at h
      have hd0 : j_theta_d γ = 0 := Int.cast_eq_zero.mp h
      linarith [j_theta_d_pos γ]
    · have hτ0 : τ.im = 0 := (mul_eq_zero.mp him).resolve_left (Int.cast_ne_zero.mpr hc)
      linarith [τ.im_pos]
  rw [Complex.cpow_def_of_ne_zero hden]
  exact Complex.exp_ne_zero _

lemma exists_two_pow_mul_odd (n : ℕ) (hn : n ≠ 0) :
    ∃ k u : ℕ, 0 < u ∧ Odd u ∧ n = 2 ^ k * u := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h2 : 2 ∣ n
    · obtain ⟨m, hm⟩ := h2
      have hm0 : m ≠ 0 := fun h => by subst h; simp at hm; exact hn hm
      have hmlt : m < n := by omega
      obtain ⟨k, u, hu0, huodd, hmeq⟩ := ih m hmlt hm0
      refine ⟨k + 1, u, hu0, huodd, ?_⟩
      rw [hm, hmeq, pow_succ]; ring
    · exact ⟨0, n, Nat.pos_of_ne_zero hn, Nat.odd_iff.mpr (by omega), by simp⟩

lemma jacobiSym_two_pow_eq_of_mod8 {k b₁ b₂ : ℕ}
    (hb1 : Odd b₁) (hb2 : Odd b₂)
    (hmod : Even k ∨ b₁ % 8 = b₂ % 8 ∨ (b₁ + b₂) % 8 = 0) :
    jacobiSym (2 ^ k : ℤ) b₁ = jacobiSym (2 ^ k : ℤ) b₂ := by
  have h1 : ∀ {b : ℕ}, Odd b → jacobiSym (2 : ℤ) b = 1 ∨ jacobiSym (2 : ℤ) b = -1 := by
    intro b hb
    rw [jacobiSym.at_two hb]
    have hm : b % 8 = 1 ∨ b % 8 = 3 ∨ b % 8 = 5 ∨ b % 8 = 7 := by
      rcases hb with ⟨m, rfl⟩; omega
    have hz : (b : ZMod 8) = 1 ∨ (b : ZMod 8) = 3 ∨ (b : ZMod 8) = 5 ∨ (b : ZMod 8) = 7 := by
      rcases hm with h | h | h | h
      · left; exact natCast_zmod_eq_of_mod h
      · right; left; exact natCast_zmod_eq_of_mod h
      · right; right; left; exact natCast_zmod_eq_of_mod h
      · right; right; right; exact natCast_zmod_eq_of_mod h
    rcases hz with h | h | h | h <;> rw [h] <;> decide
  rcases hmod with ⟨m, hm⟩ | h8 | h8neg
  · have hm_eq : k = 2 * m := by omega
    rw [hm_eq]
    simp only [pow_mul, jacobiSym.pow_left]
    rcases h1 hb1 with h | h <;> rcases h1 hb2 with h' | h' <;> simp [h, h']
  · have h2eq : jacobiSym (2 : ℤ) b₁ = jacobiSym (2 : ℤ) b₂ := by
      rw [jacobiSym.at_two hb1, jacobiSym.at_two hb2]
      have hz : (b₁ : ZMod 8) = (b₂ : ZMod 8) := by
        rw [ZMod.natCast_eq_natCast_iff]
        exact h8
      rw [hz]
    simp only [jacobiSym.pow_left, h2eq]
  · have h2eq : jacobiSym (2 : ℤ) b₁ = jacobiSym (2 : ℤ) b₂ := by
      rw [jacobiSym.at_two hb1, jacobiSym.at_two hb2]
      have hz : (b₁ : ZMod 8) = -(b₂ : ZMod 8) := by
        obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h8neg
        rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add, hq]
        push_cast
        rw [show (8 : ZMod 8) = 0 by decide, zero_mul]
      rw [hz]
      generalize (b₂ : ZMod 8) = x
      revert x; decide
    simp only [jacobiSym.pow_left, h2eq]

lemma jacobiSym_shift_four {c d : ℤ} (hc : (4 : ℤ) ∣ c) (hd : 0 < d) (hodd : Odd d.toNat)
    (hcd : 0 < c + d) :
    jacobiSym c (c + d).toNat = jacobiSym c d.toNat := by
  by_cases hc0 : c = 0
  · subst hc0; simp
  have hcd_odd : Odd (c + d).toNat := by
    rw [Nat.odd_iff]
    rcases hc with ⟨c0, rfl⟩
    have := Nat.odd_iff.mp hodd
    omega
  obtain ⟨k, u, _, huodd, hcnat⟩ := exists_two_pow_mul_odd c.natAbs (Int.natAbs_ne_zero.mpr hc0)
  have hk2 : 2 ≤ k := by
    by_contra hklt
    have hk01 : k = 0 ∨ k = 1 := by omega
    have h4nat : 4 ∣ c.natAbs := Int.natCast_dvd_natCast.mp (by simpa using hc)
    rw [hcnat] at h4nat
    rcases huodd with ⟨m, rfl⟩
    rcases hk01 with rfl | rfl <;> omega
  have hc_pos_or_neg : c = ((2 ^ k * u : ℕ) : ℤ) ∨ c = -((2 ^ k * u : ℕ) : ℤ) := by
    rcases Int.natAbs_eq c with h | h <;> [left; right] <;> rw [h, hcnat]
  have h2pow_eq : jacobiSym (2 ^ k : ℤ) (c + d).toNat = jacobiSym (2 ^ k : ℤ) d.toNat := by
    by_cases hev : Even k
    · exact jacobiSym_two_pow_eq_of_mod8 hcd_odd hodd (Or.inl hev)
    · have hk3 : 3 ≤ k := by
        have : k % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hev)
        omega
      have h8c : (8 : ℤ) ∣ c := by
        have h8n : 8 ∣ c.natAbs := by
          rw [hcnat]
          have : 8 ∣ 2 ^ k := by
            obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
            rw [pow_add]; norm_num
          exact dvd_mul_of_dvd_left this u
        exact Int.natCast_dvd.mpr h8n
      have hmod8 : (c + d).toNat % 8 = d.toNat % 8 := by
        rcases h8c with ⟨m, hm⟩
        omega
      exact jacobiSym_two_pow_eq_of_mod8 hcd_odd hodd (Or.inr (Or.inl hmod8))
  have hu_eq : jacobiSym (u : ℤ) (c + d).toNat = jacobiSym (u : ℤ) d.toNat := by
    rw [jacobiSym.quadratic_reciprocity huodd hcd_odd, jacobiSym.quadratic_reciprocity huodd hodd]
    have hdiv2 : (c + d).toNat / 2 % 2 = d.toNat / 2 % 2 := by
      rcases hc with ⟨c0, rfl⟩
      omega
    have hpow_sgn : (-1 : ℤ) ^ (u / 2 * ((c + d).toNat / 2)) = (-1 : ℤ) ^ (u / 2 * (d.toNat / 2)) := by
      have hm : (u / 2 * ((c + d).toNat / 2)) % 2 = (u / 2 * (d.toNat / 2)) % 2 := by
        rw [Nat.mul_mod, hdiv2, ← Nat.mul_mod]
      rw [← Nat.div_add_mod (u / 2 * ((c + d).toNat / 2)) 2, hm, pow_add, pow_mul]
      conv_rhs => rw [← Nat.div_add_mod (u / 2 * (d.toNat / 2)) 2, pow_add, pow_mul]
      simp
    have hmod_u : jacobiSym ((c + d).toNat : ℤ) u = jacobiSym (d.toNat : ℤ) u := by
      have hudvd : (u : ℤ) ∣ c := by
        have h1 : u ∣ c.natAbs := ⟨2 ^ k, by rw [hcnat]; ring⟩
        exact Int.natCast_dvd.mpr h1
      have hcmod : ((c + d).toNat : ℤ) % (u : ℤ) = (d.toNat : ℤ) % (u : ℤ) := by
        rcases hudvd with ⟨m, hm⟩
        have hdn : (d.toNat : ℤ) = d := Int.toNat_of_nonneg hd.le
        have hcdn : ((c + d).toNat : ℤ) = c + d := Int.toNat_of_nonneg hcd.le
        rw [hcdn, hdn, hm, mul_comm (u : ℤ) m, Int.mul_add_emod_self_right]
      rw [jacobiSym.mod_left _ u, jacobiSym.mod_left (d.toNat : ℤ) u, hcmod]
    rw [hpow_sgn, hmod_u]
  have hneg_eq : jacobiSym (-1 : ℤ) (c + d).toNat = jacobiSym (-1 : ℤ) d.toNat := by
    rw [jacobiSym.at_neg_one hcd_odd, jacobiSym.at_neg_one hodd]
    have hmod4 : ((c + d).toNat : ZMod 4) = (d.toNat : ZMod 4) := by
      have hdn : (d.toNat : ℤ) = d := Int.toNat_of_nonneg hd.le
      have hcdn : ((c + d).toNat : ℤ) = c + d := Int.toNat_of_nonneg hcd.le
      rcases hc with ⟨c0, hc0⟩
      rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq]
      omega
    rw [hmod4]
  rcases hc_pos_or_neg with h | h
  · have hc_eq : c = (2 ^ k : ℤ) * (u : ℤ) := by rw [h]; push_cast; ring
    conv_lhs => arg 1; rw [hc_eq]
    conv_rhs => arg 1; rw [hc_eq]
    rw [jacobiSym.mul_left, jacobiSym.mul_left, h2pow_eq, hu_eq]
  · have hc_eq : c = (-1 : ℤ) * ((2 ^ k : ℤ) * (u : ℤ)) := by rw [h]; push_cast; ring
    conv_lhs => arg 1; rw [hc_eq]
    conv_rhs => arg 1; rw [hc_eq]
    rw [jacobiSym.mul_left (-1 : ℤ), jacobiSym.mul_left (-1 : ℤ), jacobiSym.mul_left (2 ^ k : ℤ),
      jacobiSym.mul_left (2 ^ k : ℤ), hneg_eq, h2pow_eq, hu_eq]

lemma jacobiSym_neg_sub_four {c d : ℤ} (hc : (4 : ℤ) ∣ c) (hd : 0 < d) (hodd : Odd d.toNat)
    (hcd : c + d < 0) :
    jacobiSym (-c) (-(c + d)).toNat =
      (if d % 4 = 1 then 1 else -1) * jacobiSym c d.toNat := by
  have hc0 : c ≠ 0 := by omega
  let d1 : ℕ := (-(c + d)).toNat
  have hd1_pos : 0 < d1 := by dsimp [d1]; omega
  have hd1_odd : Odd d1 := by
    rw [Nat.odd_iff]
    rcases hc with ⟨c0, rfl⟩
    have := Nat.odd_iff.mp hodd
    dsimp [d1]; omega
  obtain ⟨k, u, _, huodd, hcnat⟩ := exists_two_pow_mul_odd c.natAbs (Int.natAbs_ne_zero.mpr hc0)
  have hk2 : 2 ≤ k := by
    by_contra hklt
    have hk01 : k = 0 ∨ k = 1 := by omega
    have h4nat : 4 ∣ c.natAbs := Int.natCast_dvd_natCast.mp (by simpa using hc)
    rw [hcnat] at h4nat
    rcases huodd with ⟨m, rfl⟩
    rcases hk01 with rfl | rfl <;> omega
  have hc_neg : c = -((2 ^ k * u : ℕ) : ℤ) := by
    have hneg_c : c < 0 := by omega
    have h1 : c = -(c.natAbs : ℤ) := by omega
    rw [h1, hcnat]
  have h2pow_eq : jacobiSym (2 ^ k : ℤ) d1 = jacobiSym (2 ^ k : ℤ) d.toNat := by
    by_cases hev : Even k
    · exact jacobiSym_two_pow_eq_of_mod8 hd1_odd hodd (Or.inl hev)
    · have hk3 : 3 ≤ k := by
        have : k % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hev)
        omega
      have h8c : (8 : ℤ) ∣ c := by
        have h8n : 8 ∣ c.natAbs := by
          rw [hcnat]
          have : 8 ∣ 2 ^ k := by
            obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
            rw [pow_add]; norm_num
          exact dvd_mul_of_dvd_left this u
        exact Int.natCast_dvd.mpr h8n
      have hmod8 : (d1 + d.toNat) % 8 = 0 := by
        rcases h8c with ⟨m, hm⟩
        dsimp [d1]; omega
      exact jacobiSym_two_pow_eq_of_mod8 hd1_odd hodd (Or.inr (Or.inr hmod8))
  have hu_eq : jacobiSym (u : ℤ) d1 = jacobiSym (u : ℤ) d.toNat := by
    rw [jacobiSym.quadratic_reciprocity huodd hd1_odd, jacobiSym.quadratic_reciprocity huodd hodd]
    have hudvd : (u : ℤ) ∣ c := by
      have h1 : u ∣ c.natAbs := ⟨2 ^ k, by rw [hcnat]; ring⟩
      exact Int.natCast_dvd.mpr h1
    have hmod_u : jacobiSym (d1 : ℤ) u = jacobiSym (-1 : ℤ) u * jacobiSym (d.toNat : ℤ) u := by
      have hcmod : (d1 : ℤ) % (u : ℤ) = (-(d.toNat : ℤ)) % (u : ℤ) := by
        rcases hudvd with ⟨m, hm⟩
        have hdn : (d.toNat : ℤ) = d := Int.toNat_of_nonneg hd.le
        have hd1n : (d1 : ℤ) = -(c + d) := Int.toNat_of_nonneg (by omega)
        rw [hd1n, hdn, hm]
        have heq : -((u : ℤ) * m + d) = (-m) * (u : ℤ) + (-d) := by ring
        rw [heq, Int.mul_add_emod_self_right]
      rw [jacobiSym.mod_left _ u, hcmod, ← jacobiSym.mod_left (-↑d.toNat) u,
        show -(d.toNat : ℤ) = (-1 : ℤ) * (d.toNat : ℤ) by ring, jacobiSym.mul_left]
    have hneg1_u : jacobiSym (-1 : ℤ) u = (-1 : ℤ) ^ (u / 2) := by
      rw [jacobiSym.at_neg_one huodd]
      have hm4 : u % 4 = 1 ∨ u % 4 = 3 := by rcases huodd with ⟨m, rfl⟩; omega
      rcases hm4 with h | h
      · have hz := natCast_zmod_eq_of_mod h
        have hp : (-1 : ℤ) ^ (u / 2) = 1 := by
          rw [show u / 2 = 2 * (u / 4) by omega, pow_mul]; norm_num
        rw [hz, hp]; decide
      · have hz := natCast_zmod_eq_of_mod h
        have hp : (-1 : ℤ) ^ (u / 2) = -1 := by
          rw [show u / 2 = 2 * (u / 4) + 1 by omega, pow_add, pow_mul]; norm_num
        rw [hz, hp]; decide
    have hpow_sgn : (-1 : ℤ) ^ (u / 2 * (d1 / 2)) * (-1 : ℤ) ^ (u / 2) =
        (-1 : ℤ) ^ (u / 2 * (d.toNat / 2)) := by
      have hdiv2 : (d1 / 2 + 1) % 2 = (d.toNat / 2) % 2 := by
        have hd1m : d1 % 2 = 1 := Nat.odd_iff.mp hd1_odd
        have hdm : d.toNat % 2 = 1 := Nat.odd_iff.mp hodd
        have hd1n : (d1 : ℤ) = -(c + d) := Int.toNat_of_nonneg (by omega)
        have hdn : (d.toNat : ℤ) = d := Int.toNat_of_nonneg hd.le
        rcases hc with ⟨c0, hc0⟩
        omega
      rw [← pow_add, show u / 2 * (d1 / 2) + u / 2 = u / 2 * (d1 / 2 + 1) by ring]
      have hm : (u / 2 * (d1 / 2 + 1)) % 2 = (u / 2 * (d.toNat / 2)) % 2 := by
        rw [Nat.mul_mod, hdiv2, ← Nat.mul_mod]
      rw [← Nat.div_add_mod (u / 2 * (d1 / 2 + 1)) 2, hm, pow_add, pow_mul]
      conv_rhs => rw [← Nat.div_add_mod (u / 2 * (d.toNat / 2)) 2, pow_add, pow_mul]
      simp
    rw [hmod_u, hneg1_u]
    calc (-1 : ℤ) ^ (u / 2 * (d1 / 2)) * ((-1 : ℤ) ^ (u / 2) * jacobiSym (↑d.toNat) u)
        = ((-1 : ℤ) ^ (u / 2 * (d1 / 2)) * (-1 : ℤ) ^ (u / 2)) * jacobiSym (↑d.toNat) u := by ring
      _ = (-1 : ℤ) ^ (u / 2 * (d.toNat / 2)) * jacobiSym (↑d.toNat) u := by rw [hpow_sgn]
  have hnegc_eq : jacobiSym (-c) d1 = jacobiSym (-c) d.toNat := by
    rw [hc_neg, neg_neg]
    push_cast
    rw [jacobiSym.mul_left, jacobiSym.mul_left, h2pow_eq, hu_eq]
  have hcd_rel : jacobiSym c d.toNat = jacobiSym (-1 : ℤ) d.toNat * jacobiSym (-c) d.toNat := by
    conv_lhs => arg 1; rw [show c = (-1 : ℤ) * (-c) by ring]
    rw [jacobiSym.mul_left]
  have hneg1_d : jacobiSym (-1 : ℤ) d.toNat = if d % 4 = 1 then 1 else -1 := by
    rw [jacobiSym.at_neg_one hodd]
    have hdn : (d.toNat : ℤ) = d := Int.toNat_of_nonneg hd.le
    have hdm : d.toNat % 2 = 1 := Nat.odd_iff.mp hodd
    have hdem : d % 4 = 1 ∨ d % 4 = 3 := by omega
    rcases hdem with h | h
    · have hz := natCast_zmod_eq_of_mod (by omega : d.toNat % 4 = 1)
      rw [if_pos h, hz]; decide
    · have hne : d % 4 ≠ 1 := by omega
      have hz := natCast_zmod_eq_of_mod (by omega : d.toNat % 4 = 3)
      rw [if_neg hne, hz]; decide
  rw [show (-(c + d)).toNat = d1 from rfl, hnegc_eq, hcd_rel, hneg1_d]
  split_ifs <;> ring

lemma j_theta_mul_V (γ : CongruenceSubgroup.Gamma0 4) (τ : ℍ) :
    j_theta (γ * Gamma0_4_V) τ = j_theta γ (Gamma0_4_V • τ) * j_theta Gamma0_4_V τ := by
  have aux : ∀ g : CongruenceSubgroup.Gamma0 4, 0 < (g : SL(2, ℤ)) 1 1 →
      j_theta (g * Gamma0_4_V) τ = j_theta g (Gamma0_4_V • τ) * j_theta Gamma0_4_V τ := by
    intro g hg_pos
    let c := (g : SL(2, ℤ)) 1 0
    let d := (g : SL(2, ℤ)) 1 1
    have hsg : j_theta_sign g = 1 := if_pos hg_pos
    have hcg : j_theta_c g = c := by simp [j_theta_c, hsg, c]
    have hdg : j_theta_d g = d := by simp [j_theta_d, hsg, d]
    have hgc : ((g * Gamma0_4_V : CongruenceSubgroup.Gamma0 4) : SL(2, ℤ)) 1 0 = c + 4 * d := by
      change (((g : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
        (V_mat : Matrix (Fin 2) (Fin 2) ℤ)) 1 0 = c + 4 * d
      simp [V_mat, Matrix.mul_apply, Fin.sum_univ_two, c, d]; ring
    have hgd : ((g * Gamma0_4_V : CongruenceSubgroup.Gamma0 4) : SL(2, ℤ)) 1 1 = d := by
      change (((g : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
        (V_mat : Matrix (Fin 2) (Fin 2) ℤ)) 1 1 = d
      simp [V_mat, Matrix.mul_apply, Fin.sum_univ_two, d]
    have hsgV : j_theta_sign (g * Gamma0_4_V) = 1 := by
      unfold j_theta_sign; rw [hgd]; exact if_pos hg_pos
    have hcgV : j_theta_c (g * Gamma0_4_V) = c + 4 * d := by
      unfold j_theta_c; rw [hsgV, hgc, one_mul]
    have hdgV : j_theta_d (g * Gamma0_4_V) = d := by
      unfold j_theta_d; rw [hsgV, hgd, one_mul]
    have hjac : jacobiSym (c + 4 * d) d.toNat = jacobiSym c d.toNat := by
      rw [jacobiSym.mod_left (c + 4 * d) d.toNat, jacobiSym.mod_left c d.toNat]
      have hdn : (d.toNat : ℤ) = d := Int.toNat_of_nonneg hg_pos.le
      rw [hdn, show c + 4 * d = 4 * d + c by ring, Int.mul_add_emod_self_right]
    have hV_coe : ((Gamma0_4_V • τ : ℍ) : ℂ) = (τ : ℂ) / (4 * (τ : ℂ) + 1) := V_mat_smul τ
    have h4ne : (4 * (τ : ℂ) + 1) ≠ 0 := fun h => by
      have := congrArg Complex.im h; simp at this; linarith [τ.im_pos]
    have h4im : 0 < (4 * (τ : ℂ) + 1).im := by simp; linarith [τ.im_pos]
    have hmul_arg : ((c : ℂ) * ((τ : ℂ) / (4 * (τ : ℂ) + 1)) + (d : ℂ)) * (4 * (τ : ℂ) + 1) =
        ((c + 4 * d : ℤ) : ℂ) * (τ : ℂ) + (d : ℂ) := by
      calc ((c : ℂ) * ((τ : ℂ) / (4 * (τ : ℂ) + 1)) + (d : ℂ)) * (4 * (τ : ℂ) + 1)
          = (c : ℂ) * (((τ : ℂ) / (4 * (τ : ℂ) + 1)) * (4 * (τ : ℂ) + 1)) +
              (d : ℂ) * (4 * (τ : ℂ) + 1) := by ring
        _ = (c : ℂ) * (τ : ℂ) + (d : ℂ) * (4 * (τ : ℂ) + 1) := by rw [div_mul_cancel₀ _ h4ne]
        _ = ((c + 4 * d : ℤ) : ℂ) * (τ : ℂ) + (d : ℂ) := by push_cast; ring
    have hcpow : ((c : ℂ) * ((Gamma0_4_V • τ : ℍ) : ℂ) + (d : ℂ)) ^ (1 / 2 : ℂ) *
        (4 * (τ : ℂ) + 1) ^ (1 / 2 : ℂ) =
        (((c + 4 * d : ℤ) : ℂ) * (τ : ℂ) + (d : ℂ)) ^ (1 / 2 : ℂ) := by
      rw [hV_coe, ← hmul_arg]
      let u : ℂ := (c : ℂ) * ((τ : ℂ) / (4 * (τ : ℂ) + 1)) + (d : ℂ)
      let v : ℂ := 4 * (τ : ℂ) + 1
      change u ^ (1 / 2 : ℂ) * v ^ (1 / 2 : ℂ) = (u * v) ^ (1 / 2 : ℂ)
      have huv_eq : u * v = ((c + 4 * d : ℤ) : ℂ) * (τ : ℂ) + (d : ℂ) := hmul_arg
      have hVim : 0 < ((τ : ℂ) / (4 * (τ : ℂ) + 1)).im := by
        rw [← hV_coe]; exact (Gamma0_4_V • τ).im_pos
      rcases lt_trichotomy c 0 with hcneg | hc0 | hcpos
      · have huim : u.im < 0 := by
          dsimp only [u]
          simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
            zero_mul, add_zero]
          exact mul_neg_of_neg_of_pos (Int.cast_lt_zero.mpr hcneg) hVim
        refine mul_cpow_half_eq_of_im_neg_pos huim h4im ?_
        by_cases hcd0 : c + 4 * d = 0
        · right; rw [huv_eq, hcd0]; simp; exact Int.cast_pos.mpr hg_pos
        · left; rw [huv_eq]
          simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
            zero_mul, add_zero]
          exact mul_ne_zero (Int.cast_ne_zero.mpr hcd0) (ne_of_gt τ.im_pos)
      · have hu_eq : u = (d : ℂ) := by simp [u, hc0]
        have hu_pos : 0 < (d : ℝ) := Int.cast_pos.mpr hg_pos
        rw [hu_eq]
        have hlhs_re : 0 < ((d : ℂ) ^ (1 / 2 : ℂ) * v ^ (1 / 2 : ℂ)).re := by
          have hd_re : 0 < ((d : ℂ) ^ (1 / 2 : ℂ)).re :=
            (cpow_half_re_pos_of_re_pos (by rw [Complex.intCast_re]; exact hu_pos)).1
          have hdim : ((d : ℂ) ^ (1 / 2 : ℂ)).im = 0 := by
            rw [Complex.cpow_def_of_ne_zero (Int.cast_ne_zero.mpr (ne_of_gt hg_pos)),
              Complex.exp_im]
            have hlog_im : Complex.log (d : ℂ) = ↑(Real.log (d : ℝ)) := by
              simpa using (Complex.ofReal_log hu_pos.le).symm
            rw [hlog_im]
            simp [Complex.mul_im]
          rw [Complex.mul_re, hdim, zero_mul, sub_zero]
          exact mul_pos hd_re (cpow_half_pos_of_im_pos h4im).1
        have huv_im : 0 < ((d : ℂ) * v).im := by
          simp only [Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero]
          exact mul_pos hu_pos h4im
        refine eq_of_sq_eq_of_re_pos (w := (d : ℂ) * v) ?_
          (cpow_half_sq (mul_ne_zero (Int.cast_ne_zero.mpr (ne_of_gt hg_pos)) h4ne))
          hlhs_re (cpow_half_pos_of_im_pos huv_im).1
        rw [mul_pow, cpow_half_sq (Int.cast_ne_zero.mpr (ne_of_gt hg_pos)), cpow_half_sq h4ne]
      · have huim : 0 < u.im := by
          dsimp only [u]
          simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
            zero_mul, add_zero]
          exact mul_pos (Int.cast_pos.mpr hcpos) hVim
        have huvim : 0 < (u * v).im := by
          rw [huv_eq]
          simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
            zero_mul, add_zero]
          exact mul_pos (Int.cast_pos.mpr (by omega)) τ.im_pos
        exact mul_cpow_half_eq_of_im_pos_pos huim h4im huvim
    rw [j_theta_V]
    unfold j_theta
    rw [hcgV, hdgV, hcg, hdg, hjac, mul_assoc, ← hcpow]
    ring
  by_cases hpos : 0 < (γ : SL(2, ℤ)) 1 1
  · exact aux γ hpos
  · have hodd := gamma0_4_bottom_odd γ
    have hne : (γ : SL(2, ℤ)) 1 1 ≠ 0 := by rcases hodd with ⟨k, hk⟩; omega
    have hneg_pos : 0 < ((Gamma0_4_neg1 * γ : CongruenceSubgroup.Gamma0 4) : SL(2, ℤ)) 1 1 := by
      change (((-1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
        ((γ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) 1 1 > 0
      rw [SL2Z_coe_neg_one]; simp [Matrix.mul_apply, Fin.sum_univ_two]; omega
    have h1 := aux (Gamma0_4_neg1 * γ) hneg_pos
    rw [mul_assoc, j_theta_neg (γ * Gamma0_4_V) τ, j_theta_neg γ (Gamma0_4_V • τ)] at h1
    exact h1

lemma j_theta_mul_T (γ : CongruenceSubgroup.Gamma0 4) (τ : ℍ) :
    j_theta (γ * Gamma0_4_T) τ = j_theta γ (Gamma0_4_T • τ) * j_theta Gamma0_4_T τ := by
  rw [j_theta_T, mul_one]
  have aux : ∀ g : CongruenceSubgroup.Gamma0 4, 0 < (g : SL(2, ℤ)) 1 1 →
      j_theta (g * Gamma0_4_T) τ = j_theta g (Gamma0_4_T • τ) := by
    intro g hg_pos
    let c := (g : SL(2, ℤ)) 1 0
    let d := (g : SL(2, ℤ)) 1 1
    have hsg : j_theta_sign g = 1 := if_pos hg_pos
    have hcg : j_theta_c g = c := by simp [j_theta_c, hsg, c]
    have hdg : j_theta_d g = d := by simp [j_theta_d, hsg, d]
    have hodd : Odd d.toNat := by simpa [hdg] using j_theta_d_odd g
    have hc4 : (4 : ℤ) ∣ c := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp g.prop
    have hgc : ((g * Gamma0_4_T : CongruenceSubgroup.Gamma0 4) : SL(2, ℤ)) 1 0 = c := by
      change (((g : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
        (ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ)) 1 0 = c
      have hT : (ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 1; 0, 1] := by
        ext i j; fin_cases i <;> fin_cases j <;> decide
      rw [hT]; simp [Matrix.mul_apply, Fin.sum_univ_two, c]
    have hgd : ((g * Gamma0_4_T : CongruenceSubgroup.Gamma0 4) : SL(2, ℤ)) 1 1 = c + d := by
      change (((g : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
        (ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ)) 1 1 = c + d
      have hT : (ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 1; 0, 1] := by
        ext i j; fin_cases i <;> fin_cases j <;> decide
      rw [hT]; simp [Matrix.mul_apply, Fin.sum_univ_two, c, d]
    have hT_coe : ((Gamma0_4_T • τ : ℍ) : ℂ) = (τ : ℂ) + 1 := by
      change ((ModularGroup.T • τ : ℍ) : ℂ) = (τ : ℂ) + 1
      simp only [modular_T_smul, UpperHalfPlane.coe_vadd, ofReal_one, add_comm]
    have hcd_ne : c + d ≠ 0 := by
      rcases hc4 with ⟨c0, hc0⟩
      have : d.toNat % 2 = 1 := Nat.odd_iff.mp hodd
      omega
    rcases lt_or_gt_of_ne hcd_ne with hneg | hpos
    · have hc_neg : c < 0 := by omega
      have hsgT : j_theta_sign (g * Gamma0_4_T) = -1 := by
        unfold j_theta_sign; rw [hgd]; exact if_neg (not_lt.mpr hneg.le)
      have hcgT : j_theta_c (g * Gamma0_4_T) = -c := by
        unfold j_theta_c; rw [hsgT, hgc]; ring
      have hdgT : j_theta_d (g * Gamma0_4_T) = -(c + d) := by
        unfold j_theta_d; rw [hsgT, hgd]; ring
      let d1 : ℤ := -(c + d)
      have heps : (eps4 d1)⁻¹ * Complex.I =
          (eps4 d)⁻¹ * (if d % 4 = 1 then (1 : ℂ) else -1) := by
        have hm1 : d1 % 4 = (4 - d % 4) % 4 := by
          rcases hc4 with ⟨c0, hc0⟩; dsimp [d1]; omega
        have hdm : d % 4 = 1 ∨ d % 4 = 3 := by
          have : d.toNat % 2 = 1 := Nat.odd_iff.mp hodd
          omega
        rcases hdm with hm | hm
        · have hm1' : d1 % 4 = 3 := by omega
          have hne1 : d1 % 4 ≠ 1 := by omega
          simp only [eps4, if_pos hm, if_neg hne1, inv_one, mul_one]
          rw [show (Complex.I)⁻¹ = -Complex.I by simp, neg_mul, Complex.I_mul_I, neg_neg]
        · have hm' : d % 4 ≠ 1 := by omega
          have hm1' : d1 % 4 = 1 := by omega
          simp only [eps4, if_pos hm1', if_neg hm', inv_one, one_mul]
          rw [show (Complex.I)⁻¹ = -Complex.I by simp]
          ring
      have hjac := jacobiSym_neg_sub_four hc4 hg_pos hodd hneg
      let w : ℂ := (c : ℂ) * ((τ : ℂ) + 1) + (d : ℂ)
      have hw_im : w.im < 0 := by
        dsimp only [w]
        simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
          add_zero, Complex.one_im]
        exact mul_neg_of_neg_of_pos (Int.cast_lt_zero.mpr hc_neg) τ.im_pos
      have hw_neg : ((-c : ℤ) : ℂ) * (τ : ℂ) + (-(c + d) : ℤ) = -w := by
        dsimp only [w]; push_cast; ring
      unfold j_theta
      rw [hcgT, hdgT, hcg, hdg, hT_coe, show (c : ℂ) * ((τ : ℂ) + 1) + (d : ℂ) = w from rfl,
        show ((-c : ℤ) : ℂ) * (τ : ℂ) + (-(c + d) : ℤ) = -w from hw_neg,
        neg_cpow_half_eq_I_mul_of_im_neg hw_im, hjac]
      push_cast
      calc (eps4 d1)⁻¹ * ((if d % 4 = 1 then (1 : ℂ) else -1) * (jacobiSym c d.toNat : ℂ)) *
            (Complex.I * w ^ (1 / 2 : ℂ))
          = ((eps4 d1)⁻¹ * Complex.I) * (if d % 4 = 1 then (1 : ℂ) else -1) *
              (jacobiSym c d.toNat : ℂ) * w ^ (1 / 2 : ℂ) := by ring
        _ = ((eps4 d)⁻¹ * (if d % 4 = 1 then (1 : ℂ) else -1)) *
              (if d % 4 = 1 then (1 : ℂ) else -1) * (jacobiSym c d.toNat : ℂ) *
              w ^ (1 / 2 : ℂ) := by rw [heps]
        _ = (eps4 d)⁻¹ * (jacobiSym c d.toNat : ℂ) * w ^ (1 / 2 : ℂ) := by
            have hsq : (if d % 4 = 1 then (1 : ℂ) else -1) *
                (if d % 4 = 1 then (1 : ℂ) else -1) = 1 := by split_ifs <;> norm_num
            calc ((eps4 d)⁻¹ * (if d % 4 = 1 then (1 : ℂ) else -1)) *
                  (if d % 4 = 1 then (1 : ℂ) else -1) * (jacobiSym c d.toNat : ℂ) *
                  w ^ (1 / 2 : ℂ)
                = (eps4 d)⁻¹ * ((if d % 4 = 1 then (1 : ℂ) else -1) *
                    (if d % 4 = 1 then (1 : ℂ) else -1)) *
                    (jacobiSym c d.toNat : ℂ) * w ^ (1 / 2 : ℂ) := by ring
              _ = (eps4 d)⁻¹ * (jacobiSym c d.toNat : ℂ) * w ^ (1 / 2 : ℂ) := by rw [hsq, mul_one]
    · have hsgT : j_theta_sign (g * Gamma0_4_T) = 1 := by
        unfold j_theta_sign; rw [hgd]; exact if_pos hpos
      have hcgT : j_theta_c (g * Gamma0_4_T) = c := by
        unfold j_theta_c; rw [hsgT, hgc, one_mul]
      have hdgT : j_theta_d (g * Gamma0_4_T) = c + d := by
        unfold j_theta_d; rw [hsgT, hgd, one_mul]
      have heps : eps4 (c + d) = eps4 d := by
        have hm : (c + d) % 4 = d % 4 := by rcases hc4 with ⟨c0, hc0⟩; omega
        simp [eps4, hm]
      have hjac := jacobiSym_shift_four hc4 hg_pos hodd hpos
      unfold j_theta
      rw [hcgT, hdgT, hcg, hdg, hT_coe, heps, hjac]
      congr 2
      push_cast
      ring
  by_cases hpos : 0 < (γ : SL(2, ℤ)) 1 1
  · exact aux γ hpos
  · have hodd := gamma0_4_bottom_odd γ
    have hne : (γ : SL(2, ℤ)) 1 1 ≠ 0 := by rcases hodd with ⟨k, hk⟩; omega
    have hneg_pos : 0 < ((Gamma0_4_neg1 * γ : CongruenceSubgroup.Gamma0 4) : SL(2, ℤ)) 1 1 := by
      change (((-1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
        ((γ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) 1 1 > 0
      rw [SL2Z_coe_neg_one]; simp [Matrix.mul_apply, Fin.sum_univ_two]; omega
    have h1 := aux (Gamma0_4_neg1 * γ) hneg_pos
    rw [mul_assoc, j_theta_neg (γ * Gamma0_4_T) τ, j_theta_neg γ (Gamma0_4_T • τ)] at h1
    exact h1

lemma j_theta_mul (γ₁ γ₂ : CongruenceSubgroup.Gamma0 4) (τ : ℍ) :
    j_theta (γ₁ * γ₂) τ = j_theta γ₁ (γ₂ • τ) * j_theta γ₂ τ := by
  let K : Subgroup (CongruenceSubgroup.Gamma0 4) :=
    { carrier := {g | ∀ γ τ, j_theta (γ * g) τ = j_theta γ (g • τ) * j_theta g τ}
      one_mem' := fun γ τ => by rw [mul_one, one_smul, j_theta_one, mul_one]
      mul_mem' := fun {g₁ g₂} hg₁ hg₂ γ τ => by
        rw [← mul_assoc, hg₂ (γ * g₁) τ, hg₁ γ (g₂ • τ), mul_assoc, ← hg₂ g₁ τ, mul_smul]
      inv_mem' := fun {g} hg γ τ => by
        have h1 : j_theta 1 τ = j_theta (g⁻¹ * g) τ := by rw [inv_mul_cancel]
        have h2 := hg g⁻¹ τ
        rw [inv_mul_cancel, j_theta_one] at h2
        have hinv : j_theta g⁻¹ (g • τ) * j_theta g τ = 1 := h2.symm
        have hinv' : j_theta g⁻¹ τ * j_theta g (g⁻¹ • τ) = 1 := by
          have := hg g⁻¹ (g⁻¹ • τ)
          rw [inv_mul_cancel, j_theta_one, smul_inv_smul] at this
          exact this.symm
        have hγ := hg (γ * g⁻¹) (g⁻¹ • τ)
        rw [mul_assoc, inv_mul_cancel, mul_one, smul_inv_smul] at hγ
        have hmul := congrArg (fun x => x * j_theta g⁻¹ τ) hγ
        rw [mul_assoc, mul_comm (j_theta g (g⁻¹ • τ)) (j_theta g⁻¹ τ), hinv', mul_one] at hmul
        exact hmul.symm }
  have hK_top : K = ⊤ := by
    rw [eq_top_iff, ← Gamma0_4_generated, Subgroup.closure_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · intro γ τ
      change j_theta (γ * Gamma0_4_neg1) τ = j_theta γ (Gamma0_4_neg1 • τ) * j_theta Gamma0_4_neg1 τ
      have hcomm : γ * Gamma0_4_neg1 = Gamma0_4_neg1 * γ := by
        apply Subtype.ext; ext i j
        change (((γ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
            ((-1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) i j =
          (((-1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
            ((γ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) i j
        rw [SL2Z_coe_neg_one]; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      have hsm : Gamma0_4_neg1 • τ = τ := neg_one_SL_smul τ
      have hneg1 : j_theta Gamma0_4_neg1 τ = 1 := by
        have := j_theta_neg 1 τ
        simpa [mul_one, j_theta_one] using this
      rw [hcomm, j_theta_neg, hsm, hneg1, mul_one]
    · intro γ τ; exact j_theta_mul_T γ τ
    · intro γ τ; exact j_theta_mul_V γ τ
  have hmem : γ₂ ∈ K := by rw [hK_top]; trivial
  exact hmem γ₁ τ

lemma A_fun_Gamma0_4 (γ : CongruenceSubgroup.Gamma0 4) (τ : ℍ) :
    A_fun ((γ : SL(2, ℤ)) • τ) = j_theta γ τ * A_fun τ := by
  let K : Subgroup (CongruenceSubgroup.Gamma0 4) :=
    { carrier := {g | ∀ τ : ℍ, A_fun ((g : SL(2, ℤ)) • τ) = j_theta g τ * A_fun τ}
      one_mem' := fun τ => by simp [j_theta_one]
      mul_mem' := fun {g₁ g₂} hg₁ hg₂ τ => by
        change A_fun (((g₁ : SL(2, ℤ)) * (g₂ : SL(2, ℤ))) • τ) = _
        rw [mul_smul, hg₁ ((g₂ : SL(2, ℤ)) • τ), hg₂ τ, ← mul_assoc]
        change j_theta g₁ (g₂ • τ) * j_theta g₂ τ * A_fun τ = j_theta (g₁ * g₂) τ * A_fun τ
        rw [← j_theta_mul g₁ g₂ τ]
      inv_mem' := fun {g} hg τ => by
        have h := hg ((g⁻¹ : CongruenceSubgroup.Gamma0 4) • τ)
        have hsm : (g : SL(2, ℤ)) • ((g⁻¹ : CongruenceSubgroup.Gamma0 4) • τ) = τ := by
          change (g : SL(2, ℤ)) • ((g⁻¹ : SL(2, ℤ)) • τ) = τ
          rw [← mul_smul]; change ((g * g⁻¹ : CongruenceSubgroup.Gamma0 4) : SL(2, ℤ)) • τ = τ
          rw [mul_inv_cancel]; simp
        rw [hsm] at h
        have hinv : j_theta g⁻¹ τ * j_theta g (g⁻¹ • τ) = 1 := by
          have := j_theta_mul g⁻¹ g (g⁻¹ • τ)
          rw [inv_mul_cancel, j_theta_one, smul_inv_smul] at this
          exact this.symm
        have hmul := congrArg (fun x => j_theta g⁻¹ τ * x) h
        rw [← mul_assoc, hinv, one_mul] at hmul
        exact hmul.symm }
  have hK_top : K = ⊤ := by
    rw [eq_top_iff, ← Gamma0_4_generated, Subgroup.closure_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · intro τ
      have hneg1 : j_theta Gamma0_4_neg1 τ = 1 := by
        simpa [mul_one, j_theta_one] using j_theta_neg 1 τ
      change A_fun ((-1 : SL(2, ℤ)) • τ) = j_theta Gamma0_4_neg1 τ * A_fun τ
      rw [neg_one_SL_smul, hneg1, one_mul]
    · intro τ
      change A_fun (ModularGroup.T • τ) = j_theta Gamma0_4_T τ * A_fun τ
      rw [A_fun_T, j_theta_T, one_mul]
    · intro τ
      change A_fun (V_mat • τ) = j_theta Gamma0_4_V τ * A_fun τ
      rw [A_fun_V, j_theta_V]
  have hmem : γ ∈ K := by rw [hK_top]; trivial
  exact hmem τ

def phi4 (γ : CongruenceSubgroup.Gamma0 4) : ZMod 4 :=
  ((((γ : SL(2, ℤ)) 1 0 / 4 : ℤ) * ((γ : SL(2, ℤ)) 1 1 : ℤ) : ℤ) : ZMod 4)

lemma phi4_mul (γ₁ γ₂ : CongruenceSubgroup.Gamma0 4) :
    phi4 (γ₁ * γ₂) = phi4 γ₁ + phi4 γ₂ := by
  let a₁ := (γ₁ : SL(2, ℤ)) 0 0
  let b₁ := (γ₁ : SL(2, ℤ)) 0 1
  let c₁ := (γ₁ : SL(2, ℤ)) 1 0
  let d₁ := (γ₁ : SL(2, ℤ)) 1 1
  let a₂ := (γ₂ : SL(2, ℤ)) 0 0
  let b₂ := (γ₂ : SL(2, ℤ)) 0 1
  let c₂ := (γ₂ : SL(2, ℤ)) 1 0
  let d₂ := (γ₂ : SL(2, ℤ)) 1 1
  obtain ⟨m₁, hm₁⟩ : (4 : ℤ) ∣ c₁ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp γ₁.prop
  obtain ⟨m₂, hm₂⟩ : (4 : ℤ) ∣ c₂ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp γ₂.prop
  have hdet₂ := (γ₂ : SL(2, ℤ)).det_coe
  rw [Matrix.det_fin_two] at hdet₂
  have hc_mul : ((γ₁ * γ₂ : CongruenceSubgroup.Gamma0 4) : SL(2, ℤ)) 1 0 =
      4 * (m₁ * a₂ + d₁ * m₂) := by
    change (((γ₁ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
      ((γ₂ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) 1 0 = _
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    change c₁ * a₂ + d₁ * c₂ = 4 * (m₁ * a₂ + d₁ * m₂)
    rw [hm₁, hm₂]; ring
  have hd_mul : ((γ₁ * γ₂ : CongruenceSubgroup.Gamma0 4) : SL(2, ℤ)) 1 1 =
      4 * m₁ * b₂ + d₁ * d₂ := by
    change (((γ₁ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
      ((γ₂ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) 1 1 = _
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    change c₁ * b₂ + d₁ * d₂ = 4 * m₁ * b₂ + d₁ * d₂
    rw [hm₁]
  have hdiv1 : c₁ / 4 = m₁ := by rw [hm₁, Int.mul_ediv_cancel_left _ (by decide)]
  have hdiv2 : c₂ / 4 = m₂ := by rw [hm₂, Int.mul_ediv_cancel_left _ (by decide)]
  have hdiv_mul : ((γ₁ * γ₂ : CongruenceSubgroup.Gamma0 4) : SL(2, ℤ)) 1 0 / 4 =
      m₁ * a₂ + d₁ * m₂ := by
    rw [hc_mul, Int.mul_ediv_cancel_left _ (by decide)]
  unfold phi4
  rw [hdiv1, hdiv2, hdiv_mul, hd_mul]
  have ha2d2 : (a₂ : ZMod 4) * (d₂ : ZMod 4) = 1 := by
    have := congrArg (Int.cast : ℤ → ZMod 4) hdet₂
    push_cast at this
    have hc2z : (c₂ : ZMod 4) = 0 := γ₂.prop
    change (a₂ : ZMod 4) * (d₂ : ZMod 4) - (b₂ : ZMod 4) * (c₂ : ZMod 4) = 1 at this
    rw [hc2z, mul_zero, sub_zero] at this
    exact this
  have hd1sq : (d₁ : ZMod 4) * (d₁ : ZMod 4) = 1 := by
    obtain ⟨k, hk⟩ := gamma0_4_bottom_odd γ₁
    have hm4 : d₁ % 4 = 1 ∨ d₁ % 4 = 3 := by dsimp only [d₁]; omega
    have h4 : (d₁ : ZMod 4) = 1 ∨ (d₁ : ZMod 4) = 3 := by
      rcases hm4 with h | h
      · left; have hd1 : d₁ = 4 * (d₁ / 4) + 1 := by omega
        conv_lhs => rw [hd1]
        push_cast; rw [show (4 : ZMod 4) = 0 by decide, zero_mul, zero_add]
      · right; have hd1 : d₁ = 4 * (d₁ / 4) + 3 := by omega
        conv_lhs => rw [hd1]
        push_cast; rw [show (4 : ZMod 4) = 0 by decide, zero_mul, zero_add]
    rcases h4 with h | h <;> rw [h] <;> decide
  change (((m₁ * a₂ + d₁ * m₂) * (4 * m₁ * b₂ + d₁ * d₂) : ℤ) : ZMod 4) =
    (((m₁ * d₁ : ℤ) : ZMod 4) + ((m₂ * d₂ : ℤ) : ZMod 4))
  push_cast
  have h4z : (4 : ZMod 4) = 0 := by decide
  rw [h4z, zero_mul, zero_mul, zero_add]
  calc ((m₁ : ZMod 4) * (a₂ : ZMod 4) + (d₁ : ZMod 4) * (m₂ : ZMod 4)) *
        ((d₁ : ZMod 4) * (d₂ : ZMod 4))
      = (m₁ : ZMod 4) * (d₁ : ZMod 4) * ((a₂ : ZMod 4) * (d₂ : ZMod 4)) +
          ((d₁ : ZMod 4) * (d₁ : ZMod 4)) * ((m₂ : ZMod 4) * (d₂ : ZMod 4)) := by ring
    _ = (m₁ : ZMod 4) * (d₁ : ZMod 4) + (m₂ : ZMod 4) * (d₂ : ZMod 4) := by
        rw [ha2d2, hd1sq, mul_one, one_mul]

def j_B (γ : CongruenceSubgroup.Gamma0 4) (τ : ℍ) : ℂ :=
  (-Complex.I) ^ (phi4 γ).val * j_theta γ τ

lemma neg_I_pow_zmod4 (x y : ZMod 4) :
    (-Complex.I) ^ (x + y).val = (-Complex.I) ^ x.val * (-Complex.I) ^ y.val := by
  have h4 : (-Complex.I) ^ 4 = 1 := by
    calc (-Complex.I) ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [Complex.I_sq]
      _ = 1 := by norm_num
  have hmod : ∀ n : ℕ, (-Complex.I) ^ (n % 4) = (-Complex.I) ^ n := by
    intro n
    conv_rhs => rw [← Nat.div_add_mod n 4, pow_add, pow_mul, h4, one_pow, one_mul]
  rw [ZMod.val_add, hmod, pow_add]

lemma j_B_mul (γ₁ γ₂ : CongruenceSubgroup.Gamma0 4) (τ : ℍ) :
    j_B (γ₁ * γ₂) τ = j_B γ₁ (γ₂ • τ) * j_B γ₂ τ := by
  unfold j_B
  rw [phi4_mul, neg_I_pow_zmod4, j_theta_mul]
  ring

lemma j_B_one (τ : ℍ) : j_B 1 τ = 1 := by
  have hphi : phi4 1 = 0 := by simp [phi4]
  simp [j_B, hphi, j_theta_one]

lemma j_B_T (τ : ℍ) : j_B Gamma0_4_T τ = 1 := by
  have hphi : phi4 Gamma0_4_T = 0 := by
    have hT10 : (ModularGroup.T 1 0 : ℤ) = 0 := by decide
    simp [phi4, Gamma0_4_T, hT10]
  simp [j_B, hphi, j_theta_T]

lemma j_B_V (τ : ℍ) :
    j_B Gamma0_4_V τ = -Complex.I * (4 * (τ : ℂ) + 1) ^ (1 / 2 : ℂ) := by
  have hphi : phi4 Gamma0_4_V = 1 := by
    have hV10 : (V_mat 1 0 : ℤ) = 4 := by decide
    have hV11 : (V_mat 1 1 : ℤ) = 1 := by decide
    simp [phi4, Gamma0_4_V, hV10, hV11]
  have hval : (1 : ZMod 4).val = 1 := rfl
  rw [j_B, hphi, hval, pow_one, j_theta_V]

lemma B_fun_Gamma0_4 (γ : CongruenceSubgroup.Gamma0 4) (τ : ℍ) :
    B_fun ((γ : SL(2, ℤ)) • τ) = j_B γ τ * B_fun τ := by
  let K : Subgroup (CongruenceSubgroup.Gamma0 4) :=
    { carrier := {g | ∀ τ : ℍ, B_fun ((g : SL(2, ℤ)) • τ) = j_B g τ * B_fun τ}
      one_mem' := fun τ => by simp [j_B_one]
      mul_mem' := fun {g₁ g₂} hg₁ hg₂ τ => by
        change B_fun (((g₁ : SL(2, ℤ)) * (g₂ : SL(2, ℤ))) • τ) = _
        rw [mul_smul, hg₁ ((g₂ : SL(2, ℤ)) • τ), hg₂ τ, ← mul_assoc]
        change j_B g₁ (g₂ • τ) * j_B g₂ τ * B_fun τ = j_B (g₁ * g₂) τ * B_fun τ
        rw [← j_B_mul g₁ g₂ τ]
      inv_mem' := fun {g} hg τ => by
        have h := hg ((g⁻¹ : CongruenceSubgroup.Gamma0 4) • τ)
        have hsm : (g : SL(2, ℤ)) • ((g⁻¹ : CongruenceSubgroup.Gamma0 4) • τ) = τ := by
          change (g : SL(2, ℤ)) • ((g⁻¹ : SL(2, ℤ)) • τ) = τ
          rw [← mul_smul]; change ((g * g⁻¹ : CongruenceSubgroup.Gamma0 4) : SL(2, ℤ)) • τ = τ
          rw [mul_inv_cancel]; simp
        rw [hsm] at h
        have hinv : j_B g⁻¹ τ * j_B g (g⁻¹ • τ) = 1 := by
          have := j_B_mul g⁻¹ g (g⁻¹ • τ)
          rw [inv_mul_cancel, j_B_one, smul_inv_smul] at this
          exact this.symm
        have hmul := congrArg (fun x => j_B g⁻¹ τ * x) h
        rw [← mul_assoc, hinv, one_mul] at hmul
        exact hmul.symm }
  have hK_top : K = ⊤ := by
    rw [eq_top_iff, ← Gamma0_4_generated, Subgroup.closure_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · intro τ
      have hphi : phi4 Gamma0_4_neg1 = 0 := by
        have h10 : ((-1 : SL(2, ℤ)) 1 0 : ℤ) = 0 := by decide
        simp [phi4, Gamma0_4_neg1, h10]
      have hneg1 : j_theta Gamma0_4_neg1 τ = 1 := by
        simpa [mul_one, j_theta_one] using j_theta_neg 1 τ
      have hjb : j_B Gamma0_4_neg1 τ = 1 := by simp [j_B, hphi, hneg1]
      change B_fun ((-1 : SL(2, ℤ)) • τ) = j_B Gamma0_4_neg1 τ * B_fun τ
      rw [neg_one_SL_smul, hjb, one_mul]
    · intro τ
      change B_fun (ModularGroup.T • τ) = j_B Gamma0_4_T τ * B_fun τ
      rw [B_fun_T, j_B_T, one_mul]
    · intro τ
      change B_fun (V_mat • τ) = j_B Gamma0_4_V τ * B_fun τ
      rw [B_fun_V, j_B_V]
  have hmem : γ ∈ K := by rw [hK_top]; trivial
  exact hmem τ

end

end WeiLevelFour
end

section
open Complex UpperHalfPlane Matrix ModularForm
open scoped Real MatrixGroups CongruenceSubgroup Manifold
namespace WeiLevelFour
noncomputable section

def chi4Gamma (g : CongruenceSubgroup.Gamma0 4) : ℂ :=
  if (g : SL(2, ℤ)) 1 1 % 4 = 1 then 1 else -1

theorem theta_character_square (g : CongruenceSubgroup.Gamma0 4) (τ : ℍ) :
    j_theta g τ ^ 2 = chi4Gamma g *
      (((g : SL(2, ℤ)) 1 0 : ℂ)*(τ:ℂ) + ((g : SL(2, ℤ)) 1 1 : ℂ)) := by
  have hs : ((jacobiSym (j_theta_c g) (j_theta_d g).toNat : ℤ) : ℂ)^2 = 1 := by
    rcases (jacobiSym.trichotomy (j_theta_c g) (j_theta_d g).toNat).resolve_left
        (jacobiSym_gamma_ne_zero g) with h|h <;> rw [h] <;> norm_num
  have hcd : (j_theta_c g : ℂ) * (τ:ℂ) + (j_theta_d g : ℂ) =
      (j_theta_sign g : ℂ)*(((g : SL(2, ℤ)) 1 0 : ℂ)*(τ:ℂ)+((g : SL(2, ℤ)) 1 1 : ℂ)) := by
    unfold j_theta_c j_theta_d
    push_cast
    ring
  have he : (eps4 (j_theta_d g))⁻¹ ^ 2 * (j_theta_sign g : ℂ) = chi4Gamma g := by
    have ho := gamma0_4_bottom_odd g
    obtain ⟨u, hu⟩ := ho
    unfold eps4 j_theta_d j_theta_sign chi4Gamma
    split_ifs <;> norm_num [Complex.inv_I] <;> omega
  have hden : (j_theta_c g : ℂ) * (τ:ℂ) + (j_theta_d g : ℂ) ≠ 0 := by
    rw [hcd]
    refine mul_ne_zero ?_ (mat_denom_ne_zero ((g : SL(2,ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)
      (by rw [(g : SL(2,ℤ)).det_coe]; norm_num) τ)
    unfold j_theta_sign
    split_ifs <;> norm_num
  unfold j_theta
  rw [mul_pow, mul_pow,hs,mul_one,cpow_half_sq hden,hcd,← mul_assoc,he]

theorem theta_pow22_transform (g : CongruenceSubgroup.Gamma0 4) (τ : ℍ) :
    A_fun ((g : SL(2, ℤ)) • τ)^22 = chi4Gamma g *
      (((g : SL(2,ℤ)) 1 0 : ℂ)*(τ:ℂ)+((g : SL(2,ℤ)) 1 1 : ℂ))^11 * A_fun τ^22 := by
  rw [A_fun_Gamma0_4, mul_pow, show (22:ℕ)=2*11 by decide,
    pow_mul (j_theta g τ), theta_character_square, mul_pow]
  have hchi : chi4Gamma g ^11=chi4Gamma g := by
    unfold chi4Gamma
    split_ifs <;> norm_num
  rw [hchi]

end
end WeiLevelFour
end

section
namespace WeiMod23
open PowerSeries
noncomputable section

def heckeCorrection (f a : S) : S :=
  16*f^1*a^17 + 16*f^2*a^13 + 14*f^3*a^9 + 7*f^4*a^5 + 15*f^5*a^1


def block0 (x y : S) : S :=
  17 * (x^17 * y^4) +
    14 * (x^13 * y^8) +
    4 * (x^9 * y^12) +
    3 * (x^5 * y^16) +
    8 * (x^1 * y^20)


def block2 (x y : S) : S :=
  2 * (x^19 * y^2) +
    8 * (x^15 * y^6) +
    13 * (x^11 * y^10) +
    6 * (x^7 * y^14) +
    17 * (x^3 * y^18)


def block3 (x y : S) : S :=
  17 * (x^18 * y^3) +
    6 * (x^14 * y^7) +
    13 * (x^10 * y^11) +
    8 * (x^6 * y^15) +
    2 * (x^2 * y^19)


def block1 (x u : S) : S :=
  8 * (x^20 * u^0) + 3 * (x^16 * u^1) + 4 * (x^12 * u^2) + 14 * (x^8 * u^3) + 17 * (x^4 * u^4)


def evenBlock (a b : S) : S :=
  8 * (a^20 * b^0) +
    21 * (a^18 * b^2) +
    19 * (a^16 * b^4) +
    20 * (a^14 * b^6) +
    18 * (a^12 * b^8) +
    12 * (a^10 * b^10) +
    18 * (a^8 * b^12) +
    20 * (a^6 * b^14) +
    19 * (a^4 * b^16) +
    21 * (a^2 * b^18) +
    8 * (a^0 * b^20)


set_option maxHeartbeats 2000000 in
lemma correction_expansion (x y : S) :
    heckeCorrection (12*x*y*(x^2+y^2)) (x+y) =
    block0 x y + y * block1 x (y^4) + block2 x y + block3 x y := by
  unfold heckeCorrection block0 block1 block2 block3
  linear_combination (8 * (x^20 * y^1) +
    242 * (x^19 * y^2) +
    3497 * (x^18 * y^3) +
    29609 * (x^17 * y^4) +
    287115 * (x^16 * y^5) +
    512072 * (x^15 * y^6) +
    1560726 * (x^14 * y^7) +
    2096222 * (x^13 * y^8) +
    3436132 * (x^12 * y^9) +
    3772549 * (x^11 * y^10) +
    3772549 * (x^10 * y^11) +
    3436132 * (x^9 * y^12) +
    2096222 * (x^8 * y^13) +
    1560726 * (x^7 * y^14) +
    512072 * (x^6 * y^15) +
    287115 * (x^5 * y^16) +
    29609 * (x^4 * y^17) +
    3497 * (x^3 * y^18) +
    242 * (x^2 * y^19) +
    8 * (x^1 * y^20)) * c23


set_option maxHeartbeats 2000000 in
lemma block1_even (a b : S) :
    block1 (a+b) (8*a*b*(a^2+b^2)) = evenBlock a b := by
  unfold block1 evenBlock
  linear_combination (8 * (a^19 * b^1) +
    93 * (a^18 * b^2) +
    968 * (a^17 * b^3) +
    8563 * (a^16 * b^4) +
    31904 * (a^15 * b^5) +
    80820 * (a^14 * b^6) +
    160544 * (a^13 * b^7) +
    253490 * (a^12 * b^8) +
    330864 * (a^11 * b^9) +
    362636 * (a^10 * b^10) +
    330864 * (a^9 * b^11) +
    253490 * (a^8 * b^12) +
    160544 * (a^7 * b^13) +
    80820 * (a^6 * b^14) +
    31904 * (a^5 * b^15) +
    8563 * (a^4 * b^16) +
    968 * (a^3 * b^17) +
    93 * (a^2 * b^18) +
    8 * (a^1 * b^19)) * c23


lemma supportedPow {m r : ℕ} (hm : 0 < m) {x : S} (hx : SupportedMod m r x) (k : ℕ) :
    SupportedMod m ((k*r)%m) (x^k) := by
  induction k with
  | zero => simpa using supportedMod_one m hm
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul, ← Nat.mod_add_mod]
    exact supportedMod_mul hm ih hx

lemma supportedMonomial {m s : ℕ} (hm : 0 < m) {x y : S}
    (hx : SupportedMod m 0 x) (hy : SupportedMod m s y) (c i j : ℕ) :
    SupportedMod m ((j*s)%m) ((c : S) * (x^i * y^j)) := by
  have h := supportedMod_mul hm (supportedMod_pow_zero hm hx i) (supportedPow hm hy j)
  have h' := supportedMod_smul (c : K) h
  simpa only [zero_add, Nat.mod_mod, map_natCast] using h'


lemma block0_support (x y : S) (hx : SupportedMod 4 0 x) (hy : SupportedMod 4 1 y) :
    SupportedMod 4 0 (block0 x y) := by
  unfold block0
  repeat' apply supportedMod_add
  · exact supportedMonomial (by decide) hx hy 17 17 4
  · exact supportedMonomial (by decide) hx hy 14 13 8
  · exact supportedMonomial (by decide) hx hy 4 9 12
  · exact supportedMonomial (by decide) hx hy 3 5 16
  · exact supportedMonomial (by decide) hx hy 8 1 20

lemma block2_support (x y : S) (hx : SupportedMod 4 0 x) (hy : SupportedMod 4 1 y) :
    SupportedMod 4 2 (block2 x y) := by
  unfold block2
  repeat' apply supportedMod_add
  · exact supportedMonomial (by decide) hx hy 2 19 2
  · exact supportedMonomial (by decide) hx hy 8 15 6
  · exact supportedMonomial (by decide) hx hy 13 11 10
  · exact supportedMonomial (by decide) hx hy 6 7 14
  · exact supportedMonomial (by decide) hx hy 17 3 18

lemma block3_support (x y : S) (hx : SupportedMod 4 0 x) (hy : SupportedMod 4 1 y) :
    SupportedMod 4 3 (block3 x y) := by
  unfold block3
  repeat' apply supportedMod_add
  · exact supportedMonomial (by decide) hx hy 17 18 3
  · exact supportedMonomial (by decide) hx hy 6 14 7
  · exact supportedMonomial (by decide) hx hy 13 10 11
  · exact supportedMonomial (by decide) hx hy 8 6 15
  · exact supportedMonomial (by decide) hx hy 2 2 19

lemma evenBlock_support (x y : S) (hx : SupportedMod 8 0 x) (hy : SupportedMod 8 4 y) :
    SupportedMod 8 0 (evenBlock x y) := by
  unfold evenBlock
  repeat' apply supportedMod_add
  · exact supportedMonomial (by decide) hx hy 8 20 0
  · exact supportedMonomial (by decide) hx hy 21 18 2
  · exact supportedMonomial (by decide) hx hy 19 16 4
  · exact supportedMonomial (by decide) hx hy 20 14 6
  · exact supportedMonomial (by decide) hx hy 18 12 8
  · exact supportedMonomial (by decide) hx hy 12 10 10
  · exact supportedMonomial (by decide) hx hy 18 8 12
  · exact supportedMonomial (by decide) hx hy 20 6 14
  · exact supportedMonomial (by decide) hx hy 19 4 16
  · exact supportedMonomial (by decide) hx hy 21 2 18
  · exact supportedMonomial (by decide) hx hy 8 0 20

lemma correction_support (n : ℕ) (hn : n%8=5) :
    coeff n (heckeCorrection (13*(A^4-B^4)) A) = 0 := by
  let x := V 4 A
  let y := A - V 4 A
  let a := V 16 A
  let b := V 4 A - V 16 A
  have hx : x=a+b := by simp [x,a,b]
  have ha : A=x+y := by simp [x,y]
  have hb : B=x-y := by dsimp only [x,y]; linear_combination theta_add
  have hf : 13*(A^4-B^4) = 12*x*y*(x^2+y^2) := by
    rw [ha,hb]
    linear_combination (4*x*y*(x^2+y^2)) * c23
  have hy4 : y^4=8*a*b*(a^2+b^2) := y_pow_four
  have hx4 : SupportedMod 4 0 x := supportedMod_V4_A
  have hy8 : SupportedMod 8 1 y := supportedMod_y
  have hy4s : SupportedMod 4 1 y := supportedMod_of_dvd (by decide) hy8
  have h1 : SupportedMod 8 1 (y * block1 x (y^4)) := by
    rw [hx, hy4, block1_even]
    exact supportedMod_mul (by decide) hy8 (evenBlock_support a b supportedMod_V16_A supportedMod_x4)
  rw [hf, ha, correction_expansion, map_add, map_add, map_add,
    (block0_support x y hx4 hy4s) n (by omega), h1 n (by omega),
    (block2_support x y hx4 hy4s) n (by omega), (block3_support x y hx4 hy4s) n (by omega)]
  simp

end
end WeiMod23
end

section
open PowerSeries
namespace WeiMod23
noncomputable section

def weiF : S := 13 * (A^4 - B^4)

def weiC : S := 20*weiF^5*A + 17*weiF^4*A^5 + 14*weiF^3*A^9 +
  5*weiF^2*A^13 + 9*weiF*A^17 + A^21

def hecke13 (f : S) (n : ℕ) : K :=
  coeff (169*n) f + 13^9 * (jacobiSym (n : ℤ) 13 : K) * coeff n f +
    (if 169 ∣ n then 13^19 * coeff (n/169) f else 0)

lemma signed_count_transfer : A * U 23 (flip overG) = U 23 (A^22) := by
  have hunit : flip overG * A = 1 := by
    have he := congrArg flip overG_mul_B
    simpa only [map_mul, B, flip_flip, map_one] using he
  have hh : flip overG * A^23 = A^22 := by
    calc
      _ = (flip overG * A) * A^22 := by ring
      _ = _ := by rw [hunit,one_mul]
  rw [frob A] at hh
  have h := congrArg (U 23) hh
  rw [U_mul_V 23 (by decide), mul_comm] at h
  exact h

lemma original_H4_of_hecke
    (h23 : U 23 (A^22) = A * weiC)
    (h13 : ∀ n : ℕ, hecke13 weiC n = 3 * coeff n weiC + coeff n (heckeCorrection weiF A)) :
    OMA.R_arxiv_2603_08510_R1.H4 := by
  have hA : A ≠ 0 := by
    intro h
    have hh := const_A
    rw [h,map_zero] at hh
    exact zero_ne_one hh
  have hc := mul_left_cancel₀ hA (signed_count_transfer.trans h23)
  intro n hn
  have h8 : n%8=5 := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hn
    omega
  have hres : n % 13 = 1 ∨ n % 13 = 3 ∨ n % 13 = 4 ∨ n % 13 = 9 ∨
      n % 13 = 10 ∨ n % 13 = 12 := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hn
    omega
  have hnd : ¬ 169 ∣ n := by intro h; obtain ⟨k,rfl⟩ := h; omega
  have hj : jacobiSym (n : ℤ) 13 = 1 := by
    rw [jacobiSym.mod_left (n : ℤ) 13]
    have he : (n : ℤ) % 13 = ((n % 13 : ℕ) : ℤ) := by omega
    change jacobiSym ((n : ℤ) % 13) 13 = 1
    rw [he]
    rcases hres with h|h|h|h|h|h <;> rw [h] <;> norm_num
  have hz := h13 n
  rw [hecke13, hj, if_neg hnd, (show coeff n (heckeCorrection weiF A) = 0 from correction_support n h8)] at hz
  have hpow : (13 : K)^9 = 3 := by decide +kernel
  rw [hpow] at hz
  have hw : coeff (169*n) weiC = 0 := by
    simpa only [Int.cast_one, mul_one, add_zero, add_eq_right] using hz
  rw [← hc, coeff_U, coeff_flip, mul_eq_zero] at hw
  have hc0 := hw.resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  rw [coeff_overG, show 23 * (169*n) = 23 * 13^2 * n by ring] at hc0
  exact Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using
    (ZMod.natCast_eq_natCast_iff _ 0 23).mp (by simpa using hc0))

end
end WeiMod23
end

section
/-! Adapted from @nanami233333: the two exceptional cosets carry the nontrivial character modulo four at 23. -/
namespace WeiLevelFour
open Finset Complex UpperHalfPlane Filter Topology Asymptotics
open Matrix Matrix.SpecialLinearGroup ModularForm
open scoped Real MatrixGroups CongruenceSubgroup Manifold
noncomputable section
lemma A_fun_add_nat (τ : ℍ) (n : ℕ) :
    A_fun ⟨(τ : ℂ) + (n : ℂ), by simp [τ.im_pos]⟩ = A_fun τ := by
  induction n with
  | zero =>
    have h0 : (⟨(τ : ℂ) + (0 : ℕ), by simp [τ.im_pos]⟩ : ℍ) = τ := by ext; simp
    rw [h0]
  | succ n ih =>
    let τn : ℍ := ⟨(τ : ℂ) + (n : ℂ), by simp [τ.im_pos]⟩
    have hstep : (⟨(τ : ℂ) + ((n + 1 : ℕ) : ℂ), by simp [τ.im_pos]⟩ : ℍ) = ModularGroup.T • τn := by
      ext
      simp only [modular_T_smul, UpperHalfPlane.coe_vadd, ofReal_one, τn]
      push_cast; ring
    rw [hstep, A_fun_T]
    exact ih

def mat23Shift (b : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, b; 0, 23]
def mat23Mul : Matrix (Fin 2) (Fin 2) ℤ := !![23, 0; 0, 1]

lemma det_mat23Shift (b : ℤ) : 0 < (mat23Shift b).det := by
  rw [Matrix.det_fin_two]; simp [mat23Shift]

lemma det_mat23Mul : 0 < mat23Mul.det := by decide

lemma mat23Shift_00 (b : ℤ) : 0 < (mat23Shift b) 0 0 := by simp [mat23Shift]
lemma mat23Shift_11 (b : ℤ) : 0 < (mat23Shift b) 1 1 := by simp [mat23Shift]
lemma mat23Shift_10 (b : ℤ) : (mat23Shift b) 1 0 = 0 := by simp [mat23Shift]

lemma matAct_mat23Shift_coe (b : ℤ) (τ : ℍ) :
    (matAct (mat23Shift b) (det_mat23Shift b) τ : ℂ) = ((τ : ℂ) + (b : ℂ)) / 23 := by
  simp [matAct, mat23Shift]

lemma matAct_mat23Mul_coe (τ : ℍ) :
    (matAct mat23Mul det_mat23Mul τ : ℂ) = 23 * (τ : ℂ) := by
  simp [matAct, mat23Mul]

def T23_A22_fun (τ : ℍ) : ℂ :=
  (1 / 23 : ℂ) * ∑ b : Fin 23, A_fun (matAct (mat23Shift b.val) (det_mat23Shift b.val) τ) ^ 22 +
    (-(23 : ℂ) ^ 10) * A_fun (matAct mat23Mul det_mat23Mul τ) ^ 22

lemma T23_A22_fun_T (τ : ℍ) :
    T23_A22_fun (ModularGroup.T • τ) = T23_A22_fun τ := by
  unfold T23_A22_fun
  have h17_T : A_fun (matAct mat23Mul det_mat23Mul (ModularGroup.T • τ)) =
      A_fun (matAct mat23Mul det_mat23Mul τ) := by
    have heq : matAct mat23Mul det_mat23Mul (ModularGroup.T • τ) =
        ⟨(matAct mat23Mul det_mat23Mul τ : ℂ) + ((23 : ℕ) : ℂ),
          by simp [(matAct mat23Mul det_mat23Mul τ).im_pos]⟩ := by
      ext
      simp only [matAct_mat23Mul_coe, modular_T_smul, UpperHalfPlane.coe_vadd, ofReal_one]
      norm_num; ring
    rw [heq, A_fun_add_nat]
  have hsum_T : ∑ b : Fin 23, A_fun (matAct (mat23Shift b.val) (det_mat23Shift b.val) (ModularGroup.T • τ)) ^ 22 =
      ∑ b : Fin 23, A_fun (matAct (mat23Shift b.val) (det_mat23Shift b.val) τ) ^ 22 := by
    let f : Fin 23 → Fin 23 := fun b => ⟨(b.val + 1) % 23, Nat.mod_lt _ (by decide)⟩
    have hf_bij : Function.Bijective f := by
      refine ⟨fun b₁ b₂ h => ?_, fun b => ?_⟩
      · have hv := congrArg Fin.val h
        dsimp [f] at hv
        ext; omega
      · refine ⟨⟨(b.val + 22) % 23, Nat.mod_lt _ (by decide)⟩, ?_⟩
        ext; dsimp [f]; omega
    refine Fintype.sum_equiv (Equiv.ofBijective f hf_bij) _ _ fun b => ?_
    change A_fun (matAct (mat23Shift b.val) (det_mat23Shift b.val) (ModularGroup.T • τ)) ^ 22 =
      A_fun (matAct (mat23Shift (f b).val) (det_mat23Shift (f b).val) τ) ^ 22
    by_cases hb16 : b.val = 22
    · have hf0 : f b = 0 := by ext; dsimp [f]; omega
      have hact : matAct (mat23Shift b.val) (det_mat23Shift b.val) (ModularGroup.T • τ) =
          ModularGroup.T • matAct (mat23Shift (f b).val) (det_mat23Shift (f b).val) τ := by
        ext
        rw [matAct_mat23Shift_coe, modular_T_smul, UpperHalfPlane.coe_vadd, ofReal_one,
          modular_T_smul, UpperHalfPlane.coe_vadd, ofReal_one, matAct_mat23Shift_coe, hb16, hf0]
        norm_num; ring
      rw [hact, A_fun_T]
    · have hfs : (f b).val = b.val + 1 := by dsimp [f]; omega
      have hact : matAct (mat23Shift b.val) (det_mat23Shift b.val) (ModularGroup.T • τ) =
          matAct (mat23Shift (f b).val) (det_mat23Shift (f b).val) τ := by
        ext
        rw [matAct_mat23Shift_coe, modular_T_smul, UpperHalfPlane.coe_vadd, ofReal_one,
          matAct_mat23Shift_coe, hfs]
        push_cast; ring
      rw [hact]
  rw [h17_T, hsum_T]

def bp23List : List (Fin 23) :=
  [0, 14, 13, 2, 7, 9, 3, 5, 10, 22, 21, 12, 4, 15, 18, 1, 19, 0, 16, 11, 17, 20, 8]

def bp23 (b : Fin 23) : Fin 23 := bp23List.getD b.val 0

lemma bp23_ne6 : ∀ b : Fin 23, b ≠ 17 → bp23 b ≠ 6 := by decide
lemma bp23_inj : ∀ b₁ b₂ : Fin 23, b₁ ≠ 17 → b₂ ≠ 17 → bp23 b₁ = bp23 b₂ → b₁ = b₂ := by decide
lemma bp23_surj : ∀ b' : Fin 23, b' ≠ 6 → ∃ b : Fin 23, b ≠ 17 ∧ bp23 b = b' := by decide
lemma bp23_mod23 : ∀ b : Fin 23, b ≠ 17 →
    ((4 * (b.val : ℤ) + 1) * ((bp23 b).val : ℤ) - (b.val : ℤ)) % 23 = 0 := by decide

lemma T23_A22_fun_V (τ : ℍ) :
    T23_A22_fun (V_mat • τ) = (4 * (τ : ℂ) + 1) ^ 11 * T23_A22_fun τ := by
  let term : Fin 23 → ℂ := fun b =>
    A_fun (matAct (mat23Shift b.val) (det_mat23Shift b.val) (V_mat • τ)) ^ 22
  let term0 : Fin 23 → ℂ := fun b =>
    A_fun (matAct (mat23Shift b.val) (det_mat23Shift b.val) τ) ^ 22
  have hb4_eq : (1 / 23 : ℂ) * term 17 =
      (4 * (τ : ℂ) + 1) ^ 11 * ((-(23 : ℂ) ^ 10) * A_fun (matAct mat23Mul det_mat23Mul τ) ^ 22) := by
    let M4 : Matrix (Fin 2) (Fin 2) ℤ := !![3, 17; 4, 23]
    have hM4det : M4.det = 1 := by decide
    have hM4mem : (⟨M4, hM4det⟩ : SL(2, ℤ)) ∈ CongruenceSubgroup.Gamma0 4 := by
      change (((M4 1 0 : ℤ) : ZMod 4)) = 0; decide
    let γ4 : CongruenceSubgroup.Gamma0 4 := ⟨⟨M4, hM4det⟩, hM4mem⟩
    have hγ4_coe : ((γ4 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = M4 := rfl
    have hmat_eq : mat23Shift 17 * (V_mat : Matrix (Fin 2) (Fin 2) ℤ) =
        ((γ4 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * mat23Mul := by
      rw [hγ4_coe]; ext i j; fin_cases i <;> fin_cases j <;> decide
    have hact_eq : matAct (mat23Shift 17) (det_mat23Shift 17) (V_mat • τ) =
        (γ4 : SL(2, ℤ)) • matAct mat23Mul det_mat23Mul τ := by
      rw [← matAct_SL2Z V_mat τ, ← matAct_mul _ _ (det_mat23Shift 17) (by rw [V_mat.det_coe]; norm_num),
        ← matAct_SL2Z (γ4 : SL(2, ℤ)),
        ← matAct_mul _ _ (by rw [(γ4 : SL(2, ℤ)).det_coe]; norm_num) det_mat23Mul]
      ext; simp only [matAct, hmat_eq]
    have hfac : ((γ4 : SL(2, ℤ)) 1 0 : ℂ) * (matAct mat23Mul det_mat23Mul τ : ℂ) +
        ((γ4 : SL(2, ℤ)) 1 1 : ℂ) = 23 * (4 * (τ : ℂ) + 1) := by
      have h10 : ((γ4 : SL(2, ℤ)) 1 0 : ℂ) = 4 := by exact_mod_cast (by decide : M4 1 0 = 4)
      have h11 : ((γ4 : SL(2, ℤ)) 1 1 : ℂ) = 23 := by exact_mod_cast (by decide : M4 1 1 = 23)
      rw [h10, h11, matAct_mat23Mul_coe]
      ring
    dsimp only [term]
    change (1 / 23 : ℂ) * A_fun (matAct (mat23Shift 17) (det_mat23Shift 17) (V_mat • τ)) ^ 22 = _
    have hχ : chi4Gamma γ4 = -1 := by unfold chi4Gamma; rw [if_neg (by change ¬ (23:ℤ)%4=1; decide)]
    rw [hact_eq, theta_pow22_transform γ4 _, hfac, hχ]
    ring
  have hinf_eq : (-(23 : ℂ) ^ 10) * A_fun (matAct mat23Mul det_mat23Mul (V_mat • τ)) ^ 22 =
      (4 * (τ : ℂ) + 1) ^ 11 * ((1 / 23 : ℂ) * term0 6) := by
    let Minf : Matrix (Fin 2) (Fin 2) ℤ := !![23, -6; 4, -1]
    have hMinfdet : Minf.det = 1 := by decide
    have hMinfmem : (⟨Minf, hMinfdet⟩ : SL(2, ℤ)) ∈ CongruenceSubgroup.Gamma0 4 := by
      change (((Minf 1 0 : ℤ) : ZMod 4)) = 0; decide
    let γinf : CongruenceSubgroup.Gamma0 4 := ⟨⟨Minf, hMinfdet⟩, hMinfmem⟩
    have hγinf_coe : ((γinf : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = Minf := rfl
    have hmat_eq : mat23Mul * (V_mat : Matrix (Fin 2) (Fin 2) ℤ) =
        ((γinf : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * mat23Shift 6 := by
      rw [hγinf_coe]; ext i j; fin_cases i <;> fin_cases j <;> decide
    have hact_eq : matAct mat23Mul det_mat23Mul (V_mat • τ) =
        (γinf : SL(2, ℤ)) • matAct (mat23Shift 6) (det_mat23Shift 6) τ := by
      rw [← matAct_SL2Z V_mat τ, ← matAct_mul _ _ det_mat23Mul (by rw [V_mat.det_coe]; norm_num),
        ← matAct_SL2Z (γinf : SL(2, ℤ)),
        ← matAct_mul _ _ (by rw [(γinf : SL(2, ℤ)).det_coe]; norm_num) (det_mat23Shift 6)]
      ext; simp only [matAct, hmat_eq]
    have hfac : ((γinf : SL(2, ℤ)) 1 0 : ℂ) * (matAct (mat23Shift 6) (det_mat23Shift 6) τ : ℂ) +
        ((γinf : SL(2, ℤ)) 1 1 : ℂ) = (4 * (τ : ℂ) + 1) / 23 := by
      have h10 : ((γinf : SL(2, ℤ)) 1 0 : ℂ) = 4 := by exact_mod_cast (by decide : Minf 1 0 = 4)
      have h11 : ((γinf : SL(2, ℤ)) 1 1 : ℂ) = -1 := by exact_mod_cast (by decide : Minf 1 1 = -1)
      rw [h10, h11, matAct_mat23Shift_coe]
      norm_num; ring
    dsimp only [term0]
    change (-(23 : ℂ) ^ 10) * A_fun (matAct mat23Mul det_mat23Mul (V_mat • τ)) ^ 22 =
      (4 * (τ : ℂ) + 1) ^ 11 * ((1 / 23 : ℂ) * A_fun (matAct (mat23Shift 6) (det_mat23Shift 6) τ) ^ 22)
    have hχ : chi4Gamma γinf = -1 := by unfold chi4Gamma; rw [if_neg (by change ¬ (-1:ℤ)%4=1; decide)]
    rw [hact_eq, theta_pow22_transform γinf _, hfac, hχ]
    ring
  have h16_eq : ∑ b ∈ Finset.univ.erase (17 : Fin 23), term b =
      (4 * (τ : ℂ) + 1) ^ 11 * ∑ b' ∈ Finset.univ.erase (6 : Fin 23), term0 b' := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun b _ => bp23 b) ?_ ?_ ?_ ?_
    · intro b hb
      rw [Finset.mem_erase] at hb ⊢
      exact ⟨bp23_ne6 b hb.1, Finset.mem_univ _⟩
    · intro b₁ hb₁ b₂ hb₂ heq
      rw [Finset.mem_erase] at hb₁ hb₂
      exact bp23_inj b₁ b₂ hb₁.1 hb₂.1 heq
    · intro b' hb'
      rw [Finset.mem_erase] at hb'
      obtain ⟨b, hb4, rfl⟩ := bp23_surj b' hb'.1
      exact ⟨b, Finset.mem_erase.mpr ⟨hb4, Finset.mem_univ _⟩, rfl⟩
    · intro b hb
      rw [Finset.mem_erase] at hb
      let b' := bp23 b
      have hdiv17 := bp23_mod23 b hb.1
      let m : ℤ := ((4 * (b.val : ℤ) + 1) * (b'.val : ℤ) - (b.val : ℤ)) / 23
      have hm_eq : 23 * m = (4 * (b.val : ℤ) + 1) * (b'.val : ℤ) - (b.val : ℤ) :=
        Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hdiv17)
      let Mb : Matrix (Fin 2) (Fin 2) ℤ := !![4 * (b.val : ℤ) + 1, -m; 92, 1 - 4 * (b'.val : ℤ)]
      have hMbdet : Mb.det = 1 := by
        rw [Matrix.det_fin_two]
        simp only [Mb, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
        linarith
      have hMbmem : (⟨Mb, hMbdet⟩ : SL(2, ℤ)) ∈ CongruenceSubgroup.Gamma0 4 := by
        change (((92 : ℤ) : ZMod 4)) = 0; decide
      let γb : CongruenceSubgroup.Gamma0 4 := ⟨⟨Mb, hMbdet⟩, hMbmem⟩
      have hγb_coe : ((γb : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = Mb := rfl
      have hmat_eq : mat23Shift b.val * (V_mat : Matrix (Fin 2) (Fin 2) ℤ) =
          ((γb : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * mat23Shift b'.val := by
        rw [hγb_coe]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [mat23Shift, V_mat, Mb, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
      have hact_eq : matAct (mat23Shift b.val) (det_mat23Shift b.val) (V_mat • τ) =
          (γb : SL(2, ℤ)) • matAct (mat23Shift b'.val) (det_mat23Shift b'.val) τ := by
        rw [← matAct_SL2Z V_mat τ, ← matAct_mul _ _ (det_mat23Shift b.val) (by rw [V_mat.det_coe]; norm_num),
          ← matAct_SL2Z (γb : SL(2, ℤ)),
          ← matAct_mul _ _ (by rw [(γb : SL(2, ℤ)).det_coe]; norm_num) (det_mat23Shift b'.val)]
        ext; simp only [matAct, hmat_eq]
      have hfac : ((γb : SL(2, ℤ)) 1 0 : ℂ) * (matAct (mat23Shift b'.val) (det_mat23Shift b'.val) τ : ℂ) +
          ((γb : SL(2, ℤ)) 1 1 : ℂ) = 4 * (τ : ℂ) + 1 := by
        have h10 : ((γb : SL(2, ℤ)) 1 0 : ℂ) = 92 := by
          change ((Mb 1 0 : ℤ) : ℂ) = 92; simp [Mb]
        have h11 : ((γb : SL(2, ℤ)) 1 1 : ℂ) = 1 - 4 * (b'.val : ℂ) := by
          change ((Mb 1 1 : ℤ) : ℂ) = 1 - 4 * (b'.val : ℂ); simp [Mb]
        rw [h10, h11, matAct_mat23Shift_coe]
        push_cast; ring
      dsimp only [term, term0]
      have hχ : chi4Gamma γb = 1 := by
        unfold chi4Gamma
        have hgood : ((γb : SL(2,ℤ)) 1 1 : ℤ) % 4 = 1 := by
          change (1-4*(b'.val : ℤ))%4=1
          omega
        rw [if_pos hgood]
      rw [hact_eq, theta_pow22_transform γb _, hfac, hχ, one_mul]
  unfold T23_A22_fun
  change (1 / 23 : ℂ) * ∑ b : Fin 23, term b +
      (-(23 : ℂ) ^ 10) * A_fun (matAct mat23Mul det_mat23Mul (V_mat • τ)) ^ 22 =
    (4 * (τ : ℂ) + 1) ^ 11 * ((1 / 23 : ℂ) * ∑ b : Fin 23, term0 b +
      (-(23 : ℂ) ^ 10) * A_fun (matAct mat23Mul det_mat23Mul τ) ^ 22)
  rw [← Finset.add_sum_erase Finset.univ term (Finset.mem_univ (17 : Fin 23)),
    ← Finset.add_sum_erase Finset.univ term0 (Finset.mem_univ (6 : Fin 23))]
  calc (1 / 23 : ℂ) * (term 17 + ∑ b ∈ Finset.univ.erase 17, term b) +
        (-(23 : ℂ) ^ 10) * A_fun (matAct mat23Mul det_mat23Mul (V_mat • τ)) ^ 22
      = (1 / 23 : ℂ) * term 17 + (1 / 23 : ℂ) * ∑ b ∈ Finset.univ.erase 17, term b +
          (-(23 : ℂ) ^ 10) * A_fun (matAct mat23Mul det_mat23Mul (V_mat • τ)) ^ 22 := by ring
    _ = (4 * (τ : ℂ) + 1) ^ 11 * ((-(23 : ℂ) ^ 10) * A_fun (matAct mat23Mul det_mat23Mul τ) ^ 22) +
          (1 / 23 : ℂ) * ((4 * (τ : ℂ) + 1) ^ 11 * ∑ b' ∈ Finset.univ.erase 6, term0 b') +
          (4 * (τ : ℂ) + 1) ^ 11 * ((1 / 23 : ℂ) * term0 6) := by
        rw [hb4_eq, h16_eq, hinf_eq]
    _ = _ := by ring


end
end WeiLevelFour
end

section
namespace WeiLevelFour
open Finset Complex UpperHalfPlane Filter Topology Asymptotics
open Matrix Matrix.SpecialLinearGroup ModularForm
open scoped Real MatrixGroups CongruenceSubgroup Manifold
noncomputable section
lemma mdiff_comp_matAct_upper {f : ℍ → ℂ} (hf : MDiff f)
    (M : Matrix (Fin 2) (Fin 2) ℤ) (hM0 : 0 < M 0 0) (hMd : 0 < M 1 1) (hMc : M 1 0 = 0) :
    MDiff (fun τ : ℍ => f (matAct M (by rw [Matrix.det_fin_two, hMc]; simp; exact mul_pos hM0 hMd) τ)) := by
  intro τ
  let hMdet : 0 < M.det := by rw [Matrix.det_fin_two, hMc]; simp; exact mul_pos hM0 hMd
  rw [UpperHalfPlane.mdifferentiableAt_iff]
  let φ : ℂ → ℂ := fun z => ((M 0 0 : ℂ) * z + (M 0 1 : ℂ)) / (M 1 1 : ℂ)
  have hφ_im : ∀ z : ℂ, 0 < z.im → 0 < (φ z).im := by
    intro z hz
    dsimp only [φ]
    rw [show ((M 1 1 : ℂ)) = ((M 1 1 : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_im]
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
      add_zero]
    exact div_pos (mul_pos (Int.cast_pos.mpr hM0) hz) (Int.cast_pos.mpr hMd)
  have hEq : ((fun τ' => f (matAct M hMdet τ')) ∘ UpperHalfPlane.ofComplex) =ᶠ[𝓝 (τ : ℂ)]
      ((f ∘ UpperHalfPlane.ofComplex) ∘ φ) := by
    filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hz
    have hof : (UpperHalfPlane.ofComplex z : ℂ) = z :=
      congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos hz)
    have hact_coe : (matAct M hMdet (UpperHalfPlane.ofComplex z) : ℂ) = φ z := by
      simp only [matAct, hof, hMc, Int.cast_zero, zero_mul, zero_add]
      rfl
    have hact_eq : matAct M hMdet (UpperHalfPlane.ofComplex z) = UpperHalfPlane.ofComplex (φ z) := by
      ext
      rw [hact_coe, congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos (hφ_im z hz))]
    change f (matAct M hMdet (UpperHalfPlane.ofComplex z)) = f (UpperHalfPlane.ofComplex (φ z))
    rw [hact_eq]
  have hφ_eq : φ (τ : ℂ) = (matAct M hMdet τ : ℂ) := by
    simp only [φ, matAct, hMc, Int.cast_zero, zero_mul, zero_add]
  have hf_diff : DifferentiableAt ℂ (f ∘ UpperHalfPlane.ofComplex) (φ (τ : ℂ)) := by
    rw [hφ_eq]
    exact UpperHalfPlane.mdifferentiableAt_iff.mp (hf (matAct M hMdet τ))
  have hφ_diff : DifferentiableAt ℂ φ (τ : ℂ) :=
    ((differentiableAt_id.const_mul _).add_const _).div_const _
  exact (hf_diff.comp (τ : ℂ) hφ_diff).congr_of_eventuallyEq hEq

lemma slash_SL2Z_add (k : ℤ) (f g : ℍ → ℂ) (γ : SL(2, ℤ)) :
    ((f + g) ∣[k] γ) = (f ∣[k] γ) + (g ∣[k] γ) := by
  ext τ
  simp only [slash_SL2Z_apply, Pi.add_apply]
  ring

lemma slash_SL2Z_smul (k : ℤ) (c : ℂ) (f : ℍ → ℂ) (γ : SL(2, ℤ)) :
    ((c • f) ∣[k] γ) = c • (f ∣[k] γ) := by
  ext τ
  simp only [slash_SL2Z_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma slash_SL2Z_sum {ι : Type*} (k : ℤ) (s : Finset ι) (F : ι → ℍ → ℂ) (γ : SL(2, ℤ)) :
    ((∑ i ∈ s, F i) ∣[k] γ) = ∑ i ∈ s, (F i ∣[k] γ) := by
  ext τ
  simp only [slash_SL2Z_apply, Finset.sum_apply, Finset.mul_sum]

lemma mdiff_sum {ι : Type*} (s : Finset ι) (F : ι → ℍ → ℂ)
    (hF : ∀ i ∈ s, MDiff (F i)) : MDiff (fun τ : ℍ => ∑ i ∈ s, F i τ) := by
  classical
  intro τ
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact mdifferentiableAt_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self _ _) τ).add (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

lemma bounded_theta_product23 (M : Matrix (Fin 2) (Fin 2) ℤ)
    (h0 : 0 < M 0 0) (hd : 0 < M 1 1) (hc : M 1 0 = 0) (g : SL(2, ℤ)) :
    IsBoundedAtImInfty
      ((fun τ : ℍ => A_fun τ ^ 2 * A_fun (matAct M (by rw [Matrix.det_fin_two, hc]; simp; exact mul_pos h0 hd) τ) ^ 22) ∣[(12:ℤ)] g) := by
  obtain ⟨D, t, hD, _, hD'⟩ := upper_tri_factor_bound M h0 hd hc false g
  obtain ⟨E, t', hE, _, hE'⟩ := upper_tri_factor_bound (1 : Matrix (Fin 2) (Fin 2) ℤ) (by decide) (by decide) (by decide) false g
  refine isBoundedAtImInfty_slash_of_bound (A:=max t t') (mul_nonneg (pow_nonneg hE 2) (pow_nonneg hD 22)) ?_
  intro τ hτ
  have hd' := hD' τ ((le_max_left _ _).trans hτ)
  have he' := hE' τ ((le_max_right _ _).trans hτ)
  simp only [Bool.false_eq_true, ↓reduceIte] at hd' he'
  have h1 (z : ℍ) (h : 0 < (1 : Matrix (Fin 2) (Fin 2) ℤ).det) :
      matAct 1 h z = z := by ext; simp [matAct]
  rw [h1] at he'
  let v : ℝ := ‖(g 1 0 : ℂ) * (τ : ℂ) + (g 1 1 : ℂ)‖
  have hv : 0 ≤ v := norm_nonneg _
  have hp : (v ^ (1/2:ℝ))^24 = v^((12:ℤ):ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hv]
    norm_num
  change ‖A_fun (g • τ)^2 * A_fun (matAct M _ (g • τ))^22‖ ≤ _
  rw [norm_mul,norm_pow,norm_pow]
  calc
    _ ≤ (E * v^(1/2:ℝ))^2 * (D * v^(1/2:ℝ))^22 :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) he' _) (pow_le_pow_left₀ (norm_nonneg _) hd' _)
        (by positivity) (by positivity)
    _ = E^2*D^22 * (v^(1/2:ℝ))^24 := by ring
    _ = _ := by rw [hp]

def neutralT23 (τ : ℍ) := A_fun τ^2 * T23_A22_fun τ

def neutralT23Form : ModularForm Γ₀4 12 :=
  mkModularForm_Gamma04 ⟨6,rfl⟩ neutralT23
    (fun τ => by unfold neutralT23; rw [A_fun_T,T23_A22_fun_T])
    (fun τ => by
      unfold neutralT23
      rw [A_fun_V,T23_A22_fun_V,mul_pow]
      have hne : (4:ℂ)*τ+1 ≠ 0 := fun h => by
        have he := congrArg Complex.im h
        simp at he
        linarith [τ.im_pos]
      rw [cpow_half_sq hne]
      norm_cast
      ring)
    (fun τ => by
      have h1 : MDiff (fun z : ℍ => ∑ b : Fin 23, A_fun (matAct (mat23Shift b.val) (det_mat23Shift b.val) z)^22) :=
        mdiff_sum Finset.univ _ fun b _ =>
          (mdiff_comp_matAct_upper mdiff_A_fun _ (mat23Shift_00 b.val) (mat23Shift_11 b.val) (mat23Shift_10 b.val)).pow 22
      have h2 : MDiff (fun z : ℍ => A_fun (matAct mat23Mul det_mat23Mul z)^22) :=
        (mdiff_comp_matAct_upper mdiff_A_fun _ (by decide) (by decide) (by decide)).pow 22
      exact ((mdiff_A_fun τ).pow 2).mul ((mdifferentiableAt_const.mul (h1 τ)).add (mdifferentiableAt_const.mul (h2 τ))))
    (fun γ => by
      let f (b : Fin 23) (τ : ℍ) := A_fun τ^2 * A_fun (matAct (mat23Shift b.val) (det_mat23Shift b.val) τ)^22
      let fInf (τ : ℍ) := A_fun τ^2 * A_fun (matAct mat23Mul det_mat23Mul τ)^22
      have heq : neutralT23 = (1/23:ℂ) • (∑ b, f b) + (-(23:ℂ)^10) • fInf := by
        funext τ
        simp only [neutralT23,T23_A22_fun,Pi.add_apply,Pi.smul_apply,Finset.sum_apply,smul_eq_mul,f,fInf]
        rw [mul_add, mul_left_comm (A_fun τ^2) (1/23:ℂ), Finset.mul_sum]
        ring
      rw [heq,slash_SL2Z_add,slash_SL2Z_smul,slash_SL2Z_smul,slash_SL2Z_sum]
      exact isBoundedAtImInfty_add (isBoundedAtImInfty_smul _ (isBoundedAtImInfty_sum _ _ fun b _ =>
        bounded_theta_product23 (mat23Shift b.val) (mat23Shift_00 b.val) (mat23Shift_11 b.val) (mat23Shift_10 b.val) γ))
        (isBoundedAtImInfty_smul _ (bounded_theta_product23 mat23Mul (by decide) (by decide) (by decide) γ)))

end
end WeiLevelFour
end

section
namespace WeiLevelFour
open Finset PowerSeries Complex UpperHalfPlane Filter Topology Asymptotics
open Matrix Matrix.SpecialLinearGroup ModularForm
open scoped Real MatrixGroups CongruenceSubgroup Manifold BigOperators
noncomputable section
def aPow : ℕ → ℕ → ℤ
  | 0, n => if n = 0 then 1 else 0
  | m + 1, n => intCauchyMul (aPow m) aZ n

def bPow : ℕ → ℕ → ℤ
  | 0, n => if n = 0 then 1 else 0
  | m + 1, n => intCauchyMul (bPow m) bZ n

lemma coeff_mk_mul (u v : ℕ → ℤ) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.mk u * PowerSeries.mk v) = intCauchyMul u v n := by
  rw [PowerSeries.coeff_mul, intCauchyMul]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp

lemma mk_aPow (m : ℕ) : PowerSeries.mk (aPow m) = (PowerSeries.mk aZ) ^ m := by
  induction m with
  | zero =>
    ext n
    simp [aPow, PowerSeries.coeff_one]
  | succ m ih =>
    rw [pow_succ, ← ih]
    ext n
    rw [PowerSeries.coeff_mk, coeff_mk_mul]
    rfl

lemma mk_bPow (m : ℕ) : PowerSeries.mk (bPow m) = (PowerSeries.mk bZ) ^ m := by
  induction m with
  | zero =>
    ext n
    simp [bPow, PowerSeries.coeff_one]
  | succ m ih =>
    rw [pow_succ, ← ih]
    ext n
    rw [PowerSeries.coeff_mk, coeff_mk_mul]
    rfl

lemma hasSum_aPow_and_norm (m : ℕ) (τ : ℍ) :
    HasSum (fun n : ℕ => ((aPow m n : ℤ) : ℂ) • Function.Periodic.qParam (1 : ℝ) (τ : ℂ) ^ n)
        (A_fun τ ^ m) ∧
      Summable (fun n : ℕ => ‖((aPow m n : ℤ) : ℂ) * Function.Periodic.qParam (1 : ℝ) (τ : ℂ) ^ n‖) := by
  induction m with
  | zero =>
    have h0 : HasSum (fun n : ℕ => ((aPow 0 n : ℤ) : ℂ) • Function.Periodic.qParam (1 : ℝ) (τ : ℂ) ^ n) 1 := by
      have hpt : (fun n : ℕ => ((aPow 0 n : ℤ) : ℂ) • Function.Periodic.qParam (1 : ℝ) (τ : ℂ) ^ n) =
          fun n => if n = 0 then (1 : ℂ) else 0 := by
        ext n; by_cases h : n = 0 <;> simp [aPow, h]
      rw [hpt]
      exact hasSum_ite_eq 0 (1 : ℂ)
    have hn : Summable (fun n : ℕ => ‖((aPow 0 n : ℤ) : ℂ) * Function.Periodic.qParam (1 : ℝ) (τ : ℂ) ^ n‖) := by
      have hpt : (fun n : ℕ => ‖((aPow 0 n : ℤ) : ℂ) * Function.Periodic.qParam (1 : ℝ) (τ : ℂ) ^ n‖) =
          fun n => if n = 0 then (1 : ℝ) else 0 := by
        ext n; by_cases h : n = 0 <;> simp [aPow, h]
      rw [hpt]
      exact (hasSum_ite_eq 0 (1 : ℝ)).summable
    rw [pow_zero]
    exact ⟨h0, hn⟩
  | succ m ih =>
    have hstep := hasSum_intCauchyMul ih.1 (A_fun_hasSum τ) ih.2
      (summable_norm_linear_qParam norm_aZ_le (norm_qParam_lt_one τ))
    simpa [aPow, pow_succ] using hstep

lemma hasSum_bPow_and_norm (m : ℕ) (τ : ℍ) :
    HasSum (fun n : ℕ => ((bPow m n : ℤ) : ℂ) • Function.Periodic.qParam (1 : ℝ) (τ : ℂ) ^ n)
        (B_fun τ ^ m) ∧
      Summable (fun n : ℕ => ‖((bPow m n : ℤ) : ℂ) * Function.Periodic.qParam (1 : ℝ) (τ : ℂ) ^ n‖) := by
  induction m with
  | zero =>
    have h0 : HasSum (fun n : ℕ => ((bPow 0 n : ℤ) : ℂ) • Function.Periodic.qParam (1 : ℝ) (τ : ℂ) ^ n) 1 := by
      have hpt : (fun n : ℕ => ((bPow 0 n : ℤ) : ℂ) • Function.Periodic.qParam (1 : ℝ) (τ : ℂ) ^ n) =
          fun n => if n = 0 then (1 : ℂ) else 0 := by
        ext n; by_cases h : n = 0 <;> simp [bPow, h]
      rw [hpt]
      exact hasSum_ite_eq 0 (1 : ℂ)
    have hn : Summable (fun n : ℕ => ‖((bPow 0 n : ℤ) : ℂ) * Function.Periodic.qParam (1 : ℝ) (τ : ℂ) ^ n‖) := by
      have hpt : (fun n : ℕ => ‖((bPow 0 n : ℤ) : ℂ) * Function.Periodic.qParam (1 : ℝ) (τ : ℂ) ^ n‖) =
          fun n => if n = 0 then (1 : ℝ) else 0 := by
        ext n; by_cases h : n = 0 <;> simp [bPow, h]
      rw [hpt]
      exact (hasSum_ite_eq 0 (1 : ℝ)).summable
    rw [pow_zero]
    exact ⟨h0, hn⟩
  | succ m ih =>
    have hstep := hasSum_intCauchyMul ih.1 (B_fun_hasSum τ) ih.2
      (summable_norm_linear_qParam norm_bZ_le (norm_qParam_lt_one τ))
    simpa [bPow, pow_succ] using hstep

lemma roots_of_unity_sum (N : ℕ) (hN : 0 < N) (m : ℕ) :
    (∑ b : Fin N, (Complex.exp (2 * ↑Real.pi * Complex.I / (N : ℂ))) ^ (b.val * m)) =
      if N ∣ m then (N : ℂ) else 0 := by
  let ω : ℂ := Complex.exp (2 * ↑Real.pi * Complex.I / (N : ℂ))
  have hωN : ω ^ N = 1 := by
    dsimp only [ω]
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne')]
    exact Complex.exp_two_pi_mul_I
  have hfn : (∑ b : Fin N, ω ^ (b.val * m)) = ∑ b ∈ Finset.range N, (ω ^ m) ^ b := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [mul_comm b.val m, pow_mul]
  rw [hfn]
  by_cases hdiv : N ∣ m
  · obtain ⟨k, rfl⟩ := hdiv
    rw [if_pos (dvd_mul_right N k)]
    have h1 : ω ^ (N * k) = 1 := by rw [pow_mul, hωN, one_pow]
    simp [h1]
  · rw [if_neg hdiv]
    have hne : ω ^ m ≠ 1 := by
      intro h1
      dsimp only [ω] at h1
      rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have hre := congrArg Complex.re (congrArg (fun z : ℂ => z * (N : ℂ) / (2 * ↑Real.pi * Complex.I)) hk)
      have h2pi : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Complex.I_ne_zero, Real.pi_ne_zero]
      have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      have hmz : (m : ℂ) = (N : ℂ) * (k : ℂ) := by
        have h' : (m : ℂ) * (2 * ↑Real.pi * Complex.I) =
            ((N : ℂ) * (k : ℂ)) * (2 * ↑Real.pi * Complex.I) := by
          calc (m : ℂ) * (2 * ↑Real.pi * Complex.I)
              = (↑m * (2 * ↑Real.pi * Complex.I / ↑N)) * ↑N := by field_simp [hN0]
            _ = (↑k * (2 * ↑Real.pi * Complex.I)) * ↑N := by rw [hk]
            _ = ((N : ℂ) * (k : ℂ)) * (2 * ↑Real.pi * Complex.I) := by ring
        exact mul_right_cancel₀ h2pi h'
      have hre' := congrArg Complex.re hmz
      simp only [Complex.natCast_re, Complex.mul_re, Complex.natCast_im, Complex.intCast_re,
        Complex.intCast_im, mul_zero, sub_zero] at hre'
      have hint : (m : ℤ) = (N : ℤ) * k := by exact_mod_cast hre'
      have hdvd : N ∣ m := Int.natCast_dvd_natCast.mp ⟨k, hint⟩
      exact hdiv hdvd
    have hgeom : (∑ b ∈ Finset.range N, (ω ^ m) ^ b) * (ω ^ m - 1) = (ω ^ m) ^ N - 1 :=
      geom_sum_mul _ N
    rw [← pow_mul, mul_comm m N, pow_mul, hωN, one_pow, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hne)


def t23Coefficient (n : ℕ) : ℤ :=
  aPow 22 (23*n) + (if 23 ∣ n then -(23^10)*aPow 22 (n/23) else 0)

lemma hasSum_T23 (τ : ℍ) :
    HasSum (fun n : ℕ => ((t23Coefficient n : ℤ) : ℂ) • Function.Periodic.qParam (1:ℝ) (τ:ℂ)^n)
      (T23_A22_fun τ) := by
  unfold t23Coefficient
  let x := Function.Periodic.qParam (1 : ℝ) (τ : ℂ)
  let r := Function.Periodic.qParam (1 : ℝ) ((τ : ℂ) / 23)
  let ω := Complex.exp (2 * ↑Real.pi * Complex.I / 23)
  have hr23 : r ^ 23 = x := by
    dsimp only [r, x, Function.Periodic.qParam]
    rw [Complex.ofReal_one, div_one, div_one, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have hterm : ∀ b : Fin 23,
      HasSum (fun m : ℕ => ((aPow 22 m : ℤ) : ℂ) * ω ^ (b.val * m) * r ^ m)
        (A_fun (matAct (mat23Shift b.val) (det_mat23Shift b.val) τ) ^ 22) := by
    intro b
    have hs := (hasSum_aPow_and_norm 22 (matAct (mat23Shift b.val) (det_mat23Shift b.val) τ)).1
    have hq : Function.Periodic.qParam (1 : ℝ) (matAct (mat23Shift b.val) (det_mat23Shift b.val) τ : ℂ) =
        ω ^ b.val * r := by
      dsimp only [ω, r, Function.Periodic.qParam]
      rw [matAct_mat23Shift_coe, Complex.ofReal_one, div_one, div_one, ← Complex.exp_nat_mul,
        ← Complex.exp_add]
      congr 1; push_cast; ring
    simp_rw [hq, mul_pow, ← pow_mul, smul_eq_mul] at hs
    refine hs.congr_fun fun m => ?_
    ring
  have hsum_b : HasSum (fun m : ℕ =>
      (∑ b : Fin 23, ((aPow 22 m : ℤ) : ℂ) * ω ^ (b.val * m) * r ^ m))
      (∑ b : Fin 23, A_fun (matAct (mat23Shift b.val) (det_mat23Shift b.val) τ) ^ 22) :=
    hasSum_sum fun b _ => hterm b
  have hsum_b' : HasSum (fun m : ℕ => if 23 ∣ m then ((aPow 22 m : ℤ) : ℂ) • r ^ m else 0)
      ((1 / 23 : ℂ) * ∑ b : Fin 23, A_fun (matAct (mat23Shift b.val) (det_mat23Shift b.val) τ) ^ 22) := by
    have hmul := hsum_b.mul_left (1 / 23 : ℂ)
    refine hmul.congr_fun fun m => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    dsimp only [ω]
    rw [show (23 : ℂ) = ((23 : ℕ) : ℂ) by norm_num, roots_of_unity_sum 23 (by decide) m]
    split_ifs <;> simp [smul_eq_mul]
    ring
  have hinj : Function.Injective (fun k : ℕ => 23 * k) := fun a b h => by dsimp at h; omega
  have hcomp1 : HasSum (fun k : ℕ => ((aPow 22 (23 * k) : ℤ) : ℂ) • x ^ k)
      ((1 / 23 : ℂ) * ∑ b : Fin 23, A_fun (matAct (mat23Shift b.val) (det_mat23Shift b.val) τ) ^ 22) := by
    have hcomp1_aux : HasSum
        ((fun m : ℕ => if 23 ∣ m then ((aPow 22 m : ℤ) : ℂ) • r ^ m else 0) ∘ (fun k : ℕ => 23 * k))
        ((1 / 23 : ℂ) * ∑ b : Fin 23, A_fun (matAct (mat23Shift b.val) (det_mat23Shift b.val) τ) ^ 22) := by
      rw [Function.Injective.hasSum_iff hinj (fun m hm => ?_)]
      · exact hsum_b'
      · rw [if_neg]
        intro hdvd; apply hm
        obtain ⟨k, rfl⟩ := hdvd
        exact ⟨k, rfl⟩
    refine hcomp1_aux.congr_fun fun k => ?_
    rw [Function.comp_apply, if_pos (dvd_mul_right 23 k), pow_mul, hr23]
  have h23τ : HasSum (fun m : ℕ => if 23 ∣ m then (((-(23 ^ 10) * aPow 22 (m / 23) : ℤ) : ℂ)) • x ^ m else 0)
      ((-(23 : ℂ) ^ 10) * A_fun (matAct mat23Mul det_mat23Mul τ) ^ 22) := by
    have hs := ((hasSum_aPow_and_norm 22 (matAct mat23Mul det_mat23Mul τ)).1).mul_left ((-(23 : ℂ) ^ 10))
    have hq : Function.Periodic.qParam (1 : ℝ) (matAct mat23Mul det_mat23Mul τ : ℂ) = x ^ 23 := by
      dsimp only [x, Function.Periodic.qParam]
      rw [matAct_mat23Mul_coe, Complex.ofReal_one, div_one, div_one, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    simp_rw [hq, ← pow_mul, smul_eq_mul] at hs
    refine (Function.Injective.hasSum_iff hinj (fun m hm => ?_)).mp ?_
    · rw [if_neg]
      intro hdvd; apply hm
      obtain ⟨k, rfl⟩ := hdvd
      exact ⟨k, rfl⟩
    · refine hs.congr_fun fun k => ?_
      rw [Function.comp_apply, if_pos (dvd_mul_right 23 k), Nat.mul_div_cancel_left _ (by decide),
        smul_eq_mul, mul_comm 23 k]
      push_cast; ring
  have htot := hcomp1.add h23τ
  change HasSum _ (T23_A22_fun τ)
  refine htot.congr_fun fun m => ?_
  dsimp only [x]
  split_ifs
  · push_cast; simp [smul_eq_mul]; ring
  · push_cast; simp [smul_eq_mul]


lemma qExpansion_neutralT23 (n : ℕ) :
    coeff n (qExpansion 1 neutralT23Form) = (intCauchyMul (aPow 2) t23Coefficient n : ℂ) := by
  symm
  refine ModularFormClass.qExpansion_coeff_unique (F := ModularForm Γ₀4 12)
    (c := fun k => (intCauchyMul (aPow 2) t23Coefficient k : ℂ)) (f := neutralT23Form)
    one_pos one_mem_strictPeriods_Gamma04 (fun τ => ?_) n
  have h := hasSum_T23 τ
  obtain ⟨ha,has⟩ := hasSum_aPow_and_norm 2 τ
  have ht : Summable (fun n : ℕ => ‖(t23Coefficient n : ℂ)*Function.Periodic.qParam (1:ℝ) (τ:ℂ)^n‖) := by
    simpa only [smul_eq_mul] using h.summable.norm
  exact (hasSum_intCauchyMul ha h has ht).1

end
end WeiLevelFour
end

section
namespace WeiLevelFour
noncomputable section
open Finset
private lemma sum_Icc_neg_pos (K : ℕ) (g : ℕ → ℤ) :
    ∑ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), g j.natAbs =
      g 0 + ∑ j ∈ Finset.range K, 2 * g (j + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hhi : ((K + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(K : ℤ)) (K : ℤ) := by
      simp [Finset.mem_Icc]
    have hlo : -((K + 1 : ℕ) : ℤ) ∉ insert ((K + 1 : ℕ) : ℤ) (Finset.Icc (-(K : ℤ)) (K : ℤ)) := by
      simp [Finset.mem_Icc]; omega
    have hIcc : Finset.Icc (-((K + 1 : ℕ) : ℤ)) ((K + 1 : ℕ) : ℤ) =
        insert (-((K + 1 : ℕ) : ℤ)) (insert ((K + 1 : ℕ) : ℤ) (Finset.Icc (-(K : ℤ)) (K : ℤ))) := by
      ext z
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert hlo, Finset.sum_insert hhi, ih,
      Int.natAbs_neg, Int.natAbs_natCast, Finset.sum_range_succ]
    ring

private lemma intCauchyMul_aZ_eq_sparse {u : ℕ → ℤ} {K k : ℕ} (hk : k ≤ K * K) :
    intCauchyMul u aZ k =
      u k + ∑ j ∈ Finset.range K, if (j + 1) * (j + 1) ≤ k then 2 * u (k - (j + 1) * (j + 1)) else 0 := by
  rw [intCauchyMul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => u x * aZ y)]
  have haZ_sum : ∀ m ≤ k, u (k - m) * aZ m =
      ∑ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), if j.natAbs ^ 2 = m then u (k - m) else 0 := by
    intro m hm
    rw [aZ]
    have hs : ∑ _j ∈ sqFib m, (1 : ℤ) =
        ∑ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), if j.natAbs ^ 2 = m then (1 : ℤ) else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext j
      simp only [mem_sqFib, Finset.mem_filter, Finset.mem_Icc, iff_and_self]
      intro hsq
      have hle : j.natAbs ≤ K := by nlinarith
      omega
    rw [hs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  have h1 : ∑ i ∈ Finset.range (k + 1), u i * aZ (k - i) =
      ∑ m ∈ Finset.range (k + 1), u (k - m) * aZ m := by
    conv_rhs => rw [← Finset.sum_range_reflect (fun m => u (k - m) * aZ m) (k + 1)]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hidx : k + 1 - 1 - i = k - i := by omega
    rw [hidx, Nat.sub_sub_self hik]
  rw [h1]
  have h2 : ∑ m ∈ Finset.range (k + 1), u (k - m) * aZ m =
      ∑ m ∈ Finset.range (k + 1), ∑ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        if j.natAbs ^ 2 = m then u (k - m) else 0 :=
    Finset.sum_congr rfl fun m hm => haZ_sum m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
  rw [h2, Finset.sum_comm]
  have hinner : ∀ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
      (∑ m ∈ Finset.range (k + 1), if j.natAbs ^ 2 = m then u (k - m) else 0) =
        if j.natAbs ^ 2 ≤ k then u (k - j.natAbs ^ 2) else 0 := by
    intro j _
    by_cases hj : j.natAbs ^ 2 ≤ k
    · rw [if_pos hj, Finset.sum_eq_single (j.natAbs ^ 2)]
      · simp
      · intro m _ hm; rw [if_neg (Ne.symm hm)]
      · intro hm; exfalso; exact hm (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    · rw [if_neg hj]
      refine Finset.sum_eq_zero fun m hm => ?_
      rw [if_neg]
      intro heq
      exact hj (heq ▸ Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
  rw [Finset.sum_congr rfl hinner,
    sum_Icc_neg_pos K (fun n => if n ^ 2 ≤ k then u (k - n ^ 2) else 0)]
  simp only [zero_pow (by decide : 2 ≠ 0), pow_two, zero_le, ↓reduceIte, tsub_zero]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> ring


open Polynomial
open scoped Polynomial
lemma coeff_digit_eval (P : ℕ[X]) (B k : ℕ) (hB : P.eval 1 < B) :
    P.coeff k = P.eval B / B^k % B := by
  induction k generalizing P with
  | zero =>
    have h (v : ℕ) : P.eval v = P.coeff 0 + P.divX.eval v * v := by
      have ht := congrArg (Polynomial.eval v) (Polynomial.divX_mul_X_add P)
      simpa [add_comm] using ht.symm
    have h0 := h 1
    simp only [mul_one] at h0
    rw [pow_zero, Nat.div_one, h B, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  | succ k ih =>
    have h (v : ℕ) : P.eval v = P.coeff 0 + P.divX.eval v * v := by
      have ht := congrArg (Polynomial.eval v) (Polynomial.divX_mul_X_add P)
      simpa [add_comm] using ht.symm
    have h0 := h 1
    simp only [mul_one] at h0
    have hd : P.eval B / B = P.divX.eval B := by
      rw [h B, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
    rw [← Polynomial.coeff_divX, ih _ (by omega), pow_succ', ← Nat.div_div_eq_div_mul, hd]

def squarePoly (K : ℕ) : ℕ[X] := 1 + ∑ j ∈ Finset.range K, (X^((j+1)*(j+1)))*C 2

def squareEval (K v : ℕ) : ℕ := 1 + ∑ j ∈ Finset.range K, v^((j+1)*(j+1))*2

lemma squarePoly_eval (K v : ℕ) : (squarePoly K).eval v = squareEval K v := by
  simp [squarePoly, squareEval, Polynomial.eval_finsetSum]

lemma squarePoly_coeff (m k K : ℕ) (hk : k ≤ K*K) :
    aPow m k = ((squarePoly K ^ m).coeff k : ℕ) := by
  induction m generalizing k with
  | zero => simp [aPow, Polynomial.coeff_one]
  | succ m ih =>
    rw [aPow, intCauchyMul_aZ_eq_sparse (K := K) hk, pow_succ, squarePoly, mul_add, mul_one,
      Polynomial.coeff_add, Finset.mul_sum, Polynomial.finsetSum_coeff, Nat.cast_add, Nat.cast_sum]
    rw [ih k hk]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, Polynomial.coeff_mul_C, Polynomial.coeff_mul_X_pow']
    split_ifs with h
    · rw [ih _ (by omega)]
      unfold squarePoly
      push_cast
      ring
    · simp

def packedSquare (K m k : ℕ) : ℕ :=
  let B := 2^((2*K+1).log2.succ*m+1)
  squareEval K B ^ m / B^k % B

lemma squareEval_one (K : ℕ) : squareEval K 1 = 2*K+1 := by simp [squareEval]; omega

lemma aPow_packed {m k K : ℕ} (hk : k ≤ K*K) :
    aPow m k = (packedSquare K m k : ℕ) := by
  rw [squarePoly_coeff m k K hk, coeff_digit_eval (squarePoly K^m) (2^((2*K+1).log2.succ*m+1)) k]
  · simp [packedSquare, Polynomial.eval_pow, squarePoly_eval]
  · rw [Polynomial.eval_pow, squarePoly_eval, squareEval_one, pow_succ, pow_mul]
    have h : 2*K+1 ≤ 2^(2*K+1).log2.succ := Nat.le_of_lt (Nat.lt_log2_self)
    have h2 := Nat.pow_le_pow_left h m
    have hpos : 0 < (2^(2*K+1).log2.succ)^m := by positivity
    omega
end
end WeiLevelFour
end

section
namespace WeiLevelFour
open Finset PowerSeries Complex UpperHalfPlane Filter Topology Asymptotics
open Matrix Matrix.SpecialLinearGroup ModularForm
open scoped Real MatrixGroups CongruenceSubgroup Manifold BigOperators
noncomputable section
def interpWeight (j : Fin 6) : ℤ :=
  ![41426511213648, -114133011789984, 93840787025920, -62563254476800, 4094689280, -1637875712] j

def interpMonoCoeff (j : Fin 6) (n : ℕ) : ℤ :=
  intCauchyMul (aPow (4*(6-j.val))) (bPow (4*j.val)) n

def interpCoeff (n : ℕ) : ℤ := ∑ j : Fin 6, interpWeight j * interpMonoCoeff j n

def interpMono (j : Fin 6) : ModularForm Γ₀4 12 :=
  ModularForm.mcast (by have := j.isLt; omega)
    ((A4_mf.pow (6-j.val)).mul (B4_mf.pow j.val)) rfl

def interpForm : ModularForm Γ₀4 12 :=
  ∑ j : Fin 6, (interpWeight j : ℝ) • interpMono j

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
lemma interpMono_apply (j : Fin 6) (τ : ℍ) :
    interpMono j τ = A_fun τ ^ (4*(6-j.val)) * B_fun τ ^ (4*j.val) := by
  simp only [interpMono, ModularForm.mcast_apply, ModularForm.coe_mul, ModularForm.coe_pow,
    Pi.mul_apply, Pi.pow_apply]
  change (A_fun τ ^ 4)^(6-j.val) * (B_fun τ ^ 4)^j.val = _
  rw [pow_mul, pow_mul]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
lemma qExpansion_interpForm (n : ℕ) :
    coeff n (qExpansion 1 interpForm) = (interpCoeff n : ℂ) := by
  symm
  refine ModularFormClass.qExpansion_coeff_unique (F := ModularForm Γ₀4 12)
    (c := fun k => (interpCoeff k : ℂ)) (f := interpForm)
    one_pos one_mem_strictPeriods_Gamma04 (fun τ => ?_) n
  let q := Function.Periodic.qParam (1:ℝ) (τ:ℂ)
  have hj (j : Fin 6) : HasSum (fun n => (interpMonoCoeff j n : ℂ) • q^n) (interpMono j τ) := by
    rw [interpMono_apply]
    obtain ⟨ha, hna⟩ := hasSum_aPow_and_norm (4*(6-j.val)) τ
    obtain ⟨hb, hnb⟩ := hasSum_bPow_and_norm (4*j.val) τ
    exact (hasSum_intCauchyMul ha hb hna hnb).1
  have hh := hasSum_sum (s := (Finset.univ : Finset (Fin 6)))
      (fun j _ => (hj j).mul_left (interpWeight j : ℂ))
  have he : interpForm τ = ∑ j : Fin 6, (interpWeight j : ℂ) * interpMono j τ := by
    unfold interpForm
    generalize (Finset.univ : Finset (Fin 6)) = s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, FunLike.coe_add, Pi.add_apply, ih]
      congr 1
  rw [he]
  refine hh.congr_fun fun k => ?_
  simp only [interpCoeff, Int.cast_sum, Int.cast_mul, smul_eq_mul, Finset.sum_mul, q, mul_assoc]

def a22Row (n : ℕ) : ℤ :=
  [1, 3361695239232, 3439276950984512, 198128674985117184, 3521813262795998016,
    32831472541365925504, 203081847607960763904].getD n 0

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
lemma a22Row_exact (n : ℕ) (hn : n ≤ 6) : aPow 22 (23*n) = a22Row n := by
  rw [aPow_packed (K := 12) (by omega)]
  interval_cases n <;> decide +kernel

def packedMono (j : Fin 6) (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (n+1), (packedSquare 3 (4*(6-j.val)) i : ℤ) *
    ((-1 : ℤ)^(n-i) * packedSquare 3 (4*j.val) (n-i))

def packedT23 (n : ℕ) : ℤ := a22Row n + (if n = 0 then -(23^10) else 0)

def packedNeutral (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (n+1), (packedSquare 3 2 i : ℤ) * packedT23 (n-i)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private lemma bZ_eq_sign_aZ (n : ℕ) : bZ n = (-1 : ℤ) ^ n * aZ n := by
  rw [bZ, aZ, Finset.mul_sum, mul_one]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [mem_sqFib] at hj
  have hmod : j.natAbs % 2 = n % 2 := by
    rw [← hj]
    cases Nat.mod_two_eq_zero_or_one j.natAbs with
    | inl h => simp [pow_two, Nat.mul_mod, h]
    | inr h => simp [pow_two, Nat.mul_mod, h]
  rw [← Nat.div_add_mod j.natAbs 2, hmod, pow_add, pow_mul]
  conv_rhs => rw [← Nat.div_add_mod n 2, pow_add, pow_mul]
  simp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
lemma bPow_eq_sign_aPow (m n : ℕ) : bPow m n = (-1 : ℤ) ^ n * aPow m n := by
  induction m generalizing n with
  | zero =>
    unfold bPow aPow
    split_ifs with h
    · subst h; simp
    · simp
  | succ m ih =>
    change intCauchyMul (bPow m) bZ n = (-1 : ℤ) ^ n * intCauchyMul (aPow m) aZ n
    rw [intCauchyMul, intCauchyMul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [ih p.1, bZ_eq_sign_aZ p.2, ← HasAntidiagonal.mem_antidiagonal.mp hp, pow_add]
    ring


set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
lemma interpMono_small (j : Fin 6) (n : ℕ) (hn : n ≤ 6) :
    interpMonoCoeff j n = packedMono j n := by
  rw [interpMonoCoeff, intCauchyMul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i l =>
    aPow (4*(6-j.val)) i * bPow (4*j.val) l)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  rw [bPow_eq_sign_aPow, aPow_packed (K := 3) (k := i) (by omega),
    aPow_packed (K := 3) (k := n-i) (by omega)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
lemma t23_small (n : ℕ) (hn : n ≤ 6) : t23Coefficient n = packedT23 n := by
  unfold t23Coefficient packedT23
  rw [a22Row_exact n hn]
  by_cases h : n = 0
  · subst n
    simp [show aPow 22 0 = 1 from a22Row_exact 0 (by decide)]
  · have hd : ¬ 23 ∣ n := by intro hh; obtain ⟨k,hk⟩ := hh; omega
    simp [h, hd]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
lemma neutral_small (n : ℕ) (hn : n ≤ 6) :
    intCauchyMul (aPow 2) t23Coefficient n = packedNeutral n := by
  rw [intCauchyMul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i l => aPow 2 i * t23Coefficient l)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  rw [t23_small _ (by omega), aPow_packed (K := 3) (by omega)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
lemma sturm_data (n : ℕ) (hn : n ≤ 6) :
    intCauchyMul (aPow 2) t23Coefficient n = interpCoeff n := by
  rw [neutral_small n hn, interpCoeff]
  simp_rw [interpMono_small _ n hn]
  interval_cases n <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem neutralT23_eq_interp : neutralT23Form = interpForm := by
  rw [← sub_eq_zero]
  refine sturm_bound_Gamma04 _ fun n hn => ?_
  rw [FunLike.coe_sub, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_Gamma04, map_sub,
    qExpansion_neutralT23, qExpansion_interpForm, sturm_data n hn, sub_self]

end
end WeiLevelFour
end

section
namespace WeiLevelFour
open Finset PowerSeries WeiMod23
noncomputable section
set_option maxHeartbeats 3000000 in
lemma aPow_cast (m n : ℕ) : (aPow m n : K) = coeff n (A^m) := by
  induction m generalizing n with
  | zero =>
    simp only [aPow, pow_zero, coeff_one]
    split_ifs <;> simp
  | succ m ih =>
    rw [aPow, pow_succ]
    exact intCauchyMul_cast_mod23 _ _ _ _ ih aZ_cast_mod23 n

set_option maxHeartbeats 3000000 in
lemma bPow_cast (m n : ℕ) : (bPow m n : K) = coeff n (B^m) := by
  induction m generalizing n with
  | zero =>
    simp only [bPow, pow_zero, coeff_one]
    split_ifs <;> simp
  | succ m ih =>
    rw [bPow, pow_succ]
    exact intCauchyMul_cast_mod23 _ _ _ _ ih bZ_cast_mod23 n

set_option maxHeartbeats 3000000 in
lemma t23_cast (n : ℕ) : (t23Coefficient n : K) = coeff n (U 23 (A^22)) := by
  rw [WeiMod23.coeff_U, t23Coefficient, Int.cast_add, aPow_cast]
  split_ifs <;> push_cast <;> simp
  exact Or.inl (by decide +kernel)

def interpSeries : S := ∑ j : Fin 6, PowerSeries.C (interpWeight j : K) *
  (A^(4*(6-j.val))*B^(4*j.val))

set_option maxHeartbeats 3000000 in
lemma interp_cast (n : ℕ) : (interpCoeff n : K) = coeff n interpSeries := by
  rw [interpSeries, map_sum, interpCoeff, Int.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Int.cast_mul, PowerSeries.coeff_C_mul]
  congr 1
  exact intCauchyMul_cast_mod23 _ _ _ _ (aPow_cast _) (bPow_cast _) n

set_option maxHeartbeats 3000000 in
lemma reduced_weight (j : Fin 6) :
    (interpWeight j : K) = ![22,21,6,16,16,12] j := by
  fin_cases j <;> decide +kernel

set_option maxHeartbeats 3000000 in
lemma interpSeries_eq : interpSeries = A^2*(A*weiC) := by
  unfold interpSeries
  simp_rw [reduced_weight]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ,
    Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd, mul_zero, pow_zero, mul_one,
    map_ofNat]
  unfold weiC weiF
  linear_combination (-345352*A^24 + 1702850*A^20*B^4 - 3359345*A^16*B^8 +
    3314414*A^12*B^12 - 1635427*A^8*B^16 + 322864*A^4*B^20) * c23

set_option maxHeartbeats 3000000 in
theorem first_hecke : U 23 (A^22) = A*weiC := by
  have hall (n : ℕ) : intCauchyMul (aPow 2) t23Coefficient n = interpCoeff n := by
    have h := qExpansion_neutralT23 n
    rw [neutralT23_eq_interp, qExpansion_interpForm] at h
    exact_mod_cast h.symm
  have hA : A ≠ 0 := by
    intro hz
    have hh := const_A
    rw [hz, map_zero] at hh
    exact zero_ne_one hh
  apply mul_left_cancel₀ (pow_ne_zero 2 hA)
  rw [← interpSeries_eq]
  ext n
  rw [← intCauchyMul_cast_mod23 _ _ _ _ (aPow_cast 2) t23_cast, hall, interp_cast]
end
end WeiLevelFour
end

section
namespace WeiHecke169
open Finset Complex UpperHalfPlane WeiLevelFour
open Matrix Matrix.SpecialLinearGroup
open scoped Real MatrixGroups CongruenceSubgroup
noncomputable section

abbrev I := Fin 182
def diagD (i : I) : ℤ := if i.val < 169 then 169 else if i.val < 181 then 13 else 1
def diagA (i : I) : ℤ := 169 / diagD i
def shiftB (i : I) : ℤ := if i.val < 169 then i.val else if i.val < 181 then (i.val:ℤ)-168 else 0
def matP (i : I) : Matrix (Fin 2) (Fin 2) ℤ := !![diagA i,shiftB i;0,diagD i]
def chi13 (z : ℤ) : ℤ :=
  if z%13 = 0 then 0 else if z%13 ∈ ({1,3,4,9,10,12} : Finset ℤ) then 1 else -1
def cosSign (i : I) : ℤ := if diagD i = 13 then chi13 (shiftB i) else 1

/-- Hermite normal form of P_i V in the primitive determinant-169 triangular representatives. -/
def permTable : List I := [
  0, 34, 19, 171, 40, 129, 7, 76, 159, 119, 161, 4, 152,
  13, 21, 136, 179, 157, 116, 20, 115, 42, 80, 122, 56, 22,
  26, 8, 84, 177, 105, 103, 33, 154, 94, 41, 83, 108, 61,
  39, 164, 32, 181, 53, 90, 46, 24, 146, 2, 44, 160, 100,
  52, 151, 149, 172, 1, 77, 59, 63, 29, 132, 5, 43, 139,
  65, 138, 97, 170, 118, 64, 72, 102, 81, 93, 135, 95, 9,
  78, 125, 45, 178, 66, 51, 85, 141, 133, 54, 96, 147, 48,
  91, 112, 162, 169, 14, 38, 98, 11, 16, 15, 57, 30, 87,
  104, 99, 110, 174, 131, 25, 111, 50, 68, 145, 18, 82, 126,
  117, 86, 58, 173, 79, 12, 124, 89, 120, 106, 148, 134, 165,
  130, 73, 6, 176, 27, 168, 137, 128, 3, 67, 109, 17, 35,
  143, 60, 123, 175, 144, 155, 150, 167, 55, 28, 70, 69, 74,
  156, 47, 71, 180, 92, 142, 163, 37, 107, 158, 31, 121, 113,
  10, 153, 88, 140, 36, 23, 62, 49, 114, 166, 101, 75, 127]
def permInvTable : List I := [
  0, 56, 48, 138, 11, 62, 132, 6, 27, 77, 169, 98, 122,
  13, 95, 100, 99, 141, 114, 2, 19, 14, 25, 174, 46, 109,
  26, 134, 152, 60, 102, 166, 41, 32, 1, 142, 173, 163, 96,
  39, 4, 35, 21, 63, 49, 80, 45, 157, 90, 176, 111, 83,
  52, 43, 87, 151, 24, 101, 119, 58, 144, 38, 175, 59, 70,
  65, 82, 139, 112, 154, 153, 158, 71, 131, 155, 180, 7, 57,
  78, 121, 22, 73, 115, 36, 28, 84, 118, 103, 171, 124, 44,
  91, 160, 74, 34, 76, 88, 67, 97, 105, 51, 179, 72, 31,
  104, 30, 126, 164, 37, 140, 106, 110, 92, 168, 177, 20, 18,
  117, 69, 9, 125, 167, 23, 145, 123, 79, 116, 181, 137, 5,
  130, 108, 61, 86, 128, 75, 15, 136, 66, 64, 172, 85, 161,
  143, 147, 113, 47, 89, 127, 54, 149, 53, 12, 170, 33, 148,
  156, 17, 165, 8, 50, 10, 93, 162, 40, 129, 178, 150, 135,
  94, 68, 3, 55, 120, 107, 146, 133, 29, 81, 16, 159, 42]
def permV (i : I) : I := permTable.getD i.val 0
def permInv (i : I) : I := permInvTable.getD i.val 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
lemma perm_left : ∀ i, permInv (permV i) = i := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
lemma perm_right : ∀ i, permV (permInv i) = i := by decide +kernel
def equivV : I ≃ I := ⟨permV, permInv, perm_left, perm_right⟩

def transA (i : I) : ℤ := (diagA i + 4*shiftB i) / diagA (permV i)
def transB (i : I) : ℤ := (shiftB i - transA i*shiftB (permV i)) / diagD (permV i)
def transC (i : I) : ℤ := 4*diagD i / diagA (permV i)
def transD (i : I) : ℤ := (diagD i - transC i*shiftB (permV i)) / diagD (permV i)
def transition (i : I) : Matrix (Fin 2) (Fin 2) ℤ := !![transA i,transB i;transC i,transD i]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
/-- Determinant, level, signed Jacobi data and the four integer multiplication identities. -/
lemma coset_data : ∀ (i : I),
    0 < diagA i ∧ 0 < diagD i ∧ diagA i * diagD i = 169 ∧
    transA i*transD i - transB i*transC i = 1 ∧ transC i % 4 = 0 ∧ transD i % 4 = 1 ∧
    (transC i = 4 ∨ transC i = 52 ∨ transC i = 676) ∧
    ((transC i).gcd (transD i).natAbs = 1) ∧
    (if transC i = 52 then chi13 (transD i).natAbs else 1) = cosSign i * cosSign (permV i) ∧
    transA i * diagA (permV i) = diagA i + 4*shiftB i ∧
    transA i * shiftB (permV i) + transB i * diagD (permV i) = shiftB i ∧
    transC i * diagA (permV i) = 4*diagD i ∧
    transC i * shiftB (permV i) + transD i * diagD (permV i) = diagD i := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
lemma signs (i : I) : cosSign i = 1 ∨ cosSign i = -1 := by
  exact (by decide +kernel : ∀ j : I, cosSign j = 1 ∨ cosSign j = -1) i

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
lemma det_P (i : I) : 0 < (matP i).det := by
  simp [matP, Matrix.det_fin_two, (coset_data i).2.2.1]

def liftV (i : I) : CongruenceSubgroup.Gamma0 4 :=
  ⟨⟨transition i, by simpa [transition, Matrix.det_fin_two] using (coset_data i).2.2.2.1⟩, by
    change ((transC i : ℤ) : ZMod 4) = 0
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    exact Int.dvd_of_emod_eq_zero (coset_data i).2.2.2.2.1⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
lemma mul_transition (i : I) :
    matP i * (V_mat : Matrix (Fin 2) (Fin 2) ℤ) = transition i * matP (permV i) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,h₁,h₂,h₃,h₄⟩ := coset_data i
  ext u v
  fin_cases u <;> fin_cases v <;>
    simp [matP, transition, V_mat, Matrix.mul_apply, Fin.sum_univ_two] <;> omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
lemma matP_coe (i : I) (τ : ℍ) :
    (matAct (matP i) (det_P i) τ : ℂ) =
      ((diagA i:ℂ)*(τ:ℂ)+(shiftB i:ℂ))/(diagD i:ℂ) := by simp [matAct,matP]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
lemma matP_act (i : I) (τ : ℍ) :
    matAct (matP i) (det_P i) (V_mat • τ) =
      (liftV i : SL(2,ℤ)) • matAct (matP (permV i)) (det_P _) τ := by
  rw [← matAct_SL2Z V_mat τ, ← matAct_mul _ _ (det_P i) (by rw [V_mat.det_coe]; norm_num),
    ← matAct_SL2Z (liftV i : SL(2,ℤ)),
    ← matAct_mul _ _ (by rw [(liftV i : SL(2,ℤ)).det_coe]; norm_num) (det_P _)]
  ext
  simp only [matAct, mul_transition]
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
lemma matP_factor (i : I) (τ : ℍ) :
    (transC i:ℂ) * (matAct (matP (permV i)) (det_P _) τ : ℂ) + (transD i:ℂ) =
      ((diagD i:ℂ)/(diagD (permV i):ℂ))*(4*(τ:ℂ)+1) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,h₁,h₂⟩ := coset_data i
  have hd : (diagD (permV i):ℂ) ≠ 0 := Int.cast_ne_zero.mpr (coset_data _).2.1.ne'
  have h₁' : (transC i:ℂ)*(diagA (permV i):ℂ)=4*(diagD i:ℂ) := by exact_mod_cast h₁
  have h₂' : (transC i:ℂ)*(shiftB (permV i):ℂ)+(transD i:ℂ)*(diagD (permV i):ℂ)=(diagD i:ℂ) := by exact_mod_cast h₂
  rw [matP_coe]
  field_simp
  linear_combination (τ:ℂ)*h₁' + h₂'

end
end WeiHecke169
end

section
namespace WeiHecke169
open Finset Complex UpperHalfPlane WeiLevelFour
open Matrix Matrix.SpecialLinearGroup
open scoped Real MatrixGroups CongruenceSubgroup
noncomputable section
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private lemma neg_cpow_half_eq_neg_I_mul_of_im_pos {w : ℂ} (hw : 0 < w.im) :
    (-w) ^ (1 / 2 : ℂ) = -Complex.I * w ^ (1 / 2 : ℂ) := by
  have hne : w ≠ 0 := fun h => by rw [h, Complex.zero_im] at hw; exact lt_irrefl 0 hw
  have hneg_im : (-w).im < 0 := by simp; linarith
  obtain ⟨hwr, hwi⟩ := cpow_half_pos_of_im_pos hw
  have hI_re : 0 < (-Complex.I * w ^ (1 / 2 : ℂ)).re := by
    simp [Complex.mul_re]; linarith
  refine eq_of_sq_eq_of_re_pos (w := -w) (cpow_half_sq (neg_ne_zero.mpr hne)) ?_
    (cpow_half_pos_of_im_neg hneg_im).1 hI_re
  rw [mul_pow, neg_sq, Complex.I_sq, cpow_half_sq hne]; ring

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private lemma mul_pos_real_cpow_half {r : ℝ} {w : ℂ} (hr : 0 < r) (hw : 0 < w.im) :
    ((r : ℂ) * w) ^ (1 / 2 : ℂ) = (Real.sqrt r : ℂ) * w ^ (1 / 2 : ℂ) := by
  have hne : w ≠ 0 := fun h => by rw [h, Complex.zero_im] at hw; exact lt_irrefl 0 hw
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hrwim : 0 < ((r : ℂ) * w).im := by simp [Complex.mul_im]; exact mul_pos hr hw
  obtain ⟨hwr, _⟩ := cpow_half_pos_of_im_pos hw
  have hs_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  have hlhs_re : 0 < ((Real.sqrt r : ℂ) * w ^ (1 / 2 : ℂ)).re := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_pos hs_pos hwr
  refine eq_of_sq_eq_of_re_pos (w := (r : ℂ) * w) (cpow_half_sq (mul_ne_zero hr_ne hne)) ?_
    (cpow_half_pos_of_im_pos hrwim).1 hlhs_re
  rw [mul_pow, cpow_half_sq hne, ← Complex.ofReal_pow, Real.sq_sqrt hr.le]


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
lemma jacobi13 (z : ℤ) : jacobiSym z 13 = chi13 z := by
  have h₀ : 0 ≤ z%13 := by omega
  have h₁ : z%13 < 13 := by omega
  rw [jacobiSym.mod_left]
  unfold chi13
  change jacobiSym (z % 13) 13 = _
  generalize z % 13 = t at *
  interval_cases t <;> norm_num

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
lemma trans_jacobi (i : I) :
    jacobiSym (transC i) (transD i).natAbs = cosSign i * cosSign (permV i) := by
  obtain ⟨_,_,_,_,_,hd,hc,_,hs,_⟩ := coset_data i
  have h2 := (by decide +kernel : ∀ j : I, (2 : ℤ).gcd (transD j).natAbs = 1) i
  have h26 := (by decide +kernel : ∀ j : I, transC j = 676 → (26 : ℤ).gcd (transD j).natAbs = 1) i
  have ho : Odd (transD i).natAbs := by
    rw [Nat.odd_iff]; omega
  rw [← hs]
  rcases hc with h|h|h <;> rw [h] <;> norm_num only [reduceCtorEq, ↓reduceIte]
  · exact jacobiSym.sq_one' (a := 2) h2
  · rw [show (52 : ℤ) = 2^2*13 by norm_num, jacobiSym.mul_left, jacobiSym.sq_one' h2, one_mul]
    change jacobiSym 13 (transD i).natAbs = chi13 (transD i).natAbs
    exact (jacobiSym.quadratic_reciprocity_one_mod_four (a := 13) (by decide) ho).trans (jacobi13 _)
  · exact jacobiSym.sq_one' (a := 26) (h26 h)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
lemma multiplier_unfolded (i : I) (w : ℍ) :
    j_theta (liftV i) w = (cosSign i * cosSign (permV i) : ℤ) *
      ((transC i:ℂ)*(w:ℂ)+(transD i:ℂ))^(1/2:ℂ) := by
  obtain ⟨_,_,_,_,_,hd,hc,_,_,_⟩ := coset_data i
  have hcpos : (0:ℤ) < transC i := by rcases hc with h|h|h <;> omega
  have hdiff : 0 < ((transC i:ℂ)*(w:ℂ)+(transD i:ℂ)).im := by
    simp [Complex.mul_im]; exact mul_pos (Int.cast_pos.mpr hcpos) w.im_pos
  rw [← trans_jacobi, j_theta]
  change (eps4 (j_theta_d (liftV i)))⁻¹ * (jacobiSym (j_theta_c (liftV i)) _ : ℂ) *
    _ = _
  by_cases hdp : 0 < transD i
  · have hsign : j_theta_sign (liftV i) = 1 := if_pos hdp
    have hc' : j_theta_c (liftV i) = transC i := by rw [j_theta_c,hsign,one_mul]; rfl
    have hd' : j_theta_d (liftV i) = transD i := by rw [j_theta_d,hsign,one_mul]; rfl
    rw [hc',hd',eps4,if_pos hd]
    rw [show (transD i).toNat = (transD i).natAbs by omega]
    simp
  · have hsign : j_theta_sign (liftV i) = -1 := if_neg hdp
    have hc' : j_theta_c (liftV i) = -transC i := by rw [j_theta_c,hsign,neg_one_mul]; rfl
    have hd' : j_theta_d (liftV i) = -transD i := by rw [j_theta_d,hsign,neg_one_mul]; rfl
    have h3 : (transD i).natAbs % 4 = 3 := by omega
    have how : Odd (transD i).natAbs := Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_three h3)
    rw [hc', hd', eps4, if_neg (by omega), show (-transD i).toNat = (transD i).natAbs by omega,
      jacobiSym.neg _ how, ZMod.χ₄_nat_three_mod_four h3, neg_one_mul, Int.cast_neg, Int.cast_neg,
      Int.cast_neg, Complex.inv_I,
      show -(transC i:ℂ)*(w:ℂ) + -(transD i:ℂ) = -((transC i:ℂ)*(w:ℂ)+(transD i:ℂ)) by ring,
      neg_cpow_half_eq_neg_I_mul_of_im_pos hdiff]
    linear_combination -(jacobiSym (transC i) (transD i).natAbs : ℂ) *
      (((transC i:ℂ)*(w:ℂ)+(transD i:ℂ))^(1/2:ℂ)) * Complex.I_sq

def denRoot (i : I) : ℝ := Real.sqrt (diagD i : ℝ)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
lemma denRoot_pos (i : I) : 0 < denRoot i := Real.sqrt_pos.mpr (Int.cast_pos.mpr (coset_data _).2.1)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
lemma multiplier (i : I) (τ : ℍ) :
    j_theta (liftV i) (matAct (matP (permV i)) (det_P _) τ) =
      ((cosSign i * cosSign (permV i) : ℤ) : ℂ) * ((denRoot i : ℂ)/(denRoot (permV i):ℂ)) *
        ((4*(τ:ℂ)+1)^(1/2:ℂ)) := by
  rw [multiplier_unfolded, matP_factor]
  have h4 : 0 < (4*(τ:ℂ)+1).im := by simp; linarith [τ.im_pos]
  have hi : 0 < (diagD i : ℝ) := Int.cast_pos.mpr (coset_data i).2.1
  have hj : 0 < (diagD (permV i) : ℝ) := Int.cast_pos.mpr (coset_data _).2.1
  have hdiv : (diagD i:ℂ)/(diagD (permV i):ℂ) = ((diagD i / (diagD (permV i):ℝ) : ℝ):ℂ) := by push_cast; rfl
  rw [hdiv, mul_pos_real_cpow_half (div_pos hi hj) h4, Real.sqrt_div hi.le, Complex.ofReal_div, denRoot, denRoot]
  ring
end
end WeiHecke169
end

section
namespace WeiHecke169
open Finset Complex UpperHalfPlane WeiLevelFour
open Matrix Matrix.SpecialLinearGroup
open scoped Real MatrixGroups CongruenceSubgroup Manifold
noncomputable section
def beta (j : Fin 6) : ℤ := ![22,21,6,16,16,12] j
def expA (j : Fin 6) : ℕ := 21-4*j.val
def expB (j : Fin 6) : ℕ := 4*j.val
set_option maxHeartbeats 3000000 in
lemma exp_sum (j : Fin 6) : expA j + expB j = 21 := by unfold expA expB; omega
def cFun (τ : ℍ) : ℂ := ∑ j : Fin 6, (beta j : ℂ)*A_fun τ^(expA j)*B_fun τ^(expB j)
def coefWeight (i : I) : ℂ := (cosSign i : ℂ)/(denRoot i : ℂ)^21
def t169 (τ : ℍ) : ℂ :=
  13^19 * ∑ i : I, coefWeight i * cFun (matAct (matP i) (det_P i) τ)

set_option maxHeartbeats 3000000 in
lemma cFun_transform (g : CongruenceSubgroup.Gamma0 4) (w : ℍ) :
    cFun ((g : SL(2,ℤ)) • w) = j_theta g w ^ 21 * cFun w := by
  have hi : (-Complex.I)^4 = 1 := by
    calc (-Complex.I)^4 = (Complex.I^2)^2 := by ring
         _ = 1 := by rw [Complex.I_sq]; norm_num
  have hb (j : Fin 6) : j_B g w ^ expB j = j_theta g w ^ expB j := by
    have hh : ((-Complex.I)^(phi4 g).val)^4 = 1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul, hi, one_pow]
    rw [j_B, mul_pow, expB, pow_mul ((-Complex.I)^(phi4 g).val), hh, one_pow, one_mul]
  unfold cFun
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [A_fun_Gamma0_4, B_fun_Gamma0_4, mul_pow, mul_pow, hb, ← exp_sum j, pow_add]
  ring

set_option maxHeartbeats 3000000 in
lemma cFun_T (τ : ℍ) : cFun (ModularGroup.T • τ) = cFun τ := by simp only [cFun,A_fun_T,B_fun_T]
set_option maxHeartbeats 3000000 in
lemma cFun_add_nat (τ : ℍ) (n : ℕ) :
    cFun ⟨(τ : ℂ) + (n : ℂ), by simp [τ.im_pos]⟩ = cFun τ := by
  induction n with
  | zero =>
    have h0 : (⟨(τ : ℂ) + (0 : ℕ), by simp [τ.im_pos]⟩ : ℍ) = τ := by ext; simp
    rw [h0]
  | succ n ih =>
    let τn : ℍ := ⟨(τ : ℂ) + (n : ℂ), by simp [τ.im_pos]⟩
    have hstep : (⟨(τ : ℂ) + ((n + 1 : ℕ) : ℂ), by simp [τ.im_pos]⟩ : ℍ) = ModularGroup.T • τn := by
      ext
      simp only [modular_T_smul, UpperHalfPlane.coe_vadd, ofReal_one, τn]
      push_cast; ring
    rw [hstep, cFun_T]
    exact ih



set_option maxHeartbeats 3000000 in
lemma weight_V (i : I) (τ : ℍ) :
    coefWeight i * cFun (matAct (matP i) (det_P i) (V_mat • τ)) =
      ((4*(τ:ℂ)+1)^(1/2:ℂ))^21 * (coefWeight (permV i) * cFun (matAct (matP (permV i)) (det_P _) τ)) := by
  rw [matP_act, cFun_transform, multiplier]
  have hi : (denRoot i:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (denRoot_pos i).ne'
  have hj : (denRoot (permV i):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (denRoot_pos _).ne'
  unfold coefWeight
  rw [Int.cast_mul]
  rcases signs i with h|h <;> rcases signs (permV i) with k|k <;>
    rw [h,k] <;> push_cast <;> field_simp

set_option maxHeartbeats 3000000 in
lemma t169_V (τ : ℍ) : t169 (V_mat • τ) = ((4*(τ:ℂ)+1)^(1/2:ℂ))^21 * t169 τ := by
  unfold t169
  simp_rw [weight_V]
  rw [← Finset.mul_sum]
  have hh := Equiv.sum_comp equivV (fun i : I => coefWeight i * cFun (matAct (matP i) (det_P i) τ))
  change (∑ i : I, coefWeight (permV i) * cFun (matAct (matP (permV i)) (det_P _) τ)) = _ at hh
  rw [hh]
  ring

def permT (i : I) : I := if h : i.val < 169 then ⟨(i.val+1)%169, by omega⟩ else i
def invT (i : I) : I := if h : i.val < 169 then ⟨(i.val+168)%169, by omega⟩ else i
def equivT : I ≃ I := ⟨permT,invT,by decide +kernel,by decide +kernel⟩
def carryT (i : I) : ℕ := ((diagA i + shiftB i) / diagD i).toNat
set_option maxHeartbeats 3000000 in
lemma t_data : ∀ i : I,
    diagA (permT i) = diagA i ∧ diagD (permT i) = diagD i ∧ cosSign (permT i) = cosSign i ∧
    diagA i + shiftB i = shiftB (permT i) + diagD i * (carryT i : ℤ) := by decide +kernel

set_option maxHeartbeats 3000000 in
lemma t169_T (τ : ℍ) : t169 (ModularGroup.T • τ) = t169 τ := by
  have he (i : I) : coefWeight i * cFun (matAct (matP i) (det_P i) (ModularGroup.T • τ)) =
      coefWeight (permT i) * cFun (matAct (matP (permT i)) (det_P _) τ) := by
    obtain ⟨ha,hd,hs,hb⟩ := t_data i
    have hw : coefWeight (permT i) = coefWeight i := by simp [coefWeight,denRoot,hs,hd]
    rw [hw]
    apply congrArg (fun x : ℂ => coefWeight i * x)
    let w := matAct (matP (permT i)) (det_P _) τ
    have heq : matAct (matP i) (det_P i) (ModularGroup.T • τ) =
        (⟨(w:ℂ)+(carryT i:ℂ), by simp [w.im_pos]⟩ : ℍ) := by
      ext
      dsimp only [w]
      rw [matP_coe, matP_coe, ha, hd, modular_T_smul, UpperHalfPlane.coe_vadd]
      have h₁ : (diagD i:ℂ) ≠ 0 := Int.cast_ne_zero.mpr (coset_data i).2.1.ne'
      have h₂ : (diagA i:ℂ)+(shiftB i:ℂ) = (shiftB (permT i):ℂ)+(diagD i:ℂ)*(carryT i:ℂ) := by exact_mod_cast hb
      field_simp
      push_cast
      linear_combination h₂
    rw [heq, cFun_add_nat]
  unfold t169
  apply congrArg (fun x : ℂ => 13^19*x)
  exact (Finset.sum_congr rfl (fun i _ => he i)).trans
    (Equiv.sum_comp equivT (fun i : I => coefWeight i * cFun (matAct (matP i) (det_P _) τ)))
end
end WeiHecke169
end

section
namespace WeiHecke169
open Finset Complex UpperHalfPlane WeiLevelFour
open scoped Real BigOperators
noncomputable section

def zeta : ℂ := Complex.exp (2*(Real.pi:ℂ)*Complex.I/13)
def cyc (z : ℂ) : ℂ := (1)*z^0 + (1)*z^1 + (1)*z^2 + (1)*z^3 + (1)*z^4 + (1)*z^5 + (1)*z^6 + (1)*z^7 + (1)*z^8 + (1)*z^9 + (1)*z^10 + (1)*z^11 + (1)*z^12
def gaussPoly (z : ℂ) : ℂ := (1)*z^1 + (-1)*z^2 + (1)*z^3 + (1)*z^4 + (-1)*z^5 + (-1)*z^6 + (-1)*z^7 + (-1)*z^8 + (1)*z^9 + (1)*z^10 + (-1)*z^11 + (1)*z^12

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
lemma gauss_orbit (r : Fin 13) (x : ℂ) :
    (∑ a : Fin 13, (chi13 (a.val:ℤ):ℂ)*x^((a.val*r.val)%13)) =
       (chi13 (r.val:ℤ):ℂ)*gaussPoly x := by
  fin_cases r <;> norm_num [Fin.sum_univ_succ,chi13,gaussPoly] <;> ring

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
lemma zeta13 : zeta^13 = 1 := by
  unfold zeta
  rw [← Complex.exp_nat_mul]
  push_cast
  convert Complex.exp_two_pi_mul_I using 2 <;> ring

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
lemma zeta_mod (k : ℕ) : zeta^k = zeta^(k%13) := by
  conv_lhs => rw [← Nat.div_add_mod k 13, pow_add, pow_mul, zeta13, one_pow, one_mul]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
lemma cyc_zero : cyc zeta = 0 := by
  have h := roots_of_unity_sum 13 (by decide) 1
  change (∑ b : Fin 13, zeta^(b.val*1)) = _ at h
  simpa [Fin.sum_univ_succ,cyc, add_assoc, add_comm, add_left_comm] using h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
lemma gauss_sq : gaussPoly zeta ^ 2 = 13 := by
  have h := cyc_zero
  unfold cyc at h
  unfold gaussPoly
  linear_combination ((-13)*zeta^0 + (13)*zeta^1 + (1)*zeta^2 + (-3)*zeta^3 + (5)*zeta^4 + (-3)*zeta^5 + (-3)*zeta^6 + (5)*zeta^7 + (-3)*zeta^8 + (-3)*zeta^9 + (5)*zeta^10 + (-3)*zeta^11 + (1)*zeta^12) * h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
lemma zeta_re (k : ℕ) : (zeta^k).re = Real.cos (2*Real.pi*k/13) := by
  unfold zeta
  rw [← Complex.exp_nat_mul]
  have he : (k:ℂ)*(2*(Real.pi:ℂ)*Complex.I/13) =
      ((2*Real.pi*k/13:ℝ):ℂ)*Complex.I := by push_cast; ring
  rw [he, Complex.exp_re]
  simp [Complex.mul_re,Complex.mul_im]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
lemma gauss_pos : 0 < (gaussPoly zeta).re := by
  have h1 : gaussPoly zeta = 1 + 2*(zeta+zeta^3+zeta^4+zeta^9+zeta^10+zeta^12) := by
    have h := cyc_zero
    unfold cyc at h
    unfold gaussPoly
    linear_combination -h
  have hp := Real.pi_pos
  have hpair (k : ℕ) (hk : k ≤ 13) : Real.cos (2*Real.pi*(13-k:ℕ)/13) = Real.cos (2*Real.pi*k/13) := by
    rw [Nat.cast_sub hk]
    push_cast
    rw [show 2*Real.pi*(13-(k:ℝ))/13 = 2*Real.pi - (2*Real.pi*k/13) by ring,Real.cos_two_pi_sub]
  have h49 : (zeta^9).re = (zeta^4).re := by simpa only [zeta_re] using hpair 4 (by decide)
  have h310 : (zeta^10).re = (zeta^3).re := by simpa only [zeta_re] using hpair 3 (by decide)
  have h112 : (zeta^12).re = zeta.re := by simpa only [← zeta_re, pow_one] using hpair 1 (by decide)
  have hneg : Real.cos (2*Real.pi*(4:ℕ)/13) = -Real.cos (5*Real.pi/13) := by
    rw [show 2*Real.pi*(4:ℕ)/13 = Real.pi-5*Real.pi/13 by push_cast;ring, Real.cos_pi_sub]
  have hlt : Real.cos (5*Real.pi/13) < Real.cos (2*Real.pi/13) :=
    Real.strictAntiOn_cos ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩ (by linarith)
  have h6 : 0 < Real.cos (2*Real.pi*(3:ℕ)/13) :=
    Real.cos_pos_of_mem_Ioo ⟨by push_cast;linarith,by push_cast;linarith⟩
  rw [h1]
  simp only [Complex.add_re,Complex.one_re,Complex.mul_re,Complex.re_ofNat,Complex.im_ofNat,zero_mul,
    sub_zero,h49,h310,h112,zeta_re,hneg]
  have hz : zeta.re = Real.cos (2*Real.pi/13) := by simpa using zeta_re 1
  rw [hz]
  linarith

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
lemma gauss_value : gaussPoly zeta = (Real.sqrt 13 : ℂ) := by
  have hs : (Real.sqrt 13 : ℂ)^2 = 13 := by rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]; norm_num
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ (gauss_sq.trans hs.symm) with h|h
  · exact h
  · have hh := gauss_pos
    rw [h,Complex.neg_re,Complex.ofReal_re] at hh
    linarith [Real.sqrt_nonneg 13]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
lemma gauss_twist (n : ℕ) :
    (∑ a : Fin 13, (chi13 (a.val:ℤ):ℂ)*zeta^(a.val*n)) =
      (jacobiSym (n:ℤ) 13 : ℂ) * (Real.sqrt 13 : ℂ) := by
  let r : Fin 13 := ⟨n%13,by omega⟩
  have hχ : chi13 (r.val:ℤ) = chi13 (n:ℤ) := by simp [r,chi13,Int.natCast_emod]
  rw [jacobi13, ← hχ, ← gauss_value, ← gauss_orbit r]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [zeta_mod (a.val*n)]
  congr 2
  simp [r,Nat.mul_mod]
end
end WeiHecke169
end

section
namespace WeiHecke169
open Finset Complex UpperHalfPlane WeiLevelFour
open Matrix Matrix.SpecialLinearGroup ModularForm
open scoped Real MatrixGroups CongruenceSubgroup Manifold
noncomputable section

def neutralPiece (i : I) (j : Fin 6) (z : ℍ) : ℂ :=
  A_fun z^3 * (A_fun (matAct (matP i) (det_P i) z)^expA j *
               B_fun (matAct (matP i) (det_P i) z)^expB j)

set_option maxHeartbeats 3000000 in
lemma piece_bounded (i : I) (j : Fin 6) (g : SL(2,ℤ)) :
    IsBoundedAtImInfty ((neutralPiece i j) ∣[(12:ℤ)] g) := by
  obtain ⟨E,t₀,hE,_,hb₀⟩ := upper_tri_factor_bound (1:Matrix (Fin 2) (Fin 2) ℤ) (by decide) (by decide) (by decide) false g
  obtain ⟨F,t₁,hF,_,hb₁⟩ := upper_tri_factor_bound (matP i) (coset_data i).1 (coset_data i).2.1 rfl false g
  obtain ⟨G,t₂,hG,_,hb₂⟩ := upper_tri_factor_bound (matP i) (coset_data i).1 (coset_data i).2.1 rfl true g
  refine isBoundedAtImInfty_slash_of_bound (A:=max t₀ (max t₁ t₂))
    (C:=E^3*(F^expA j * G^expB j)) (by positivity) ?_
  intro z hz
  have h₀ := hb₀ z ((le_max_left _ _).trans hz)
  have h₁ := hb₁ z ((le_max_left _ _).trans ((le_max_right _ _).trans hz))
  have h₂ := hb₂ z ((le_max_right _ _).trans ((le_max_right _ _).trans hz))
  simp only [Bool.false_eq_true,↓reduceIte] at h₀ h₁ h₂
  have hone (u : ℍ) (h : 0 < (1 : Matrix (Fin 2) (Fin 2) ℤ).det) : matAct 1 h u = u := by ext; simp [matAct]
  rw [hone] at h₀
  let v : ℝ := ‖(g 1 0:ℂ)*(z:ℂ)+(g 1 1:ℂ)‖
  let s := v^(1/2:ℝ)
  have hs : 0 ≤ s := Real.rpow_nonneg (norm_nonneg _) _
  have hp : s^24 = v^((12:ℤ):ℝ) := by
    dsimp only [s]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    norm_num [v]
  simp only [neutralPiece,norm_mul,norm_pow]
  calc _ ≤ (E*s)^3 * ((F*s)^expA j * (G*s)^expB j) := by
         gcongr
       _ = (E^3*(F^expA j * G^expB j))*(s^3*(s^expA j*s^expB j)) := by rw [mul_pow,mul_pow,mul_pow]; ring
       _ = _ := by rw [← pow_add, exp_sum, ← pow_add, show 3+21=24 by decide, hp]

def neutral169 (z : ℍ) : ℂ := A_fun z ^ 3 * t169 z

set_option maxHeartbeats 3000000 in
lemma neutral169_expanded : neutral169 = ∑ i : I, ∑ j : Fin 6,
    ((13:ℂ)^19*coefWeight i*(beta j:ℂ)) • neutralPiece i j := by
  funext z
  simp only [neutral169,t169,cFun,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,neutralPiece]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

set_option maxHeartbeats 3000000 in
lemma neutral169_holo : MDiff neutral169 := by
  rw [neutral169_expanded]
  have h : (∑ i : I, ∑ j : Fin 6, ((13:ℂ)^19*coefWeight i*(beta j:ℂ)) • neutralPiece i j) =
      (fun z : ℍ => ∑ i : I, ∑ j : Fin 6, ((13:ℂ)^19*coefWeight i*(beta j:ℂ))*neutralPiece i j z) := by
    funext z
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [h]
  refine mdiff_sum _ _ fun i _ => mdiff_sum _ _ fun j _ => ?_
  have ha := mdiff_comp_matAct_upper mdiff_A_fun (matP i) (coset_data i).1 (coset_data i).2.1 rfl
  have hb := mdiff_comp_matAct_upper mdiff_B_fun (matP i) (coset_data i).1 (coset_data i).2.1 rfl
  intro z
  exact mdifferentiableAt_const.mul (((mdiff_A_fun z).pow 3).mul
    (((ha z).pow (expA j)).mul ((hb z).pow (expB j))))

def neutral169Form : ModularForm Γ₀4 12 :=
  mkModularForm_Gamma04 ⟨6,rfl⟩ neutral169
    (fun z => by unfold neutral169; rw [A_fun_T,t169_T])
    (fun z => by
      unfold neutral169
      rw [A_fun_V,t169_V,mul_pow]
      have hn : (4:ℂ)*z + 1 ≠ 0 := fun h => by
        have hh := congrArg Complex.im h; simp at hh; linarith [z.im_pos]
      have hs : (((4:ℂ)*z+1)^(1/2:ℂ))^24 = ((4:ℂ)*z+1)^12 := by rw [show 24=2*12 by decide,pow_mul,cpow_half_sq hn]
      norm_cast
      linear_combination A_fun z^3*t169 z*hs)
    neutral169_holo
    (fun g => by
      rw [neutral169_expanded,slash_SL2Z_sum]
      refine isBoundedAtImInfty_sum _ _ fun i _ => ?_
      rw [slash_SL2Z_sum]
      refine isBoundedAtImInfty_sum _ _ fun j _ => ?_
      rw [slash_SL2Z_smul]
      exact isBoundedAtImInfty_smul _ (piece_bounded i j g))
end
end WeiHecke169
end

section
namespace WeiHecke169
open Finset Complex UpperHalfPlane WeiLevelFour
open Matrix Matrix.SpecialLinearGroup ModularForm
open scoped Real MatrixGroups CongruenceSubgroup Manifold
noncomputable section
def lowIdx (b : Fin 169) : I := Fin.castAdd 13 b
def midIdx (a : Fin 12) : I := Fin.natAdd 169 a.castSucc
def topIdx : I := Fin.natAdd 169 (Fin.last 12)
set_option maxHeartbeats 3000000 in
lemma split_indices {R : Type*} [AddCommMonoid R] (f : I → R) :
    ∑ i, f i = (∑ b : Fin 169, f (lowIdx b)) + (∑ a : Fin 12, f (midIdx a)) + f topIdx := by
  rw [Fin.sum_univ_add (a := 169) (b := 13) f,
    Fin.sum_univ_castSucc (fun a : Fin 13 => f (Fin.natAdd 169 a)), add_assoc]
  rfl
set_option maxHeartbeats 3000000 in
lemma lowData : ∀ b : Fin 169, diagA (lowIdx b) = 1 ∧ shiftB (lowIdx b) = b.val ∧
    diagD (lowIdx b) = 169 ∧ cosSign (lowIdx b) = 1 := by decide +kernel
set_option maxHeartbeats 3000000 in
lemma midData (a : Fin 12) : diagA (midIdx a) = 13 ∧ shiftB (midIdx a) = a.succ.val ∧
    diagD (midIdx a) = 13 ∧ cosSign (midIdx a) = chi13 a.succ.val := by
  exact (by decide +kernel : ∀ a : Fin 12, diagA (midIdx a) = 13 ∧ shiftB (midIdx a) = a.succ.val ∧
     diagD (midIdx a) = 13 ∧ cosSign (midIdx a) = chi13 a.succ.val) a
set_option maxHeartbeats 3000000 in
lemma topData : diagA topIdx = 169 ∧ shiftB topIdx = 0 ∧ diagD topIdx = 1 ∧ cosSign topIdx = 1 := by decide +kernel

def lowArg (b : Fin 169) (τ : ℍ) := matAct (matP (lowIdx b)) (det_P _) τ
def midArg (a : Fin 13) (τ : ℍ) : ℍ := ⟨(τ:ℂ) + (a.val:ℂ)/13, by simp [τ.im_pos]⟩
def topArg (τ : ℍ) := matAct (matP topIdx) (det_P _) τ

set_option maxHeartbeats 3000000 in
lemma lowArg_coe (b : Fin 169) (τ : ℍ) : (lowArg b τ : ℂ) = ((τ:ℂ)+(b.val:ℂ))/169 := by
  obtain ⟨ha,hb,hd,_⟩ := lowData b
  simp [lowArg,matP_coe,ha,hb,hd]
set_option maxHeartbeats 3000000 in
lemma topArg_coe (τ : ℍ) : (topArg τ : ℂ) = 169*(τ:ℂ) := by
  obtain ⟨ha,hb,hd,_⟩ := topData
  simp [topArg,matP_coe,ha,hb,hd]
set_option maxHeartbeats 3000000 in
lemma midArg_eq (a : Fin 12) (τ : ℍ) : matAct (matP (midIdx a)) (det_P _) τ = midArg a.succ τ := by
  obtain ⟨ha,hb,hd,_⟩ := midData a
  ext
  rw [matP_coe,ha,hb,hd]
  change _ = (τ:ℂ) + (a.succ.val:ℂ)/13
  push_cast
  ring

set_option maxHeartbeats 3000000 in
lemma split_t169 (τ : ℍ) : t169 τ =
    (1/169:ℂ)*(∑ b : Fin 169, cFun (lowArg b τ)) +
    ((13:ℂ)^9/(Real.sqrt 13:ℂ))*(∑ a : Fin 13, (chi13 (a.val:ℤ):ℂ)*cFun (midArg a τ)) +
    13^19 * cFun (topArg τ) := by
  have low (b : Fin 169) : (13:ℂ)^19*coefWeight (lowIdx b) = 1/169 := by
    obtain ⟨_,_,hd,hs⟩ := lowData b
    norm_num [coefWeight,denRoot,hd,hs]
  have mid (a : Fin 12) : (13:ℂ)^19*coefWeight (midIdx a) = (13^9/(Real.sqrt 13:ℂ))*(chi13 a.succ.val:ℂ) := by
    obtain ⟨_,_,hd,hs⟩ := midData a
    have hx : (Real.sqrt 13 : ℂ)^2 = 13 := by rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]; norm_num
    have ht : (Real.sqrt 13 : ℂ)^21 = 13^10 * (Real.sqrt 13 : ℂ) := by
      rw [show 21=2*10+1 by decide,pow_succ,pow_mul,hx]
    simp only [coefWeight,denRoot,hd,hs, Int.cast_ofNat,ht]
    ring
  have top : coefWeight topIdx = 1 := by
    obtain ⟨_,_,hd,hs⟩ := topData
    norm_num [coefWeight,denRoot,hd,hs]
  rw [t169, Finset.mul_sum, split_indices, Fin.sum_univ_succ (fun a : Fin 13 => _)]
  simp only [Fin.val_zero, Nat.cast_zero, show chi13 0 = 0 by decide,Int.cast_zero,zero_mul,zero_add,
    top,one_mul,Finset.mul_sum]
  congr 2
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [← mul_assoc, low]
    rfl
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [← mul_assoc, mid,midArg_eq,mul_assoc]
end
end WeiHecke169
end

section
namespace WeiHecke169
open Finset PowerSeries Complex UpperHalfPlane WeiLevelFour
open Matrix Matrix.SpecialLinearGroup ModularForm
open scoped Real MatrixGroups CongruenceSubgroup Manifold
noncomputable section
def cCoeff (n : ℕ) : ℤ := ∑ j : Fin 6, beta j * intCauchyMul (aPow (expA j)) (bPow (expB j)) n
def tCoefficient (n : ℕ) : ℤ := cCoeff (169*n) + 13^9 * jacobiSym (n:ℤ) 13 * cCoeff n +
  (if 169 ∣ n then 13^19 * cCoeff (n/169) else 0)

set_option maxHeartbeats 3500000 in
lemma hasSum_cFun (τ : ℍ) : HasSum (fun n : ℕ => (cCoeff n : ℂ) • Function.Periodic.qParam (1:ℝ) (τ:ℂ)^n) (cFun τ) := by
  let x := Function.Periodic.qParam (1:ℝ) (τ:ℂ)
  have hh (j : Fin 6) : HasSum (fun n : ℕ => (beta j:ℂ)*((intCauchyMul (aPow (expA j)) (bPow (expB j)) n : ℂ) • x^n))
      ((beta j:ℂ)*(A_fun τ^expA j*B_fun τ^expB j)) := by
    obtain ⟨ha,hna⟩ := hasSum_aPow_and_norm (expA j) τ
    obtain ⟨hb,hnb⟩ := hasSum_bPow_and_norm (expB j) τ
    exact (hasSum_intCauchyMul ha hb hna hnb).1.mul_left _
  have h := hasSum_sum (s:=Finset.univ) fun j _ => hh j
  unfold cFun
  simp_rw [mul_assoc (beta _:ℂ)]
  refine h.congr_fun fun k => ?_
  simp only [cCoeff,Int.cast_sum,Int.cast_mul,Finset.sum_mul,smul_eq_mul,x,mul_assoc]

set_option maxHeartbeats 3500000 in
lemma hasSum_t169 (τ : ℍ) : HasSum (fun n : ℕ => (tCoefficient n : ℂ) • Function.Periodic.qParam (1:ℝ) (τ:ℂ)^n) (t169 τ) := by
  rw [split_t169]
  let x := Function.Periodic.qParam (1 : ℝ) (τ : ℂ)
  let r := Function.Periodic.qParam (1 : ℝ) ((τ : ℂ) / 169)
  let ω := Complex.exp (2 * ↑Real.pi * Complex.I / 169)
  have hr169 : r ^ 169 = x := by
    dsimp only [r, x, Function.Periodic.qParam]
    rw [Complex.ofReal_one, div_one, div_one, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have hterm : ∀ b : Fin 169,
      HasSum (fun m : ℕ => ((cCoeff m : ℤ) : ℂ) * ω ^ (b.val * m) * r ^ m)
        (cFun (lowArg b τ)) := by
    intro b
    have hs := hasSum_cFun (lowArg b τ)
    have hq : Function.Periodic.qParam (1 : ℝ) (lowArg b τ : ℂ) =
        ω ^ b.val * r := by
      dsimp only [ω, r, Function.Periodic.qParam]
      rw [lowArg_coe, Complex.ofReal_one, div_one, div_one, ← Complex.exp_nat_mul,
        ← Complex.exp_add]
      congr 1; push_cast; ring
    simp_rw [hq, mul_pow, ← pow_mul, smul_eq_mul] at hs
    refine hs.congr_fun fun m => ?_
    ring
  have hsum_b : HasSum (fun m : ℕ =>
      (∑ b : Fin 169, ((cCoeff m : ℤ) : ℂ) * ω ^ (b.val * m) * r ^ m))
      (∑ b : Fin 169, cFun (lowArg b τ)) :=
    hasSum_sum fun b _ => hterm b
  have hsum_b' : HasSum (fun m : ℕ => if 169 ∣ m then ((cCoeff m : ℤ) : ℂ) • r ^ m else 0)
      ((1 / 169 : ℂ) * ∑ b : Fin 169, cFun (lowArg b τ)) := by
    have hmul := hsum_b.mul_left (1 / 169 : ℂ)
    refine hmul.congr_fun fun m => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    dsimp only [ω]
    rw [show (169 : ℂ) = ((169 : ℕ) : ℂ) by norm_num, roots_of_unity_sum 169 (by decide) m]
    split_ifs <;> simp [smul_eq_mul]
    ring
  have hinj : Function.Injective (fun k : ℕ => 169 * k) := fun a b h => by dsimp at h; omega
  have hcomp1 : HasSum (fun k : ℕ => ((cCoeff (169 * k) : ℤ) : ℂ) • x ^ k)
      ((1 / 169 : ℂ) * ∑ b : Fin 169, cFun (lowArg b τ)) := by
    have hcomp1_aux : HasSum
        ((fun m : ℕ => if 169 ∣ m then ((cCoeff m : ℤ) : ℂ) • r ^ m else 0) ∘ (fun k : ℕ => 169 * k))
        ((1 / 169 : ℂ) * ∑ b : Fin 169, cFun (lowArg b τ)) := by
      rw [Function.Injective.hasSum_iff hinj (fun m hm => ?_)]
      · exact hsum_b'
      · rw [if_neg]
        intro hdvd; apply hm
        obtain ⟨k, rfl⟩ := hdvd
        exact ⟨k, rfl⟩
    refine hcomp1_aux.congr_fun fun k => ?_
    rw [Function.comp_apply, if_pos (dvd_mul_right 169 k), pow_mul, hr169]
  have h169τ : HasSum (fun m : ℕ => if 169 ∣ m then ((((13 ^ 19) * cCoeff (m / 169) : ℤ) : ℂ)) • x ^ m else 0)
      (((13 : ℂ) ^ 19) * cFun (topArg τ)) := by
    have hs := (hasSum_cFun (topArg τ)).mul_left (((13 : ℂ) ^ 19))
    have hq : Function.Periodic.qParam (1 : ℝ) (topArg τ : ℂ) = x ^ 169 := by
      dsimp only [x, Function.Periodic.qParam]
      rw [topArg_coe, Complex.ofReal_one, div_one, div_one, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    simp_rw [hq, ← pow_mul, smul_eq_mul] at hs
    refine (Function.Injective.hasSum_iff hinj (fun m hm => ?_)).mp ?_
    · rw [if_neg]
      intro hdvd; apply hm
      obtain ⟨k, rfl⟩ := hdvd
      exact ⟨k, rfl⟩
    · refine hs.congr_fun fun k => ?_
      rw [Function.comp_apply, if_pos (dvd_mul_right 169 k), Nat.mul_div_cancel_left _ (by decide),
        smul_eq_mul, mul_comm 169 k]
      push_cast; ring

  have hmid (a : Fin 13) :
      HasSum (fun m : ℕ => (chi13 a.val:ℂ)*((cCoeff m:ℂ)*zeta^(a.val*m)*x^m))
        ((chi13 a.val:ℂ)*cFun (midArg a τ)) := by
    have h := hasSum_cFun (midArg a τ)
    have hq : Function.Periodic.qParam 1 (midArg a τ : ℂ) = zeta^a.val*x := by
      dsimp only [midArg,zeta,x,Function.Periodic.qParam]
      rw [Complex.ofReal_one, div_one,div_one,← Complex.exp_nat_mul,← Complex.exp_add]
      congr 1; push_cast; ring
    simp_rw [hq,mul_pow,← pow_mul,smul_eq_mul] at h
    refine (h.mul_left (chi13 a.val:ℂ)).congr_fun fun k => ?_
    ring
  have hmids := (hasSum_sum (s:=Finset.univ) (fun a _ => hmid a)).mul_left ((13:ℂ)^9/(Real.sqrt 13:ℂ))
  have hmids' : HasSum (fun m : ℕ => ((13^9*jacobiSym (m:ℤ) 13*cCoeff m : ℤ):ℂ) • x^m)
      ((13^9/(Real.sqrt 13:ℂ))*(∑ a : Fin 13, (chi13 a.val:ℂ)*cFun (midArg a τ))) := by
    refine hmids.congr_fun fun k => ?_
    have he : (∑ a : Fin 13, (chi13 a.val:ℂ)*((cCoeff k:ℂ)*zeta^(a.val*k)*x^k)) =
        ((∑ a : Fin 13, (chi13 a.val:ℂ)*zeta^(a.val*k))*(cCoeff k:ℂ))*x^k := by
      rw [Finset.sum_mul,Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    rw [he,gauss_twist,smul_eq_mul]
    push_cast
    have hs : (Real.sqrt 13:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp
    ring
  have htot := (hcomp1.add hmids').add h169τ
  refine htot.congr_fun fun m => ?_
  dsimp only [x,tCoefficient]
  split_ifs <;> push_cast <;> simp [smul_eq_mul] <;> ring

set_option maxHeartbeats 3500000 in
lemma qExpansion_neutral169 (n : ℕ) :
    coeff n (qExpansion 1 neutral169Form) = (intCauchyMul (aPow 3) tCoefficient n : ℂ) := by
  symm
  refine ModularFormClass.qExpansion_coeff_unique (F := ModularForm Γ₀4 12)
    (c := fun k => (intCauchyMul (aPow 3) tCoefficient k : ℂ)) (f := neutral169Form)
    one_pos one_mem_strictPeriods_Gamma04 (fun τ => ?_) n
  obtain ⟨ha,hna⟩ := hasSum_aPow_and_norm 3 τ
  have ht := hasSum_t169 τ
  have hnt : Summable (fun n : ℕ => ‖(tCoefficient n:ℂ)*Function.Periodic.qParam (1:ℝ) (τ:ℂ)^n‖) := by
    simpa only [smul_eq_mul] using ht.summable.norm
  exact (hasSum_intCauchyMul ha ht hna hnt).1
end
end WeiHecke169
end

section
namespace WeiLevelFour
open Finset Polynomial
open scoped Polynomial
noncomputable section

def parityPart (P : ℕ[X]) (r : ℕ) : ℕ[X] := ⟨⟨P.toFinsupp.coeff.filter (fun k => k%2=r)⟩⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
lemma part_coeff (P : ℕ[X]) (r k : ℕ) : (parityPart P r).coeff k = if k%2=r then P.coeff k else 0 := rfl
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
lemma parts_sum (P : ℕ[X]) : parityPart P 0 + parityPart P 1 = P := by
  ext k
  rw [Polynomial.coeff_add,part_coeff,part_coeff]
  rcases Nat.mod_two_eq_zero_or_one k with h|h <;> simp [h]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
lemma parity_sign (k : ℕ) : (-1:ℤ)^k = if k%2=0 then 1 else -1 := by
  conv_lhs => rw [← Nat.div_add_mod k 2, pow_add, pow_mul]
  rcases Nat.mod_two_eq_zero_or_one k with h|h <;> simp [h]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
lemma parts_signed_eval (P : ℕ[X]) (v : ℕ) :
    P.eval₂ (Nat.castRingHom ℤ) (-(v:ℤ)) =
      (((parityPart P 0).eval v : ℕ) : ℤ) - (((parityPart P 1).eval v : ℕ) : ℤ) := by
  let N := P.natDegree + (parityPart P 0).natDegree + (parityPart P 1).natDegree + 1
  rw [Polynomial.eval₂_eq_sum_range' _ (n:=N) (by dsimp [N];omega),
    Polynomial.eval_eq_sum_range' (n:=N) (p:=parityPart P 0) (by dsimp [N];omega),
    Polynomial.eval_eq_sum_range' (n:=N) (p:=parityPart P 1) (by dsimp [N];omega),
    Nat.cast_sum,Nat.cast_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [part_coeff,part_coeff,show -(v:ℤ) = (-1)*(v:ℤ) by ring, mul_pow, parity_sign]
  rcases Nat.mod_two_eq_zero_or_one k with h|h <;> simp [h]

def squareEvalZ (K : ℕ) (v : ℤ) : ℤ := 1 + ∑ j ∈ Finset.range K, v^((j+1)*(j+1))*2
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
lemma squarePoly_evalZ (K : ℕ) (v : ℤ) :
    (squarePoly K).eval₂ (Nat.castRingHom ℤ) v = squareEvalZ K v := by
  simp [squarePoly,squareEvalZ,Polynomial.eval₂_finsetSum]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
lemma parts_formula (K b v : ℕ) :
    (parityPart (squarePoly K ^ b) 0).eval v =
      ((((squareEval K v)^b : ℕ):ℤ) + (squareEvalZ K (-(v:ℤ)))^b).toNat / 2 ∧
    (parityPart (squarePoly K ^ b) 1).eval v =
      ((((squareEval K v)^b : ℕ):ℤ) - (squareEvalZ K (-(v:ℤ)))^b).toNat / 2 := by
  have h := congrArg (Polynomial.eval v) (parts_sum (squarePoly K^b))
  simp only [Polynomial.eval_add,Polynomial.eval_pow,squarePoly_eval] at h
  have h' := parts_signed_eval (squarePoly K^b) v
  rw [Polynomial.eval₂_pow,squarePoly_evalZ] at h'
  omega

def mixedDigit (K m b k : ℕ) : ℤ :=
  let B := 2^((2*K+1).log2.succ*(m+b)+1)
  let u := squareEval K B
  let total : ℤ := (u^b:ℕ)
  let s := squareEvalZ K (-(B:ℤ))^b
  let e := (total+s).toNat/2
  let o := (total-s).toNat/2
  ((u^m*e/B^k%B:ℕ):ℤ) - ((u^m*o/B^k%B:ℕ):ℤ)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
lemma mixedDigit_exact {K m b k : ℕ} (hk : k ≤ K*K) :
    intCauchyMul (aPow m) (bPow b) k = mixedDigit K m b k := by
  let Q := squarePoly K
  let E := parityPart (Q^b) 0
  let O := parityPart (Q^b) 1
  let B := 2^((2*K+1).log2.succ*(m+b)+1)
  have hcoeff : intCauchyMul (aPow m) (bPow b) k =
      (((Q^m*E).coeff k):ℤ) - (((Q^m*O).coeff k):ℤ) := by
    rw [intCauchyMul, Polynomial.coeff_mul,Polynomial.coeff_mul,Nat.cast_sum,Nat.cast_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    have hsum := HasAntidiagonal.mem_antidiagonal.mp hp
    rw [bPow_eq_sign_aPow,parity_sign,
      squarePoly_coeff m p.1 K (by omega),squarePoly_coeff b p.2 K (by omega)]
    dsimp only [E,O]
    rw [part_coeff,part_coeff]
    rcases Nat.mod_two_eq_zero_or_one p.2 with h|h <;> simp [h,Q]
  have htotal : (Q^m*E).eval 1 + (Q^m*O).eval 1 = (2*K+1)^(m+b) := by
    rw [← Polynomial.eval_add, ← mul_add,parts_sum,←pow_add,Polynomial.eval_pow,squarePoly_eval,squareEval_one]
  have hlt : (2*K+1)^(m+b) < B := by
    dsimp [B]
    rw [pow_succ,pow_mul]
    have hh := Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_log2_self (n:=2*K+1))) (m+b)
    have hp : 0 < (2^(2*K+1).log2.succ)^(m+b) := by positivity
    simp only [Nat.succ_eq_add_one] at hp ⊢
    omega
  rw [hcoeff, coeff_digit_eval _ B k (by omega), coeff_digit_eval _ B k (by omega)]
  dsimp only [O,E,Q]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, squarePoly_eval, (parts_formula K b B).1, (parts_formula K b B).2]
  rfl
end
end WeiLevelFour
end

section
namespace WeiHecke169
open Finset PowerSeries Complex UpperHalfPlane WeiLevelFour
open Matrix Matrix.SpecialLinearGroup ModularForm
open scoped Real MatrixGroups CongruenceSubgroup Manifold
noncomputable section

def secondWeight (j : Fin 6) : ℤ := ![32162246388259814434916,-83181581059784681677170,
  127563918467704703357700,53004196910967679956320,6409791798637531817312,14499131440403976] j
def secondCoeff (n : ℕ) : ℤ := ∑ j : Fin 6, secondWeight j * interpMonoCoeff j n
def secondForm : ModularForm Γ₀4 12 := ∑ j : Fin 6, (secondWeight j : ℝ) • interpMono j
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 16000 in
lemma qExpansion_secondForm (n : ℕ) :
    coeff n (qExpansion 1 secondForm) = (secondCoeff n : ℂ) := by
  symm
  refine ModularFormClass.qExpansion_coeff_unique (F := ModularForm Γ₀4 12)
    (c := fun k => (secondCoeff k : ℂ)) (f := secondForm)
    one_pos one_mem_strictPeriods_Gamma04 (fun τ => ?_) n
  let q := Function.Periodic.qParam (1:ℝ) (τ:ℂ)
  have hj (j : Fin 6) : HasSum (fun n => (interpMonoCoeff j n : ℂ) • q^n) (interpMono j τ) := by
    rw [interpMono_apply]
    obtain ⟨ha, hna⟩ := hasSum_aPow_and_norm (4*(6-j.val)) τ
    obtain ⟨hb, hnb⟩ := hasSum_bPow_and_norm (4*j.val) τ
    exact (hasSum_intCauchyMul ha hb hna hnb).1
  have hh := hasSum_sum (s := (Finset.univ : Finset (Fin 6)))
      (fun j _ => (hj j).mul_left (secondWeight j : ℂ))
  have he : secondForm τ = ∑ j : Fin 6, (secondWeight j : ℂ) * interpMono j τ := by
    unfold secondForm
    generalize (Finset.univ : Finset (Fin 6)) = s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, FunLike.coe_add, Pi.add_apply, ih]
      congr 1
  rw [he]
  refine hh.congr_fun fun k => ?_
  simp only [secondCoeff, Int.cast_sum, Int.cast_mul, smul_eq_mul, Finset.sum_mul, q, mul_assoc]



def cRow (n : ℕ) : ℤ := [93,4691273420092584559682,3424917813836070212566680,
  161259187374396910150048400,2459598288953759489502484322,20487929367900990301117860048,
  116764147963566555053472679056].getD n 0
def fastC (K n : ℕ) : ℤ := ∑ j : Fin 6, beta j * mixedDigit K (expA j) (expB j) n
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 16000 in
lemma c_numeric (K n : ℕ) (hn : n ≤ K*K) : cCoeff n = fastC K n := by
  unfold cCoeff fastC
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mixedDigit_exact hn]
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 16000 in
lemma c_at_169 (n : ℕ) (hn : n ≤ 6) : cCoeff (169*n) = cRow n := by
  let K := [1,13,19,23,26,30,32].getD n 32
  have hk : 169*n ≤ K*K := by dsimp only [K]; interval_cases n <;> decide +kernel
  rw [c_numeric K _ hk]
  dsimp only [K]
  interval_cases n <;> decide +kernel

def shortT (n : ℕ) : ℤ := cRow n + 13^9*chi13 n * fastC 3 n + if n=0 then 13^19*93 else 0
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 16000 in
lemma t_short (n : ℕ) (hn : n ≤ 6) : tCoefficient n = shortT n := by
  rw [tCoefficient,shortT,c_at_169 _ hn, jacobi13, c_numeric 3 n (by omega)]
  by_cases h : n=0
  · subst n
    have hh : cCoeff 0 = 93 := c_at_169 0 (by decide)
    simp [hh]
  · have hd : ¬ 169 ∣ n := by intro h'; obtain ⟨k,hk⟩ := h'; omega
    simp [h,hd]

def smallNeutral (n : ℕ) : ℤ := ∑ i ∈ Finset.range (n+1), (packedSquare 3 3 i : ℤ)*shortT (n-i)
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 16000 in
lemma smallNeutral_eq (n : ℕ) (hn : n ≤ 6) :
    intCauchyMul (aPow 3) tCoefficient n = smallNeutral n := by
  rw [intCauchyMul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i l => aPow 3 i * tCoefficient l)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h := Finset.mem_range.mp hi
  rw [t_short _ (by omega),aPow_packed (K:=3) (by omega)]

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 16000 in
lemma sturm_data (n : ℕ) (hn : n ≤ 6) : intCauchyMul (aPow 3) tCoefficient n = secondCoeff n := by
  rw [smallNeutral_eq n hn,secondCoeff]
  simp_rw [interpMono_small _ n hn]
  interval_cases n <;> decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 16000 in
theorem secondForm_eq : neutral169Form = secondForm := by
  rw [← sub_eq_zero]
  refine sturm_bound_Gamma04 _ fun n hn => ?_
  rw [FunLike.coe_sub, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_Gamma04, map_sub,
    qExpansion_neutral169, qExpansion_secondForm,sturm_data n hn, sub_self]
end
end WeiHecke169
end

section
namespace WeiHecke169
open Finset PowerSeries WeiLevelFour WeiMod23
noncomputable section
def cSeries : S := ∑ j : Fin 6, PowerSeries.C (beta j : K) * (A^expA j*B^expB j)
def secondSeries : S := ∑ j : Fin 6, PowerSeries.C (secondWeight j : K) * (A^(4*(6-j.val))*B^(4*j.val))

set_option maxHeartbeats 3000000 in
lemma cSeries_eq : cSeries = weiC := by
  unfold cSeries beta expA expB
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ,
    Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd, mul_zero, pow_zero, mul_one,pow_one,Int.cast_ofNat,map_ofNat]
  unfold weiC weiF
  linear_combination (-345352*A^21 + 1702850*A^17*B^4 - 3359345*A^13*B^8 +
    3314414*A^9*B^12 - 1635427*A^5*B^16 + 322864*A*B^20) * c23

set_option maxHeartbeats 3000000 in
lemma c_cast (n : ℕ) : (cCoeff n : K) = coeff n weiC := by
  rw [← cSeries_eq,cSeries,map_sum,cCoeff,Int.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [PowerSeries.coeff_C_mul,Int.cast_mul]
  congr 1
  exact intCauchyMul_cast_mod23 _ _ _ _ (aPow_cast _) (bPow_cast _) n

set_option maxHeartbeats 3000000 in
lemma t_cast (n : ℕ) : (tCoefficient n : K) = coeff n (PowerSeries.mk (hecke13 weiC)) := by
  rw [PowerSeries.coeff_mk,hecke13,tCoefficient]
  split_ifs <;> push_cast <;> simp only [c_cast,add_zero] <;> ring

set_option maxHeartbeats 3000000 in
lemma second_cast (n : ℕ) : (secondCoeff n : K) = coeff n secondSeries := by
  rw [secondSeries,map_sum,secondCoeff,Int.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [PowerSeries.coeff_C_mul,Int.cast_mul]
  congr 1
  exact intCauchyMul_cast_mod23 _ _ _ _ (aPow_cast _) (bPow_cast _) n

set_option maxHeartbeats 3000000 in
lemma weight_mod (j : Fin 6) : (secondWeight j : K) = ![20,16,5,18,14,22] j := by
  fin_cases j <;> decide +kernel

set_option maxHeartbeats 3000000 in
lemma secondSeries_eq : secondSeries = A^3*(3*weiC+heckeCorrection weiF A) := by
  unfold secondSeries
  simp_rw [weight_mod]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ,
    Nat.reduceSub,Nat.reduceMul,Nat.reduceAdd,mul_zero,pow_zero,mul_one,map_ofNat]
  unfold weiC heckeCorrection weiF
  linear_combination (-1288362*A^24 + 6358312*A^20*B^4 -12555796*A^16*B^8 +
    12400824*A^12*B^12 -6125713*A^8*B^16 +1210739*A^4*B^20) * c23

set_option maxHeartbeats 3000000 in
theorem second_hecke (n : ℕ) :
    hecke13 weiC n = 3*coeff n weiC + coeff n (heckeCorrection weiF A) := by
  have hall (k : ℕ) : intCauchyMul (aPow 3) tCoefficient k = secondCoeff k := by
    have h := qExpansion_neutral169 k
    rw [secondForm_eq,qExpansion_secondForm] at h
    exact_mod_cast h.symm
  have hA : A ≠ 0 := by
    intro hz; have hh := const_A; rw [hz,map_zero] at hh; exact zero_ne_one hh
  have hseries : PowerSeries.mk (hecke13 weiC) = 3*weiC+heckeCorrection weiF A := by
    apply mul_left_cancel₀ (pow_ne_zero 3 hA)
    rw [← secondSeries_eq]
    ext k
    rw [← intCauchyMul_cast_mod23 _ _ _ _ (aPow_cast 3) t_cast, hall,second_cast]
  have h := congrArg (coeff n) hseries
  rw [PowerSeries.coeff_mk,map_add,show (3:S) = PowerSeries.C (3:K) by exact (map_ofNat (PowerSeries.C (R:=K)) 3).symm,PowerSeries.coeff_C_mul] at h
  exact h

set_option maxHeartbeats 3000000 in
theorem original_H4 : OMA.R_arxiv_2603_08510_R1.H4 :=
  original_H4_of_hecke first_hecke second_hecke
end
end WeiHecke169
end

theorem OMA.solution : OMA.R_arxiv_2603_08510_R1.H4 := WeiHecke169.original_H4
