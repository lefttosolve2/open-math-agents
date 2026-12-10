import OMAReductions.R_arxiv_2603_08510_R1
import Mathlib

/-!
# Wei’s overpartition congruence modulo 19

If `n ≡ 3 (mod 8)`, the Jacobi symbol of `n` at 17 is −1 and its symbol at 19
is +1, then 19 divides the number of overpartitions of `4 · 17² · n`.
This is H2 of the reduction of XuanLing Wei’s conjecture (arXiv:2603.08510).
The anonymous paper *Overpartition congruences modulo 17, 19 and 23: proofs of
three conjectures of Wei*, Theorem 2, proves this assertion.
https://doi.org/10.5281/zenodo.23319157

Here the level-four orbit of the half-integral weight Hecke operator at 17²
gives a rational dependence. An integral determinant argument reduces the
Hecke comparison modulo 19 to 596 coefficients. The theta duplication and
differential identities give a homogeneous form of degree 9991. Its projection
onto exponents congruent to 3 modulo 8 has a triangular basis with orders
`4j+3`, giving the cutoff 39955. The last section checks the finite
coefficient identities by integer arithmetic. The packed tables are checked
against theta-series identities and the original Hecke formula.

The elementary theta and overpartition identities and the level-four analytic
infrastructure build on @apullin and @nanami233333. The roots-of-unity
filter also appears in the modulo-23 submission.
https://github.com/lefttosolve2/open-math-agents/pull/175558
https://github.com/lefttosolve2/open-math-agents/pull/204131
https://github.com/lefttosolve2/open-math-agents/pull/242232
-/

section
/-! The elementary theta-series and overpartition identities below are adapted from the modulo-seven proof by @apullin and the modulo-seventeen proof by @nanami233333. -/

open Finset PowerSeries
open scoped PowerSeries.WithPiTopology

namespace WeiMod19

abbrev K := ZMod 19
abbrev S := PowerSeries K

instance : Fact (Nat.Prime 19) := ⟨by decide⟩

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

lemma c19 : (19 : S) = 0 := by
  rw [show (19 : S) = C (19 : K) by exact (map_ofNat (C (R := K)) 19).symm]
  exact (congrArg (C (R := K)) (show (19 : K) = 0 by decide)).trans (map_zero C)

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

lemma frob (f : S) : f ^ 19 = V 19 f := by
  have h := MvPowerSeries.map_frobenius_expand (R := K) (σ := Unit) 19 (by decide) (f := f)
  have hid : frobenius K 19 = RingHom.id K := by
    ext x
    change x ^ 19 = x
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

end
end WeiMod19
end

section
namespace WeiMod19
open PowerSeries
noncomputable section

theorem dissection_two : U 2 overG * B^2 = V 2 A := by
  have h : overG * (V 2 B)^2 = A := by
    rw [← dup_mul, mul_left_comm, overG_mul_B, mul_one]
  rw [← V_pow] at h
  have hh := congrArg (U 2) h
  rwa [U_mul_V 2 (by decide), U_A] at hh

theorem dissection_four : U 4 overG * B^4 = A^3 := by
  have h : U 2 overG * (V 2 B)^4 = A^2 * V 2 A := by
    calc _ = U 2 overG * ((V 2 B)^2)^2 := by ring
         _ = A^2 * (U 2 overG * B^2) := by rw [← dup_mul]; ring
         _ = _ := by rw [dissection_two]
  rw [← V_pow] at h
  have hh := congrArg (U 2) h
  rw [U_mul_V 2 (by decide), U_U, U_mul_V 2 (by decide),show (2:ℕ)*2=4 by decide,
    pow_two A,U_AA] at hh
  exact hh.trans (by ring)

theorem dissection_numerator : U 4 overG * V 19 B = A^3 * B^15 := by
  rw [← frob]
  calc _ = (U 4 overG * B^4) * B^15 := by ring
       _ = _ := by rw [dissection_four]

def select19 (f : S) : S := PowerSeries.mk (fun n => if jacobiSym (n:ℤ) 19 = 1 then coeff n f else 0)

def euler (f : S) : S := PowerSeries.mk (fun n => (n:K) * coeff n f)
lemma euler_iterate (r n : ℕ) (f : S) :
    coeff n (euler^[r] f) = (n:K)^r * coeff n f := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply',euler, PowerSeries.coeff_mk,ih,pow_succ]
    ring

lemma chi19_indicator (n : ℕ) : (if jacobiSym (n:ℤ) 19 = 1 then (2:K) else 0) =
    (n:K)^18 + (n:K)^9 := by
  rw [jacobiSym.mod_left]
  have hz : (n:ℤ) % 19 = ↑(n%19) := by omega
  change (if jacobiSym ((n:ℤ)%19) 19 = 1 then (2:K) else 0) = _
  rw [hz]
  have hn : (n:K) = ((n%19 : ℕ):K) := by simp
  conv_rhs => rw [hn]
  have hb : n % 19 < 19 := Nat.mod_lt _ (by decide)
  generalize n%19 = i at *
  interval_cases i <;> norm_num <;> decide +kernel

theorem select19_euler (f : S) :
    (2:S) * select19 f = euler^[18] f + euler^[9] f := by
  ext n
  rw [show (2:S) = PowerSeries.C (2:K) by exact (map_ofNat (PowerSeries.C (R:=K)) 2).symm,
    coeff_C_mul,map_add,euler_iterate,euler_iterate,← add_mul,← chi19_indicator,select19,coeff_mk]
  split_ifs <;> simp
end
end WeiMod19
end

section
namespace WeiMod19
open Finset PowerSeries
noncomputable section

theorem select19_mul_V (f g : S) : select19 (f * V 19 g) = select19 f * V 19 g := by
  ext n
  simp only [select19, coeff_mk, coeff_mul]
  by_cases hn : jacobiSym (n:ℤ) 19 = 1
  · rw [if_pos hn]
    apply Finset.sum_congr rfl
    intro ij hij
    by_cases hd : 19 ∣ ij.2
    · obtain ⟨k,hk⟩ := hd
      have hsum := HasAntidiagonal.mem_antidiagonal.mp hij
      have he : (↑ij.1 : ℤ) % 19 = (n:ℤ) % 19 := by omega
      have hj : jacobiSym (↑ij.1 : ℤ) 19 = 1 := by
        calc
          _ = jacobiSym ((↑ij.1 : ℤ)%19) 19 := jacobiSym.mod_left _ _
          _ = jacobiSym ((n:ℤ)%19) 19 := by rw [he]
          _ = jacobiSym (n:ℤ) 19 := (jacobiSym.mod_left _ _).symm
          _ = 1 := hn
      rw [if_pos hj]
    · simp [coeff_v,hd]
  · rw [if_neg hn, eq_comm]
    apply Finset.sum_eq_zero
    intro ij hij
    by_cases hd : 19 ∣ ij.2
    · obtain ⟨k,hk⟩ := hd
      have hsum := HasAntidiagonal.mem_antidiagonal.mp hij
      have he : (↑ij.1 : ℤ) % 19 = (n:ℤ) % 19 := by omega
      have hj : jacobiSym (↑ij.1 : ℤ) 19 ≠ 1 := by
        apply fun h => hn (Eq.trans ?_ h)
        symm
        calc
          _ = jacobiSym ((↑ij.1 : ℤ)%19) 19 := jacobiSym.mod_left _ _
          _ = jacobiSym ((n:ℤ)%19) 19 := by rw [he]
          _ = jacobiSym (n:ℤ) 19 := (jacobiSym.mod_left _ _).symm
      simp [hj]
    · simp [coeff_v,hd]

theorem projected_numerator :
    (2:S) * select19 (U 4 overG) * V 19 B =
      euler^[18] (A^3 * B^15) + euler^[9] (A^3 * B^15) := by
  rw [mul_assoc,← select19_mul_V,dissection_numerator,select19_euler]

def heckeResidual (n : ℕ) : K :=
  coeff (289*n) (U 4 overG) + 5 * (jacobiSym (n:ℤ) 17 : K) * coeff n (U 4 overG) +
  (if 289 ∣ n then 17^15 * coeff (n/289) (U 4 overG) else 0) - 14 * coeff n (U 4 overG)

theorem original_H2_of_residual
    (h : ∀ n : ℕ, n % 8 = 3 → jacobiSym (n:ℤ) 19 = 1 → heckeResidual n = 0) :
    OMA.R_arxiv_2603_08510_R1.H2 := by
  intro n h8 h17 h19
  have hnd : ¬ 289 ∣ n := by
    rintro ⟨k,rfl⟩
    rw [jacobiSym.mod_left] at h17
    have he : (((289*k : ℕ):ℤ) % 17) = 0 := by omega
    change jacobiSym (((289*k : ℕ):ℤ) % 17) 17 = -1 at h17
    rw [he] at h17
    norm_num at h17
  have hh := h n h8 h19
  rw [heckeResidual,h17,if_neg hnd] at hh
  have hc : coeff (289*n) (U 4 overG) = 0 := by
    simpa only [Int.cast_neg,Int.cast_one, mul_neg, mul_one,neg_mul,add_zero,
      ← sub_eq_add_neg, sub_sub, ← add_mul, show (5:K)+14=0 by decide, zero_mul,
      sub_zero] using hh
  rw [coeff_U,coeff_overG,show 4 * (289*n) = 17^2*4*n by ring] at hc
  exact Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using
    (ZMod.natCast_eq_natCast_iff _ 0 19).mp (by simpa using hc))

end
end WeiMod19
end

section
namespace WeiMod19
open PowerSeries Matrix
noncomputable section

abbrev liftSeries (R : Type*) [Ring R] : PowerSeries ℤ →+* PowerSeries R :=
  PowerSeries.map (Int.castRingHom R)

set_option maxHeartbeats 2000000 in
lemma independent_of_pivot_orders {d : ℕ} (f : Fin d → PowerSeries ℤ)
    (r : Fin d → ℕ) (hr : StrictMono r)
    (ho : ∀ i, (liftSeries K (f i)).order = (r i : ℕ∞)) :
    LinearIndependent ℂ (fun i => liftSeries ℂ (f i)) := by
  let M : Matrix (Fin d) (Fin d) ℤ := fun i j => coeff (r i) (f j)
  let P := M.map (fun z => (z:K))
  have hc (i j : Fin d) : P i j = coeff (r i) (liftSeries K (f j)) :=
    (coeff_map (Int.castRingHom K) (r i) (f j)).symm
  have ht : P.IsLowerTriangular := by
    intro i j h
    rw [hc]
    apply coeff_of_lt_order
    rw [ho]
    exact_mod_cast hr h
  have hd : P.det ≠ 0 := by
    rw [det_of_isLowerTriangular P ht]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => by rw [hc]; exact (order_eq_nat.mp (ho j)).1
  have hz : M.det ≠ 0 := by
    intro h
    apply hd
    change (M.map fun z => (z:K)).det = 0
    rw [←Int.cast_det,h,Int.cast_zero]
  have hC : (M.map fun z => (z:ℂ)).det ≠ 0 := by rw [←Int.cast_det]; exact_mod_cast hz
  have hli := Fintype.linearIndependent_iff.mp (Matrix.linearIndependent_cols_of_det_ne_zero hC)
  apply Fintype.linearIndependent_iff.mpr
  intro w hw
  apply hli w
  ext i
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
  change (∑ j, w j * ((coeff (r i) (f j) : ℤ) : ℂ)) = 0
  have h := congrArg (coeff (r i)) hw
  simpa [smul_eq_mul,liftSeries,
    coeff_map] using h

def padeColumn (u x : PowerSeries ℤ) (a : ℕ) (i : ℕ) : PowerSeries ℤ :=
  if i ≤ a then u^i else x*u^(i-(a+1))

/-- A complex rational relation of bidegree (a,b) rules out initial
vanishing beyond a for a nonzero integral series reduced modulo 19. -/
theorem finite_rational_test (u x : PowerSeries ℤ) (a b : ℕ)
    (hu : (liftSeries K u).order=1)
    (hc : ∀ i ≤ a, coeff i (liftSeries K x)=0)
    (hdep : ¬LinearIndependent ℂ (fun i : Fin (a+b+2) =>
      liftSeries ℂ (padeColumn u x a i.val))) : liftSeries K x=0 := by
  by_contra hx
  obtain ⟨m,hm⟩ := ENat.ne_top_iff_exists.mp (order_eq_top.not.mpr hx)
  have ham : a < m := by
    by_contra! h
    exact (order_eq_nat.mp hm.symm).1 (hc m h)
  let r (i : Fin (a+b+2)) := if i.val ≤ a then i.val else m+(i.val-(a+1))
  have hs : StrictMono r := by
    intro i j hij
    have hij' : i.val < j.val := hij
    dsimp [r]; split_ifs <;> omega
  apply hdep (independent_of_pivot_orders _ r hs ?_)
  intro i
  dsimp [padeColumn,r]
  split_ifs with h
  · rw [map_pow,order_pow,hu]; simp
  · rw [map_mul,map_pow,order_mul,order_pow,hu,←hm]; simp

end
end WeiMod19
end

section
namespace WeiMod19
open PowerSeries Finset
noncomputable section

lemma euler_as_deriv (f : S) : euler f = (X:S) * derivative K f := by
  ext n
  cases n with
  | zero => simp [euler,coeff_zero_eq_constantCoeff]
  | succ n =>
    rw [euler,coeff_mk,mul_comm (X:S),coeff_succ_mul_X,coeff_derivative]
    push_cast; ring

lemma euler_add (f g : S) : euler (f+g) = euler f+euler g := by
  simp only [euler_as_deriv,map_add,mul_add]
lemma euler_mul (f g : S) : euler (f*g) = f*euler g + g*euler f := by
  simp only [euler_as_deriv,Derivation.leibniz,smul_eq_mul]; ring
lemma euler_sq (f : S) : euler (f^2) = 2*f*euler f := by rw [pow_two,euler_mul]; ring
lemma euler_two (f : S) : euler (2*f) = 2*euler f := by rw [two_mul,euler_add,two_mul]
lemma euler_double (f : S) : euler (V 2 f) = 2*V 2 (euler f) := by
  ext n
  rw [show (2:S) = C (2:K) by exact (map_ofNat (C (R:=K)) 2).symm,coeff_C_mul,
    euler,coeff_mk,coeff_v,coeff_v]
  split_ifs with h
  · obtain ⟨k,rfl⟩ := h
    simp only [Nat.mul_div_cancel_left _ (by decide : 0<2), euler, coeff_mk, Nat.cast_mul,Nat.cast_ofNat]
    ring
  · simp

lemma coeff_A_one : coeff 1 A = 2 := by
  rw [A,coeff_theta,tsum_eq_sum (s:=({-1,1}:Finset ℤ))]
  · norm_num [sq]
  · intro j hj
    have hh : 1 ≠ sq j := by
      intro he
      have h2 : j^2=1 := by rw [←cast_sq,← he]; rfl
      have hj' : j ≠ -1 ∧ j ≠ 1 := by simpa using hj
      have : (j-1)*(j+1)=0 := by nlinarith
      rcases mul_eq_zero.mp this with h|h <;> omega
    simp [hh]

def wronskian : S := A*euler B - B*euler A
def deltaWr : S := 4*wronskian + A*B*(A^4-B^4)

lemma wr_scaled : 8*(V 2 A)*(V 2 B)*V 2 wronskian = (A^2-B^2)*wronskian := by
  let a := V 2 A
  let b := V 2 B
  have ha : 2*a^2=A^2+B^2 := dup_add.symm
  have hb : b^2=A*B := dup_mul.symm
  have hda : 4*a*V 2 (euler A)=A*euler A+B*euler B := by
    have h := congrArg euler dup_add
    rw [euler_add,euler_two,euler_sq,euler_sq,euler_sq,euler_double] at h
    apply two_cancel
    change 2*(4*V 2 A*V 2 (euler A)) = _
    linear_combination -h
  have hdb : 4*b*V 2 (euler B)=B*euler A+A*euler B := by
    have h := congrArg euler dup_mul
    rw [euler_mul,euler_sq,euler_double] at h
    linear_combination -h
  simp only [wronskian,V,map_sub,map_mul]
  change 8*a*b*(a*V 2 (euler B)-b*V 2 (euler A))=_
  calc
    _ = (2*a^2)*(4*b*V 2 (euler B))-(2*b^2)*(4*a*V 2 (euler A)) := by ring
    _ = _ := by rw [ha,hb,hdb,hda]; ring

lemma deltaWr_scaled :
    8*(V 2 A)*(V 2 B)*V 2 deltaWr = (A^2-B^2)*deltaWr := by
  have ha := dup_add.symm
  have hb := dup_mul.symm
  have hh : 4*((V 2 A)^4-(V 2 B)^4) = (A^2-B^2)^2 := by
    calc _ = (2*(V 2 A)^2)^2-4*((V 2 B)^2)^2 := by ring
         _ = _ := by rw [ha,hb]; ring
  have hpoly : 8*(V 2 A)*(V 2 B)*((V 2 A)*(V 2 B)*((V 2 A)^4-(V 2 B)^4)) =
      (A^2-B^2)*(A*B*(A^4-B^4)) := by
    calc _ = (2*(V 2 A)^2)*(V 2 B)^2*(4*((V 2 A)^4-(V 2 B)^4)) := by ring
         _ = _ := by rw [ha,hb,hh]; ring
  simp only [deltaWr,V,map_add,map_mul,map_ofNat,map_pow,map_sub]
  linear_combination 4*wr_scaled + hpoly

lemma deltaWr_jets : constantCoeff deltaWr=0 ∧ coeff 1 deltaWr=0 := by
  have hb : coeff 1 B = -2 := by rw [B,coeff_flip,coeff_A_one]; norm_num
  have ec (f : S) : constantCoeff (euler f)=0 := by rw [←coeff_zero_eq_constantCoeff_apply,euler,coeff_mk]; simp
  have e1 (f : S) : coeff 1 (euler f)=coeff 1 f := by simp [euler]
  constructor
  · simp [deltaWr,wronskian,map_mul,map_sub,const_A,const_B,ec]
  · simp only [deltaWr,wronskian,map_add,map_sub,coeff_one_mul,coeff_one_pow,coeff_A_one,hb,
      e1,ec,map_mul,map_sub,map_pow,map_ofNat,const_A,const_B]
    norm_num

theorem jacobi_wronskian : 4*(A*euler B-B*euler A) = - (A*B*(A^4-B^4)) := by
  apply eq_neg_of_add_eq_zero_left
  change deltaWr=0
  by_contra hn
  have hO : (A^2-B^2).order=1 := by
    apply (order_eq_nat (n:=1)).mpr
    have hb : coeff 1 B = -2 := by rw [B,coeff_flip,coeff_A_one]; norm_num
    constructor
    · simp only [map_sub,coeff_one_pow,coeff_A_one,hb,const_A,const_B]
      decide +kernel
    · intro i hi
      obtain rfl : i=0 := by omega
      simp [coeff_zero_eq_constantCoeff,const_A,const_B]
  have hu : (8*(V 2 A)*(V 2 B)).order=0 := by
    apply (order_eq_nat (n:=0)).mpr
    constructor
    · simp [coeff_zero_eq_constantCoeff,const_A,const_B,map_ofNat]
      decide +kernel
    · omega
  have hmin := nat_le_order deltaWr 2 (fun i hi => by
    interval_cases i
    · simpa [coeff_zero_eq_constantCoeff] using deltaWr_jets.1
    · exact deltaWr_jets.2)
  have hh := congrArg PowerSeries.order deltaWr_scaled
  rw [order_mul,hu,zero_add,order_expand,order_mul,hO] at hh
  obtain ⟨m,hm⟩ := ENat.ne_top_iff_exists.mp (order_eq_top.not.mpr hn)
  rw [←hm,two_smul] at hh
  rw [←hm] at hmin
  norm_cast at hh hmin
  omega

end
end WeiMod19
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
namespace WeiLevelFour
open PowerSeries
noncomputable section
lemma aZ_cast_mod19 (m : ℕ) :
    ((aZ m : ℤ) : ZMod 19) = PowerSeries.coeff m WeiMod19.A := by
  rw [WeiMod19.A, WeiMod19.coeff_theta]
  have hfin : (∑' j : ℤ, if m = WeiMod19.sq j then (1 : ZMod 19) else 0) =
      ∑ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), if m = WeiMod19.sq j then (1 : ZMod 19) else 0 := by
    refine tsum_eq_sum fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    have hne : m ≠ WeiMod19.sq j := by
      intro heq
      have hle : j.natAbs ≤ WeiMod19.sq j := WeiMod19.abs_le_sq j
      rw [← heq] at hle
      exact hj (by omega)
    simp [hne]
  rw [hfin, aZ, sqFib, Int.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : j.natAbs ^ 2 = m
  · have hsq : m = WeiMod19.sq j := h.symm
    simp [h, hsq]
  · have hsq : m ≠ WeiMod19.sq j := fun heq => h heq.symm
    simp [h, hsq]

lemma bZ_cast_mod19 (m : ℕ) :
    ((bZ m : ℤ) : ZMod 19) = PowerSeries.coeff m WeiMod19.B := by
  rw [WeiMod19.B_sum, WeiMod19.coeff_theta]
  have hfin : (∑' j : ℤ, if m = WeiMod19.sq j then ((-1 : ZMod 19) ^ WeiMod19.sq j) else 0) =
      ∑ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
        if m = WeiMod19.sq j then ((-1 : ZMod 19) ^ WeiMod19.sq j) else 0 := by
    refine tsum_eq_sum fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    have hne : m ≠ WeiMod19.sq j := by
      intro heq
      have hle : j.natAbs ≤ WeiMod19.sq j := WeiMod19.abs_le_sq j
      rw [← heq] at hle
      exact hj (by omega)
    simp [hne]
  rw [hfin, bZ, sqFib, Int.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : j.natAbs ^ 2 = m
  · have hsq : m = WeiMod19.sq j := h.symm
    have hmod : j.natAbs % 2 = (WeiMod19.sq j) % 2 := by
      rw [WeiMod19.sq]
      cases Nat.mod_two_eq_zero_or_one j.natAbs with
      | inl hm => simp [pow_two, Nat.mul_mod, hm]
      | inr hm => simp [pow_two, Nat.mul_mod, hm]
    have hpow : (-1 : ZMod 19) ^ WeiMod19.sq j = (-1 : ZMod 19) ^ j.natAbs :=
      (WeiMod19.sign_congr hmod).symm
    simp [h, hsq, hpow]
  · have hsq : m ≠ WeiMod19.sq j := fun heq => h heq.symm
    simp [h, hsq]


end
end WeiLevelFour

namespace WeiMod19
open WeiLevelFour PowerSeries
noncomputable section
def zA : PowerSeries ℤ := mk aZ
def zB : PowerSeries ℤ := mk bZ
def zInvB : PowerSeries ℤ := invOfUnit zB 1
def zF : PowerSeries ℤ := zA^3*zInvB^4
def zU : PowerSeries ℤ := zA^4*zInvB^4-1

lemma const_zB : constantCoeff zB=1 := by
  rw [←coeff_zero_eq_constantCoeff_apply,zB,coeff_mk]
  decide +kernel

lemma zInvB_spec : zB*zInvB=1 := mul_invOfUnit _ _ const_zB
lemma zF_spec : zF*zB^4=zA^3 := by rw [zF,mul_assoc,←mul_pow,mul_comm zInvB,zInvB_spec,one_pow,mul_one]
lemma zU_spec : (zU+1)*zB^4=zA^4 := by
  rw [zU,sub_add_cancel,mul_assoc,←mul_pow,mul_comm zInvB,zInvB_spec,one_pow,mul_one]

lemma lift_zA : liftSeries K zA=A := by ext n; simpa only [liftSeries,zA,coeff_map,coeff_mk,Int.coe_castRingHom] using aZ_cast_mod19 n
lemma lift_zB : liftSeries K zB=B := by ext n; simpa only [liftSeries,zB,coeff_map,coeff_mk,Int.coe_castRingHom] using bZ_cast_mod19 n
lemma lift_zF : liftSeries K zF=U 4 overG := by
  apply mul_right_cancel₀ (pow_ne_zero 4 isUnit_B.ne_zero)
  have h := congrArg (liftSeries K) zF_spec
  rw [map_mul,map_pow,map_pow,lift_zA,lift_zB] at h
  exact h.trans dissection_four.symm

lemma lift_zU_spec : (liftSeries K zU+1)*B^4=A^4 := by
  simpa only [map_mul,map_add,map_one,map_pow,lift_zA,lift_zB] using congrArg (liftSeries K) zU_spec
lemma zU_order : (liftSeries K zU).order=1 := by
  have hu : liftSeries K zU*B^4 = A^4-B^4 := by linear_combination lift_zU_spec
  have hb : coeff 1 B = -2 := by rw [B,coeff_flip,coeff_A_one]; norm_num
  have hO : (A^4-B^4).order=1 := by
    apply (order_eq_nat (n:=1)).mpr
    constructor
    · simp only [map_sub,coeff_one_pow,coeff_A_one,hb,const_A,const_B]; decide +kernel
    · intro i hi
      obtain rfl : i=0 := by omega
      simp [coeff_zero_eq_constantCoeff,const_A,const_B]
  have hB : (B^4).order=0 := by
    apply (order_eq_nat (n:=0)).mpr
    exact ⟨by simp [coeff_zero_eq_constantCoeff,const_B],by omega⟩
  rw [←hu,order_mul,hB,add_zero] at hO
  exact hO

def zHecke : PowerSeries ℤ := mk fun n => 4913*coeff (289*n) zF +
  17*jacobiSym (n:ℤ) 17*coeff n zF + (if 289 ∣ n then coeff (n/289) zF else 0)
def zResidual : PowerSeries ℤ := zHecke- (14*4913)*zF
lemma residual_coeff (n : ℕ) : coeff n (liftSeries K zResidual) = 4913 * heckeResidual n := by
  have hF (k : ℕ) : ((coeff k zF:ℤ):K)=coeff k (U 4 overG) := by
    simpa only [liftSeries,coeff_map,Int.coe_castRingHom] using congrArg (coeff k) lift_zF
  have hscale : (14*4913 : PowerSeries ℤ)=C (14*4913 : ℤ) := by rw [map_mul,map_ofNat,map_ofNat]
  simp only [zResidual,zHecke,liftSeries,coeff_map,map_sub,coeff_mk,hscale,coeff_C_mul,
    Int.coe_castRingHom,Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_ofNat,apply_ite,
    Int.cast_zero,heckeResidual,hF]
  have e1 : (4913:K)*5=17 := by decide +kernel
  have e2 : (4913:K)*17^15=1 := by decide +kernel
  split_ifs <;> first | linear_combination - (jacobiSym (n:ℤ) 17:K)*coeff n (U 4 overG)*e1 - coeff (n/289) (U 4 overG)*e2 | linear_combination - (jacobiSym (n:ℤ) 17:K)*coeff n (U 4 overG)*e1
end
end WeiMod19
end

section
namespace WeiMod19
open PowerSeries Finset
noncomputable section

lemma coeff_mul_far (f g : S) (d n : ℕ) (hd : n < d) (hg : g.constantCoeff=1) :
    coeff n (f * V d g (by omega)) = coeff n f := by
  rw [coeff_mul,Finset.sum_eq_single (n,0)]
  · simp [coeff_v,coeff_zero_eq_constantCoeff,hg]
  · intro ij hij hne
    have hsum := HasAntidiagonal.mem_antidiagonal.mp hij
    have hn : ij.2 ≠ 0 := by
      intro h
      apply hne
      exact Prod.ext (by omega) h
    have hnd : ¬ d ∣ ij.2 := by
      intro h
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h
      omega
    simp [coeff_v,hnd]
  · simp

def blocks19 (r : ℕ) : S :=
  (A^3 * B^15) * ∏ j ∈ range r, V (19^(j+1)) B (by positivity) ^18

lemma blocks19_spec (r : ℕ) :
    U 4 overG * V (19^(r+1)) B (by positivity) = blocks19 r := by
  induction r with
  | zero => simpa [blocks19] using dissection_numerator
  | succ r ih =>
    have h : V (19^(r+1)) B (by positivity) ^19 = V (19^(r+1+1)) B (by positivity) := by
      rw [frob,V_mul]
      congr 1 <;> ring
    calc _ = (U 4 overG * V (19^(r+1)) B (by positivity)) *
                V (19^(r+1)) B (by positivity)^18 := by rw [←h]; ring
         _ = _ := by rw [ih]; simp only [blocks19,prod_range_succ,mul_assoc]

lemma raw_F_cutoff (n : ℕ) (hn : n < 19^5) :
    coeff n (U 4 overG) = coeff n (blocks19 4) := by
  rw [←blocks19_spec,coeff_mul_far _ _ _ _ hn const_B]
end
end WeiMod19
end

section
namespace WeiMod19
open PowerSeries Finset
open scoped Polynomial
noncomputable section
def EqThrough (N : ℕ) (f g : S) := ∀ n ≤ N, coeff n f=coeff n g
lemma EqThrough.mul {N : ℕ} {f g h j : S} (hf : EqThrough N f g) (hh : EqThrough N h j) :
    EqThrough N (f*h) (g*j) := by
  intro n hn; simp only [coeff_mul]
  apply sum_congr rfl; intro ij hij
  have ht := HasAntidiagonal.mem_antidiagonal.mp hij
  rw [hf _ (by omega),hh _ (by omega)]
lemma EqThrough.pow {N : ℕ} {f g : S} (hf : EqThrough N f g) (j : ℕ) : EqThrough N (f^j) (g^j) := by
  induction j with
  | zero => intro n hn; simp
  | succ j ih => simpa only [pow_succ] using ih.mul hf
lemma EqThrough.expand {N d H : ℕ} (hd : 0<d) {f g : S} (hf : EqThrough H f g) (hdh : N/d ≤ H) :
    EqThrough N (V d f hd.ne') (V d g hd.ne') := by
  intro n hn; rw [coeff_v,coeff_v]
  split_ifs <;> first | exact hf _ ((Nat.div_le_div_right hn).trans hdh) | rfl

def polyToS : Polynomial ℕ →+* S :=
  Polynomial.coeToPowerSeries.ringHom.comp (Polynomial.mapRingHom (Nat.castRingHom K))
lemma toS_coeff (p : Polynomial ℕ) (n : ℕ) : coeff n (polyToS p) = (p.coeff n : K) := by
  simp [polyToS,Polynomial.coeff_coe]
def liftTerm (sgn : Bool) (j : ℤ) : ℕ :=
  if sgn && j.natAbs%2==1 then 18 else 1
lemma liftTerm_eq (sgn : Bool) (j : ℤ) :
    (liftTerm sgn j:K) = if sgn then (-1:K)^(sq j) else 1 := by
  cases sgn
  · simp [liftTerm]
  · have hh : sq j % 2 = j.natAbs%2 := by simp [sq,pow_two,Nat.mul_mod]; rcases (show j.natAbs%2=0 ∨ j.natAbs%2=1 by omega) with h|h <;> simp [h]
    rw [negpow_mod2,hh]
    have hp : j.natAbs%2=0 ∨ j.natAbs%2=1 := by omega
    rcases hp with h|h <;> simp [liftTerm,h] <;> decide +kernel
def thetaPoly (d H : ℕ) (sgn : Bool) : Polynomial ℕ :=
  ∑ j ∈ Icc (-(H:ℤ)) (H:ℤ), Polynomial.monomial (d*sq j) (liftTerm sgn j)
lemma thetaPoly_coeff (d H n : ℕ) (sgn : Bool) :
    (thetaPoly d H sgn).coeff n = ∑ j ∈ Icc (-(H:ℤ)) (H:ℤ), if d*sq j=n then liftTerm sgn j else 0 := by
  simp [thetaPoly,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial]
lemma thetaPoly_exact (d H N : ℕ) (hd : 0<d) (hH : N<d*(H+1)^2) (sgn : Bool) :
    EqThrough N (V d (if sgn then B else A) hd.ne') (polyToS (thetaPoly d H sgn)) := by
  intro n hn
  rw [toS_coeff,thetaPoly_coeff,Nat.cast_sum,coeff_v]
  have h₁ (k : ℕ) : coeff k (if sgn then B else A) =
      ∑' j : ℤ, if k=sq j then (liftTerm sgn j:K) else 0 := by
    cases sgn
    · simp only [Bool.false_eq_true,↓reduceIte,A,coeff_theta,liftTerm,Bool.false_and,Nat.cast_one]
    · rw [if_pos rfl,B_sum,coeff_theta]
      apply tsum_congr
      intro j; rw [liftTerm_eq]; simp
  by_cases ht : d∣n
  · obtain ⟨k,rfl⟩ := ht
    rw [if_pos (dvd_mul_right d k),Nat.mul_div_cancel_left _ hd,h₁,tsum_eq_sum (s:=Icc (-(H:ℤ)) (H:ℤ))]
    · apply sum_congr rfl
      intro j _
      have he : d*sq j=d*k ↔ k=sq j := by rw [Nat.mul_right_inj hd.ne'];exact eq_comm
      by_cases h : k=sq j <;> simp [he,h]
    · intro j hj
      have h : k ≠ sq j := by
        rintro rfl
        rw [mem_Icc] at hj
        have hlt : j.natAbs ≥ H+1 := by omega
        have hle := Nat.mul_le_mul_left d (Nat.pow_le_pow_left hlt 2)
        unfold sq at hn
        omega
      simp [h]
  · rw [if_neg ht,eq_comm]
    apply sum_eq_zero
    intro j _
    have h : d*sq j≠n := by rintro rfl; exact ht (dvd_mul_right ..)
    simp [h]
end
end WeiMod19
end

section
namespace WeiMod19
open PowerSeries Finset
open scoped Polynomial
noncomputable section
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
lemma coeff_digit_eval (P : Polynomial ℕ) (B k : ℕ) (hB : P.eval 1 < B) :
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


set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
def rawPolynomial : Polynomial ℕ :=
  thetaPoly 1 414 false ^3 * thetaPoly 1 414 true ^15 *
    thetaPoly 19 95 true ^18 * thetaPoly 361 21 true ^18 *
    thetaPoly 6859 5 true ^18 * thetaPoly 130321 1 true ^18

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
lemma raw_trunc : EqThrough 171955 (blocks19 4) (polyToS rawPolynomial) := by
  have a := thetaPoly_exact 1 414 171955 (by decide) (by decide) false
  have b := thetaPoly_exact 1 414 171955 (by decide) (by decide) true
  have c := thetaPoly_exact 19 95 171955 (by decide) (by decide) true
  have d := thetaPoly_exact 361 21 171955 (by decide) (by decide) true
  have e := thetaPoly_exact 6859 5 171955 (by decide) (by decide) true
  have f := thetaPoly_exact 130321 1 171955 (by decide) (by decide) true
  simp only [Bool.false_eq_true,↓reduceIte,V,PowerSeries.expand_one,AlgHom.coe_id,id_eq] at a b
  simp only [↓reduceIte] at c d e f
  have hh := (((((a.pow 3).mul (b.pow 15)).mul (c.pow 18)).mul (d.pow 18)).mul (e.pow 18)).mul (f.pow 18)
  simp only [rawPolynomial,blocks19,prod_range_succ,prod_range_zero,one_mul,map_mul,map_pow,mul_assoc] at hh ⊢
  convert hh using 1 <;> norm_num [V]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
def thetaBits (w d H : ℕ) (sgn : Bool) : ℕ :=
  ∑ j ∈ Icc (-(H:ℤ)) (H:ℤ), (liftTerm sgn j) <<< (w*(d*sq j))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
lemma thetaBits_spec (w d H : ℕ) (sgn : Bool) :
    thetaBits w d H sgn = (thetaPoly d H sgn).eval (2^w) := by
  simp only [thetaBits,thetaPoly,Polynomial.eval_finsetSum,Polynomial.eval_monomial,Nat.shiftLeft_eq,←pow_mul]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
def squ (M x : ℕ) := x*x%M
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
def mulm (M x y : ℕ) := x*y%M
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
def power3 (M x : ℕ) := mulm M (squ M x) x
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
def power15 (M x : ℕ) := let y := power3 M x; mulm M y (squ M (squ M y))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
def power18 (M x : ℕ) := squ M (mulm M (squ M (squ M (squ M x))) x)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
lemma power3_spec (M x : ℕ) : power3 M x=x^3%M := by simp only [power3,mulm,squ,Nat.mod_mul_mod]; congr 1;ring
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
lemma power15_spec (M x : ℕ) : power15 M x=x^15%M := by
  simp only [power15,power3_spec,mulm,squ,Nat.mod_mul_mod,Nat.mul_mod_mod]
  congr 1;ring
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
lemma power18_spec (M x : ℕ) : power18 M x=x^18%M := by
  simp only [power18,mulm,squ,Nat.mod_mul_mod,Nat.mul_mod_mod]
  congr 1;ring

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
def packedRaw (w L : ℕ) : ℕ :=
  let m := 2^(w*L)
  let z := mulm m (power3 m (thetaBits w 1 414 false)) (power15 m (thetaBits w 1 414 true))
  let z := mulm m z (power18 m (thetaBits w 19 95 true))
  let z := mulm m z (power18 m (thetaBits w 361 21 true))
  let z := mulm m z (power18 m (thetaBits w 6859 5 true))
  mulm m z (power18 m (thetaBits w 130321 1 true))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
lemma packedRaw_spec (w L : ℕ) : packedRaw w L = rawPolynomial.eval (2^w) % (2^w)^L := by
  simp only [packedRaw,rawPolynomial,Polynomial.eval_mul,Polynomial.eval_pow,thetaBits_spec,power3_spec,
    power15_spec,power18_spec,mulm,Nat.mod_mul_mod,Nat.mul_mod_mod,pow_mul]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
lemma digit_cut (r b L n : ℕ) (hn : n<L) :
    r%b^L/b^n%b=r/b^n%b := by
  rw [←Nat.mod_mul_right_div_self,←pow_succ,Nat.mod_mod_of_dvd _ (pow_dvd_pow b (by omega)),
    pow_succ,Nat.mod_mul_right_div_self]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
def rawDigit (x n : ℕ) : ℕ := (x >>> (800*n)) % 2^800 % 19
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
lemma rawDigit_exact (n : ℕ) (hn : n ≤ 171955) :
    coeff n (U 4 overG)=(rawDigit (packedRaw 800 171956) n:K) := by
  rw [raw_F_cutoff n (by omega),(raw_trunc n hn),toS_coeff]
  have hB : rawPolynomial.eval 1 < 2^800 := by
    change rawPolynomial.eval (2^0)<2^800
    simp only [rawPolynomial,Polynomial.eval_mul,Polynomial.eval_pow,←thetaBits_spec]
    decide +kernel
  rw [coeff_digit_eval _ _ n hB]
  unfold rawDigit
  rw [packedRaw_spec,Nat.shiftRight_eq_div_pow,pow_mul,digit_cut _ _ _ _ (by omega)]
  simp
end
end WeiMod19
end

section
namespace WeiMod19
open PowerSeries Finset
noncomputable section
def limb (w x n : ℕ) := (x >>> (w*n)) % (2^w)
lemma limb_div (w x n : ℕ) : limb w x n=x/(2^w)^n%(2^w) := by simp [limb,Nat.shiftRight_eq_div_pow,pow_mul]
lemma limb_cut (w L x n : ℕ) (hn : n<L) : limb w (x%2^(w*L)) n=limb w x n := by
  rw [limb_div,limb_div,pow_mul,digit_cut _ _ _ _ hn]
lemma limb_shr (w L x n : ℕ) : limb w (x >>> (w*L)) n=limb w x (L+n) := by
  simp only [limb,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,Nat.mul_add,pow_add]
def joinBits (w L lo hi : ℕ) := lo + (hi <<< (w*L))
lemma join_lo (w L lo hi : ℕ) : joinBits w L lo hi % 2^(w*L) = lo%2^(w*L) := by
  simp only [joinBits,Nat.shiftLeft_eq,Nat.add_mul_mod_self_right]
lemma join_hi (w L lo hi : ℕ) (hl : lo<2^(w*L)) : joinBits w L lo hi >>> (w*L)=hi := by
  simp only [joinBits,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,Nat.add_mul_div_right _ _ (by positivity : 0<2^(w*L)),Nat.div_eq_of_lt hl,zero_add]
def recode (w v : ℕ) : ℕ → ℕ → ℕ
  | 0,x => limb w x 0 % 19
  | k+1,x =>
    let L := 2^k
    joinBits v L (recode w v k (x%2^(w*L))) (recode w v k (x >>> (w*L)))
lemma recode_lt (w v k x : ℕ) (hv : 19 ≤ 2^v) : recode w v k x < 2^(v*2^k) := by
  induction k generalizing x with
  | zero => simpa only [recode,pow_zero,mul_one] using lt_of_lt_of_le (Nat.mod_lt _ (by decide : 0<19)) hv
  | succ k ih =>
    simp only [recode,joinBits,Nat.shiftLeft_eq,pow_succ,Nat.mul_assoc] at *
    have h1 := ih (x % 2^(v*0+w*2^k))
    have h2 := ih (x >>> (w*2^k))
    simp only [mul_zero,zero_add] at h1
    rw [←Nat.mul_assoc,Nat.mul_two,pow_add]
    nlinarith [Nat.succ_le_of_lt h2, Nat.mul_le_mul_right (2^(v*2^k)) (Nat.succ_le_of_lt h2)]
lemma recode_spec (w v k x n : ℕ) (hv : 19 ≤ 2^v) (hn : n<2^k) :
    limb v (recode w v k x) n = limb w x n % 19 := by
  induction k generalizing x n with
  | zero =>
    obtain rfl : n=0 := by simpa using hn
    simp only [recode,limb,Nat.mul_zero,Nat.shiftRight_zero]
    exact Nat.mod_eq_of_lt ((Nat.mod_lt _ (by decide : 0<19)).trans_le hv)
  | succ k ih =>
    simp only [recode]
    by_cases h : n<2^k
    · rw [←limb_cut v (2^k) _ n h,join_lo,Nat.mod_eq_of_lt (recode_lt w v k _ hv),ih _ _ h,limb_cut _ _ _ _ h]
    · obtain ⟨j,rfl⟩ : ∃ j, n=2^k+j := ⟨n-2^k,by omega⟩
      have hj : j<2^k := by rw [pow_succ] at hn;omega
      rw [←limb_shr v,join_hi _ _ _ _ (recode_lt w v k _ hv),ih _ _ hj,limb_shr]
def dataPoly (w : ℕ) : ℕ → ℕ → Polynomial ℕ
  | 0,x => Polynomial.C (limb w x 0 % 19)
  | k+1,x => dataPoly w k (x%2^(w*2^k)) +
            Polynomial.X^(2^k)*dataPoly w k (x >>> (w*2^k))
lemma data_eval (w v k x : ℕ) : (dataPoly w k x).eval (2^v)=recode w v k x := by
  induction k generalizing x with
  | zero => simp only [dataPoly,recode,Polynomial.eval_C]
  | succ k ih =>
    simp only [dataPoly,recode,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,ih,joinBits,Nat.shiftLeft_eq,pow_mul,Nat.mul_comm]
lemma data_mass (w k x : ℕ) : (dataPoly w k x).eval 1 ≤ 18*2^k := by
  induction k generalizing x with
  | zero => simp only [dataPoly,Polynomial.eval_C,pow_zero,mul_one]; omega
  | succ k ih =>
    simp only [dataPoly,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,one_pow,one_mul,pow_succ]
    have := ih (x % 2^(w*2^k))
    have := ih (x >>> (w*2^k))
    omega
lemma data_coeff (w k x n : ℕ) (hk : k ≤ 18) (hn : n < 2^k) :
    (dataPoly w k x).coeff n = limb w x n %19 := by
  have hb : (dataPoly w k x).eval 1 < 2^48 := lt_of_le_of_lt (data_mass ..)
    (lt_of_le_of_lt (Nat.mul_le_mul_left 18 (Nat.pow_le_pow_right (by decide) hk)) (by decide))
  rw [coeff_digit_eval _ _ n hb,data_eval,←limb_div,recode_spec _ _ _ _ _ (by decide) hn]
end
end WeiMod19
end

section
namespace WeiMod19
open Finset
def packVec (w L : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range L, f i*(2^w)^i
lemma pack_succ (w L : ℕ) (f : ℕ → ℕ) :
    packVec w (L+1) f=joinBits w L (packVec w L f) (f L) := by
  simp only [packVec,sum_range_succ,joinBits,Nat.shiftLeft_eq,pow_mul]
lemma pack_lt (w L : ℕ) (f : ℕ→ℕ) (hf : ∀ i < L, f i<2^w) :
    packVec w L f < 2^(w*L) := by
  induction L with
  | zero => simp [packVec]
  | succ L ih =>
    have ha := ih fun i hi => hf i (by omega)
    have hb := hf L (by omega)
    rw [pack_succ,joinBits,Nat.shiftLeft_eq,Nat.mul_succ,pow_add]
    have := Nat.mul_le_mul_right (2^(w*L)) (Nat.succ_le_of_lt hb)
    nlinarith
lemma limb_pack (w L : ℕ) (f : ℕ→ℕ) (hf : ∀ i < L, f i<2^w) (n : ℕ) (hn : n<L) :
    limb w (packVec w L f) n=f n := by
  induction L with
  | zero => omega
  | succ L ih =>
    have h0 (i : ℕ) (hi : i<L) := hf i (by omega)
    rw [pack_succ]
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hn) with h|rfl
    · rw [←limb_cut w L _ n h,join_lo,Nat.mod_eq_of_lt (pack_lt w L f h0)]
      exact ih h0 h
    · rw [show limb w (joinBits w n (packVec w n f) (f n)) n = limb w (joinBits w n (packVec w n f) (f n) >>> (w*n)) 0 from (limb_shr w n _ 0).symm, join_hi _ _ _ _ (pack_lt w n f h0)]
      simpa [limb,Nat.mod_eq_of_lt (hf _ (by omega))]
lemma pack_decode (w L x : ℕ) : packVec w L (limb w x)=x%2^(w*L) := by
  induction L with
  | zero => simp [packVec,Nat.mod_one]
  | succ L ih =>
    rw [pack_succ,ih,joinBits,Nat.shiftLeft_eq,limb_div,pow_mul,pow_mul,Nat.mod_pow_succ]
    ring
lemma pack_sum (w L : ℕ) (f g : ℕ→ℕ) :
    packVec w L (fun i=>f i+g i)=packVec w L f+packVec w L g := by simp [packVec,add_mul,sum_add_distrib]
lemma pack_scale (w L c : ℕ) (f : ℕ→ℕ) :
    packVec w L (fun i=>c*f i)=c*packVec w L f := by simp [packVec,mul_sum,mul_assoc]
lemma pack_const (w L b : ℕ) : packVec w L (fun _=>b)=b*∑ i ∈ range L,(2^w)^i := by
  simp [packVec,mul_sum]
def fillBits (w b : ℕ) : ℕ→ℕ
  | 0 => b
  | k+1 => let u:=fillBits w b k; joinBits w (2^k) u u
lemma fill_eq (w b k : ℕ) : fillBits w b k=packVec w (2^k) (fun _=>b) := by
  induction k with
  | zero => simp [fillBits,packVec]
  | succ k ih =>
    rw [fillBits,ih,pow_succ,Nat.mul_two,joinBits,Nat.shiftLeft_eq]
    simp only [packVec,sum_range_add,pow_add,pow_mul,mul_sum,sum_mul]
    congr 1;apply sum_congr rfl;intro i _;ring
lemma limb_and (w x y n : ℕ) : limb w (x &&& y) n=limb w x n &&& limb w y n := by
  simp only [limb,Nat.shiftRight_and_distrib,Nat.and_mod_two_pow]
lemma mask_window (w t k x n : ℕ) (ht : t≤w) (hn : n<2^k) :
    limb w ((x >>> t) &&& fillBits w (2^(w-t)-1) k) n=limb w x n /2^t := by
  have hbase : 2^(w-t)-1<2^w := lt_of_lt_of_le (Nat.pred_lt (Nat.ne_of_gt (Nat.two_pow_pos (w-t))))
      (Nat.pow_le_pow_right (by decide) (by omega))
  rw [limb_and,fill_eq,limb_pack _ _ _ (fun _ _=>hbase) _ hn,Nat.and_two_pow_sub_one_eq_mod]
  have hm : (2:ℕ)^w=2^t*2^(w-t) := by rw [←pow_add];congr 1;omega
  have hd : 2^(w-t) ∣ 2^w := pow_dvd_pow _ (by omega)
  simp only [limb,Nat.mod_mod_of_dvd _ hd,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul]
  rw [hm,Nat.mod_mul_right_div_self,Nat.div_div_eq_div_mul,Nat.mul_comm (2^t)]
def divWords (w t k reciprocal x : ℕ) :=
  (((x*reciprocal) >>> t) &&& fillBits w (2^(w-t)-1) k) % 2^(w*2^k)
def reduceWords (w t k reciprocal x : ℕ) :=
  x % 2^(w*2^k) - 19*divWords w t k reciprocal x
lemma reciprocal_div (x t a : ℕ) (h₁ : 2^t≤19*a) (h₂ : 19*a < 2^t+19)
    (hx : 19*x < 2^t) : x*a/2^t = x/19 := by
  have ht : 0<2^t := by positivity
  apply Nat.div_eq_of_lt_le <;>
    first | nlinarith [Nat.div_mul_le_self x 19,Nat.mul_le_mul_right a (Nat.div_mul_le_self x 19),
                        Nat.mul_le_mul_left (x/19) h₁]
          | have hm := Nat.mod_add_div x 19; have hh := Nat.mod_lt x (by decide : 0<19)
            nlinarith [Nat.mul_le_mul_left x (Nat.le_of_lt h₂), Nat.mul_le_mul_right (2^t) (show x%19≤18 by omega)]
end WeiMod19
end

section
namespace WeiMod19
open Polynomial Finset
lemma coeff_le_mass (P : Polynomial ℕ) (n : ℕ) : P.coeff n ≤ P.eval 1 := by
  rw [Polynomial.eval_eq_sum,Polynomial.sum]
  simp only [one_pow,mul_one]
  by_cases hn : n∈P.support
  · exact single_le_sum (fun _ _=>Nat.zero_le _) hn
  · rw [Polynomial.notMem_support_iff.mp hn];omega
lemma word_div_spec (w t k a : ℕ) (P : Polynomial ℕ) (ht : t≤w)
    (h₁ : 2^t≤19*a) (h₂ : 19*a < 2^t+19)
    (hm : 19*P.eval 1 < 2^t) (hwide : P.eval 1 * a < 2^w) :
    divWords w t k a (P.eval (2^w)) = packVec w (2^k) (fun i=>P.coeff i/19) := by
  unfold divWords
  rw [←pack_decode]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  have hrec : (P.coeff i)*a/2^t=P.coeff i/19 := reciprocal_div _ _ _ h₁ h₂
    (lt_of_le_of_lt (Nat.mul_le_mul_left 19 (coeff_le_mass P i)) hm)
  dsimp only
  rw [mask_window _ _ _ _ _ ht hi',←hrec]
  have hP : (P*Polynomial.C a).eval 1 < 2^w := by simpa using hwide
  have h := coeff_digit_eval (P*Polynomial.C a) (2^w) i hP
  rw [Polynomial.coeff_mul_C,Polynomial.eval_mul,Polynomial.eval_C,←limb_div] at h
  rw [h]
lemma word_reduce_spec (w t k a : ℕ) (P : Polynomial ℕ) (ht : t≤w)
    (h₁ : 2^t≤19*a) (h₂ : 19*a < 2^t+19)
    (hm : 19*P.eval 1 < 2^t) (hwide : P.eval 1 * a < 2^w) (hP : P.eval 1<2^w) :
    reduceWords w t k a (P.eval (2^w)) = packVec w (2^k) (fun i=>P.coeff i%19) := by
  unfold reduceWords
  rw [word_div_spec _ _ _ _ _ ht h₁ h₂ hm hwide,←pack_decode,←pack_scale]
  have hd (i : ℕ) : limb w (P.eval (2^w)) i = P.coeff i := (limb_div ..).trans (coeff_digit_eval P _ i hP).symm
  rw [show limb w (P.eval (2^w)) = P.coeff from funext hd]
  have hsum := pack_sum w (2^k) (fun i=>P.coeff i%19) (fun i=>19*(P.coeff i/19))
  simp only [Nat.mod_add_div] at hsum
  exact congrArg (fun v => v - packVec w (2^k) (fun i=>19*(P.coeff i/19))) hsum |>.trans (Nat.add_sub_cancel ..)
end WeiMod19
end

section
namespace WeiMod19
open PowerSeries Finset
noncomputable section
def Rep (N x : ℕ) (f : S) := ∀ n < N, coeff n f = (limb 5 x n:K)
lemma natmod19 (n : ℕ) : ((n%19:ℕ):K)=(n:K) := by simp
lemma rep_data (k x : ℕ) (hk : k≤18) : Rep (2^k) x (polyToS (dataPoly 5 k x)) := by
  intro n hn
  rw [toS_coeff,data_coeff _ _ _ _ hk hn,natmod19]
lemma eqrep {N x : ℕ} {f g : S} (hf : Rep (N+1) x f) (hg : Rep (N+1) x g) :
    EqThrough N f g := fun n hn => (hf n (by omega)).trans (hg n (by omega)).symm
lemma EqThrough.symm' {N : ℕ} {f g : S} (h : EqThrough N f g) : EqThrough N g f := fun n hn => (h n hn).symm
lemma EqThrough.trans' {N : ℕ} {f g h : S} (h₁ : EqThrough N f g) (h₂ : EqThrough N g h) : EqThrough N f h :=
  fun n hn => (h₁ n hn).trans (h₂ n hn)
lemma EqThrough.refl' (N : ℕ) (f : S) : EqThrough N f f := fun _ _ => rfl
lemma EqThrough.add {N : ℕ} {f g h j : S} (hf : EqThrough N f g) (hh : EqThrough N h j) :
    EqThrough N (f+h) (g+j) := by intro n hn;rw [map_add,map_add,hf _ hn,hh _ hn]
lemma EqThrough.sub {N : ℕ} {f g h j : S} (hf : EqThrough N f g) (hh : EqThrough N h j) :
    EqThrough N (f-h) (g-j) := by intro n hn;rw [map_sub,map_sub,hf _ hn,hh _ hn]
lemma EqThrough.cancel_right {N : ℕ} {f g v : S} (hv : IsUnit v) (h : EqThrough N (f*v) (g*v)) :
    EqThrough N f g := by
  obtain ⟨u,hu⟩ := hv
  have hh := h.mul (EqThrough.refl' N (↑u⁻¹:S))
  simpa only [←hu,mul_assoc,Units.mul_inv, mul_one] using hh

lemma eval_rep {P : Polynomial ℕ} {w k x : ℕ} (hw : P.eval 1 < 2^w)
    (hx : recode w 5 k x = recode w 5 k (P.eval (2^w))) :
    Rep (2^k) (recode w 5 k x) (polyToS P) := by
  intro n hn
  rw [toS_coeff,coeff_digit_eval _ _ n hw,←limb_div,hx,recode_spec _ _ _ _ _ (by decide) hn,natmod19]
lemma eval_rep_low {P : Polynomial ℕ} {w k z : ℕ} (hw : P.eval 1 < 2^w)
    (hz : ∀ n < 2^k, limb w z n=limb w (P.eval (2^w)) n) :
    Rep (2^k) (recode w 5 k z) (polyToS P) := by
  intro n hn
  rw [toS_coeff,coeff_digit_eval _ _ n hw,←limb_div,recode_spec _ _ _ _ _ (by decide) hn,natmod19,hz n hn]

def addCode (k x y : ℕ) := recode 48 5 k (recode 5 48 k x + recode 5 48 k y)
def mulCode (k x y : ℕ) := recode 48 5 k (recode 5 48 k x * recode 5 48 k y)
private lemma rep_bin (k x y : ℕ) (hk : k≤18) :
    Rep (2^k) (addCode k x y) (polyToS (dataPoly 5 k x + dataPoly 5 k y)) ∧
    Rep (2^k) (mulCode k x y) (polyToS (dataPoly 5 k x * dataPoly 5 k y)) := by
  have hmax : 18*2^k ≤ 18*2^18 := Nat.mul_le_mul_left 18 (Nat.pow_le_pow_right (by decide) hk)
  have hx := (data_mass 5 k x).trans hmax
  have hy := (data_mass 5 k y).trans hmax
  constructor
  · apply eval_rep
    · rw [Polynomial.eval_add];omega
    · rw [Polynomial.eval_add,data_eval,data_eval]
  · apply eval_rep
    · rw [Polynomial.eval_mul]
      exact lt_of_le_of_lt (Nat.mul_le_mul hx hy) (by decide)
    · rw [Polynomial.eval_mul,data_eval,data_eval]
lemma rep_ops {k x y : ℕ} {f g : S} (hk : k≤18) (hf : Rep (2^k) x f) (hg : Rep (2^k) y g) :
    Rep (2^k) (addCode k x y) (f+g) ∧ Rep (2^k) (mulCode k x y) (f*g) := by
  let a := polyToS (dataPoly 5 k x)
  let b := polyToS (dataPoly 5 k y)
  have hx : EqThrough (2^k-1) f a := fun n hn => (hf n (by have := Nat.two_pow_pos k;omega)).trans
    (rep_data _ _ hk n (by have := Nat.two_pow_pos k;omega)).symm
  have hy : EqThrough (2^k-1) g b := fun n hn => (hg n (by have := Nat.two_pow_pos k;omega)).trans
    (rep_data _ _ hk n (by have := Nat.two_pow_pos k;omega)).symm
  obtain ⟨ha,hm⟩ := rep_bin k x y hk
  rw [map_add] at ha
  rw [map_mul] at hm
  exact ⟨fun n hn => (hx.add hy n (by omega)).trans (ha n hn),
    fun n hn => (hx.mul hy n (by omega)).trans (hm n hn)⟩
end
end WeiMod19
end

section
namespace WeiMod19
open Finset PowerSeries
noncomputable section
def recip19 (t : ℕ) := (2^t+18)/19
lemma recip_bounds (t : ℕ) : 2^t≤19*recip19 t ∧ 19*recip19 t < 2^t+19 := by unfold recip19;omega
def wordRem (w t k x : ℕ) := reduceWords w t k (recip19 t) x
lemma words_compare {w t k M : ℕ} {p q : Polynomial ℕ} (ht : t≤w)
    (hm : 19*M<2^t) (hm' : M*recip19 t<2^w) (hM : M<2^w)
    (hp : p.eval 1≤M) (hq : q.eval 1≤M) (hb : 19≤2^w)
    (h : wordRem w t k (p.eval (2^w))=wordRem w t k (q.eval (2^w))) :
    EqThrough (2^k-1) (polyToS p) (polyToS q) := by
  have hrep (P : Polynomial ℕ) (hP : P.eval 1≤M) :
      wordRem w t k (P.eval (2^w))=packVec w (2^k) (fun i=>P.coeff i%19) :=
    word_reduce_spec w t k (recip19 t) P ht (recip_bounds t).1 (recip_bounds t).2
      (lt_of_le_of_lt (Nat.mul_le_mul_left 19 hP) hm)
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ hP) hm') (lt_of_le_of_lt hP hM)
  rw [hrep _ hp,hrep _ hq] at h
  intro n hn
  have hn' : n<2^k := by have := Nat.two_pow_pos k;omega
  have he := congrArg (fun z=>limb w z n) h
  change limb w (packVec w (2^k) (fun i=>p.coeff i%19)) n = limb w (packVec w (2^k) (fun i=>q.coeff i%19)) n at he
  rw [limb_pack _ _ _ (fun i _=>(Nat.mod_lt _ (by decide : 0<19)).trans_le hb) _ hn',
    limb_pack _ _ _ (fun i _=>(Nat.mod_lt _ (by decide : 0<19)).trans_le hb) _ hn'] at he
  simpa only [toS_coeff,natmod19] using congrArg (fun x : ℕ=>(x:K)) he

def reducedPoly (k : ℕ) (P : Polynomial ℕ) := ∑ i ∈ range (2^k), Polynomial.monomial i (P.coeff i%19)
lemma reduced_eval (w k : ℕ) (P : Polynomial ℕ) : (reducedPoly k P).eval (2^w)=packVec w (2^k) (fun i=>P.coeff i%19) := by
  simp only [reducedPoly,packVec,Polynomial.eval_finsetSum,Polynomial.eval_monomial]
lemma reduced_mass (k : ℕ) (P : Polynomial ℕ) : (reducedPoly k P).eval 1 ≤ 18*2^k := by
  simp only [reducedPoly,Polynomial.eval_finsetSum,Polynomial.eval_monomial,one_pow,mul_one]
  calc _ ≤ ∑ _i ∈ range (2^k),18 := sum_le_sum fun i _=> Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
       _ = _ := by simp [Nat.mul_comm]
lemma reduced_agree (k : ℕ) (P : Polynomial ℕ) :
    EqThrough (2^k-1) (polyToS (reducedPoly k P)) (polyToS P) := by
  intro i hi
  have h : i ∈ range (2^k) := mem_range.mpr (by have := Nat.two_pow_pos k;omega)
  rw [toS_coeff,toS_coeff,reducedPoly,Polynomial.finsetSum_coeff,sum_eq_single i]
  · simp [Polynomial.coeff_monomial,natmod19]
  · intro j hj hne; simp [Polynomial.coeff_monomial,hne,Ne.symm hne]
  · exact fun hh=>(hh h).elim
def WordRep (k x : ℕ) (f : S) := ∃ p : Polynomial ℕ, p.eval 1≤18*2^k ∧
    p.eval (2^96)=x ∧ EqThrough (2^k-1) (polyToS p) f
lemma word_reduced {k : ℕ} {p : Polynomial ℕ} {f : S}
    (hp : p.eval 1≤2^45) (hf : EqThrough (2^k-1) (polyToS p) f) :
    WordRep k (wordRem 96 50 k (p.eval (2^96))) f := by
  refine ⟨reducedPoly k p,reduced_mass ..,?_,(reduced_agree k p).trans' hf⟩
  rw [reduced_eval,wordRem,word_reduce_spec]
  · decide
  · exact (recip_bounds _).1
  · exact (recip_bounds _).2
  · exact lt_of_le_of_lt (Nat.mul_le_mul_left 19 hp) (by decide)
  · exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hp) (by decide)
  · exact lt_of_le_of_lt hp (by decide)
lemma word_data (k x : ℕ) : WordRep k (recode 5 96 k x) (polyToS (dataPoly 5 k x)) :=
  ⟨_,data_mass ..,data_eval ..,EqThrough.refl' _ _⟩
end
end WeiMod19
end

section
namespace WeiMod19
open PowerSeries Finset
noncomputable section
def candidateCoeffs : List ℕ := [13,5,17,15,14,11,8,3,15,0,1,1,9,5,16,13,1,5,9,4,8,5,18,17,15,16,4,12,16,2,16,15,17,14,4,4,6,17,2,0,10,15,16,10,10,15,17,9,11,4,8,0,16,1,14,11,6,14,5,3,10,10,18,0,13,0,2,2,7,9,4,15,10,0,9,8,8,8,18,2,16,7,8,7,16,1,14,2,4,11,18,3,2,15,16,10,7,18,13,1,17,13,6,11,0,8,5,9,4,12,14,4,14,6,3,6,6,17,9,1,2,15,5,5,4,6,7,3,17,9,5,8,5,4,9,1,4,14,3,5,17,13,1,2,10,8,15,0,2,10,4,10,6,15,9,15,17,11,16,16,4,13,13,9,15,10,8,2,7,0,1,5,5,0,8,16,10,11,8,18,9,3,14,1,7,0,5,2,13,10,3,8,17,17,1,0,5,5,2,4,12,7,7,10,5,9,17,5,15,9,7,14,4,9,5,10,14,3,12,9,14,14,4,8,15,17,15,12,5,17,5,0,15,4,13,17,11,3,14,11,12,2,9,4,16,5,3,1,11,12,12,17,8,6,10,17,1,4,9,7,2,12,6,8,10,14,15,11,10,16,12,0,12,6,2,5,5,8,4,11,13,9,15,18,5,12,9,12,3,7]
def candidate (i : ℕ) := candidateCoeffs.getD i 0
def packetPoly {R : Type*} [CommSemiring R] (v : R) : R :=
  ∑ j ∈ range 290, (candidate j:R)*v^j
lemma map_packetPoly {R T : Type*} [CommSemiring R] [CommSemiring T] (f : R →+* T) (v : R) :
    f (packetPoly v)=packetPoly (f v) := by simp only [packetPoly,map_sum,map_mul,map_natCast,map_pow]
def zDifference := zA*zResidual-4913*packetPoly zU
end
end WeiMod19
end

section
namespace WeiMod19
open Finset PowerSeries
noncomputable section
set_option maxRecDepth 3000 in
def wma (k x y z : ℕ) := wordRem 96 50 k (x*y+z)
set_option maxRecDepth 3000 in
lemma word_zero (k : ℕ) : WordRep k 0 0 := by
  exact ⟨0,by simp,by simp,by simpa using EqThrough.refl' (2^k-1) (0:S)⟩
set_option maxRecDepth 3000 in
lemma word_one (k : ℕ) : WordRep k 1 1 := by
  exact ⟨1,by rw [Polynomial.eval_one];have := Nat.two_pow_pos k;omega,by simp,by simpa using EqThrough.refl' (2^k-1) (1:S)⟩
set_option maxRecDepth 3000 in
lemma word_ma {k x y z : ℕ} {f g h : S} (hk : k≤18)
    (hx : WordRep k x f) (hy : WordRep k y g) (hz : WordRep k z h) :
    WordRep k (wma k x y z) (f*g+h) := by
  obtain ⟨p,hp,rfl,ep⟩ := hx
  obtain ⟨q,hq,rfl,eq⟩ := hy
  obtain ⟨r,hr,rfl,er⟩ := hz
  have e : 18*2^k ≤ 18*2^18 := Nat.mul_le_mul_left 18 (Nat.pow_le_pow_right (by decide) hk)
  have hmass : (p*q+r).eval 1≤2^45 := by
    rw [Polynomial.eval_add,Polynomial.eval_mul]
    exact (Nat.add_le_add (Nat.mul_le_mul (hp.trans e) (hq.trans e)) (hr.trans e)).trans (by decide)
  simpa only [wma,Polynomial.eval_mul,Polynomial.eval_add] using word_reduced hmass
    (show EqThrough (2^k-1) (polyToS (p*q+r)) (f*g+h) by rw [map_add,map_mul];exact (ep.mul eq).add er)
set_option maxRecDepth 3000 in
def powWord (k x : ℕ) : ℕ→ℕ
  | 0=>1
  | i+1=>wma k (powWord k x i) x 0
set_option maxRecDepth 3000 in
lemma pow_word {k x : ℕ} {f : S} (hk : k≤18) (hx : WordRep k x f) (i : ℕ) :
    WordRep k (powWord k x i) (f^i) := by
  induction i with
  | zero => simpa only [powWord,pow_zero] using word_one k
  | succ i ih => simpa only [powWord,pow_succ,add_zero] using word_ma hk ih hx (word_zero k)
set_option maxRecDepth 3000 in
lemma cand_small (n : ℕ) : candidate n≤18 := by
  have ht : candidateCoeffs.all (fun x=>decide (x≤18)) = true := by decide +kernel
  by_cases h : n<candidateCoeffs.length
  · have he := List.all_eq_true.mp ht candidateCoeffs[n] (List.getElem_mem ..)
    simpa [candidate,List.getD,h] using of_decide_eq_true he
  · simp [candidate,List.getD,h]
set_option maxRecDepth 3000 in
def blockWord (k x j : ℕ) := wordRem 96 50 k
  (∑ i ∈ range 19, candidate (19*j+i) * powWord k x i)
set_option maxRecDepth 3000 in
def blockVal (f : S) (j : ℕ) := ∑ i ∈ range 19, (candidate (19*j+i):S)*f^i
set_option maxRecDepth 3000 in
lemma block_word {k x : ℕ} {f : S} (hk : k≤18) (hx : WordRep k x f) (j : ℕ) :
    WordRep k (blockWord k x j) (blockVal f j) := by
  choose p hm hev heq using fun i=>pow_word hk hx i
  let P : Polynomial ℕ := ∑ i ∈ range 19, Polynomial.C (candidate (19*j+i))*p i
  have hp : P.eval 1≤2^45 := by
    simp only [P,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C]
    calc _ ≤ ∑ _i ∈ range 19,18*(18*2^18) := sum_le_sum fun i _ => Nat.mul_le_mul
            (cand_small _) ((hm i).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hk)))
         _ ≤ _ := by simp
  have e : EqThrough (2^k-1) (polyToS P) (blockVal f j) := by
    intro n hn
    simp only [P,map_sum,blockVal,map_mul]
    apply sum_congr rfl;intro i _
    have hh : polyToS (Polynomial.C (candidate (19*j+i)))=(candidate (19*j+i):S) := by
      calc _ = polyToS ((candidate (19*j+i):ℕ):Polynomial ℕ) := congrArg polyToS (show Polynomial.C (candidate (19*j+i)) = ((candidate (19*j+i):ℕ):Polynomial ℕ) from by simpa only [Nat.cast_id] using map_natCast (Polynomial.C (R:=ℕ)) (candidate (19*j+i)))
           _ = _ := map_natCast polyToS _
    rw [hh]
    exact ((EqThrough.refl' _ _).mul (heq i)) n hn
  simpa only [P,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,hev,blockWord] using word_reduced hp e
set_option maxRecDepth 3000 in
def packetHorner (k x : ℕ) : ℕ→ℕ→ℕ
  | 0,_=>0
  | n+1,j => wma k (powWord k x 19) (packetHorner k x n (j+1)) (blockWord k x j)
set_option maxRecDepth 3000 in
def segmentVal (f : S) (n j : ℕ) := ∑ i ∈ range (19*n), (candidate (19*j+i):S)*f^i
set_option maxRecDepth 3000 in
lemma packet_horner {k x : ℕ} {f : S} (hk : k≤18) (hx : WordRep k x f) (n j : ℕ) :
    WordRep k (packetHorner k x n j) (segmentVal f n j) := by
  induction n generalizing j with
  | zero => simpa [packetHorner,segmentVal] using word_zero k
  | succ n ih =>
    have hr := word_ma hk (pow_word hk hx 19) (ih (j+1)) (block_word hk hx j)
    suffices he : segmentVal f (n+1) j = f^19*segmentVal f n (j+1)+blockVal f j by rwa [he]
    unfold segmentVal blockVal
    rw [show 19*(n+1)=19+19*n by omega,sum_range_add,mul_sum,add_comm]
    congr 1
    apply sum_congr rfl; intro i _
    rw [pow_add,show 19*j+(19+i)=19*(j+1)+i by omega];ring
set_option maxRecDepth 3000 in
lemma packet_ends (f : S) : segmentVal f 16 0 = packetPoly f := by
  unfold segmentVal packetPoly
  rw [show 19*16=290+14 by decide,sum_range_add]
  simp only [Nat.mul_zero,zero_add]
  suffices h : (∑ i ∈ range 14, (candidate (290+i):S)*f^(290+i))=0 by rw [h,add_zero]
  apply sum_eq_zero;intro i _
  have hn : ¬290+i<candidateCoeffs.length := by change ¬290+i<290;omega
  simp [candidate,List.getD,hn]
set_option maxRecDepth 3000 in
lemma packet_word {k x : ℕ} {f : S} (hk : k≤18) (hx : WordRep k x f) :
    WordRep k (packetHorner k x 16 0) (packetPoly f) := by rw [←packet_ends];exact packet_horner hk hx ..
end
end WeiMod19
end

section
namespace WeiMod19
open Finset
def twgt (s : Bool) (i : ℕ) := if i=0 then 1 else 2*liftTerm s (i:ℤ)
lemma pair_theta (w H : ℕ) (s : Bool) : thetaBits w 1 H s =
    ∑ i ∈ range (H+1), twgt s i * 2^(w*i^2) := by
  induction H with
  | zero =>
    simp [thetaBits,sq,liftTerm,twgt]
  | succ H ih =>
    have hi : Icc (-((H+1:ℕ):ℤ)) ((H+1:ℕ):ℤ) =
        insert (-(H:ℤ)-1) (insert ((H:ℤ)+1) (Icc (-(H:ℤ)) (H:ℤ))) := by
      ext z; simp;omega
    have hleft : (-(H:ℤ)-1) ∉ insert ((H:ℤ)+1) (Icc (-(H:ℤ)) (H:ℤ)) := by simp; omega
    have hright : (H:ℤ)+1 ∉ Icc (-(H:ℤ)) (H:ℤ) := by simp
    have habs : (-(H:ℤ)-1).natAbs=H+1 := by omega
    have habs' : ((H:ℤ)+1).natAbs=H+1 := by omega
    unfold thetaBits at ih ⊢
    rw [hi,sum_insert hleft,sum_insert hright,ih]
    conv_rhs => rw [sum_range_succ]
    simp only [sq,liftTerm,twgt,Nat.succ_ne_zero,↓reduceIte,Int.natCast_succ,habs,habs',
      one_mul,Nat.shiftLeft_eq]
    ring
def thetaTree (w : ℕ) (s : Bool) : ℕ → ℕ → ℕ
  | 0,b => twgt s b
  | k+1,b => let m:=2^k
             thetaTree w s k b + (thetaTree w s k (b+m) <<< (w*((b+m)^2-b^2)))
lemma thetaTree_sum (w : ℕ) (s : Bool) (k b : ℕ) :
    thetaTree w s k b * 2^(w*b^2) =
      ∑ i ∈ range (2^k),twgt s (b+i)*2^(w*(b+i)^2) := by
  induction k generalizing b with
  | zero => simp [thetaTree]
  | succ k ih =>
    have h : b^2≤(b+2^k)^2 := Nat.pow_le_pow_left (Nat.le_add_right b (2^k)) _
    rw [thetaTree,Nat.shiftLeft_eq,add_mul,mul_assoc,←pow_add,←Nat.mul_add,Nat.sub_add_cancel h,ih,ih,
        pow_succ,Nat.mul_two,sum_range_add]
    simp only [Nat.add_assoc]
lemma fast_theta (w k : ℕ) (s : Bool) : thetaTree w s k 0 = (thetaPoly 1 (2^k-1) s).eval (2^w) := by
  rw [←thetaBits_spec,pair_theta,Nat.sub_add_cancel (Nat.one_le_two_pow)]
  simpa using thetaTree_sum w s k 0
end WeiMod19
end

section
namespace WeiMod19
/-! Compute the reciprocal of the signed theta series by Newton iteration.
At each doubling of the number of coefficients, b is the denominator and
v is its inverse to the preceding precision. The next approximation is
v times (2 - b v). Words of 64 bits store nonnegative representatives.
A separate exact polynomial identity certifies each generated table. -/
def tableCap (k : ℕ) : ℕ := if k=0 then 2^64 else
  let half := 2^(64*2^(k-1))
  half*half
def residue64 (k x : ℕ) : ℕ :=
  let y:=x%tableCap k
  let q:=((y*((2^32+18)/19)) >>> 32) &&& fillBits 64 (2^32-1) k
  y-19*q
def invTheta64 (b : ℕ) : ℕ→ℕ
  | 0=>1
  | k+1=>
    let v:=invTheta64 b k
    let m:=k+1
    let prod:=residue64 m ((b%tableCap m)*v)
    residue64 m (v*(fillBits 64 19 m+2-prod))
def genRatio (k h : ℕ) :=
  let a:=thetaTree 64 false h 0
  let v:=invTheta64 (thetaTree 64 true h 0) k
  residue64 k (a*v)
def genF : ℕ :=
  let k:=18
  let v:=invTheta64 (thetaTree 64 true 9 0) k
  let av:=residue64 k ((thetaTree 64 false 9 0)*v)
  let av2:=residue64 k (av*av)
  let av3:=residue64 k (av2*av)
  recode 64 5 k (residue64 k (av3*v))
def genU : ℕ :=
  let k:=16
  let av:=genRatio k 8
  let av2:=residue64 k (av*av)
  recode 64 5 k (residue64 k (av2*av2)-1)
end WeiMod19
end

section
namespace WeiMod19
def fTab19 : ℕ := genF
def uTab19 : ℕ := genU
def rTab19 : ℕ := (joinBits 5 32768 (joinBits 5 16384 (joinBits 5 8192 (joinBits 5 4096 (joinBits 5 2048 (joinBits 5 1024 (joinBits 5 512 0x298e03212832da1031eb739ec02caf4393238d0911c6f2980b920ec00021385ad528030c240636435bd6b00862885040252273d8300a463340b014b100c882c4a58c0c50298581987249d08c50f02d87235a9580051a1263a1a98c4f02c8123423091d3122e0600e031ac0400d8b204001b10e1014723cd01288e020c58c9617a5a268ca409a0233e01038c592a5002a322c9ae0308a6ac6a004ae788ce3c4ce48da203561399c76a930625ad049c5544e919c51394ee48486308693196e9390748c8c60c0d011410810603e2569c4e68d00120e7629e94a08d0148291caa3414f6a0d26b46c621b2026002304000024645ef00c8633550004ae140023384884a400494a839c220132714680054c1c5ef12dea60e09185636bd462c8c63b8695c0a448431008cc1a88f020ec5ba4f498105c52204847105a802e018b16d52caa 0x305a54b504904eb00d30915c44b4618b08102c68125ad88a260ad6661ca6815443bc687b42f589a758e0302c2b9020b03d85731ce844e58c0a628e22141ab0024b8a1630a5c35b201025e342c09030eb8210c02c6843e4203068421c80252e5ae4b14147705320400930a248b0b2438d2044086ace1791eb1ad85039c61a5482b8660c9d12008268e52014893c1f103e0f51e403092b1b585931b223244020c80454b42ce069ca663e20200b2030f1188e904a2223dc40354322dd003e05399ab7a8e4040310096519946722207282704240494ce59c5281441514ea920096acd1814f0400e8104c4040ef2b812034a6724ce580837818d50e0f88182009ce1b1272b0c51812d544f134108024847b9e103e2d6a531020f01bc51038719150481dc020c28040ac8c9cf34606025b101dd05454691dc6690c8838202984b340c3) (joinBits 5 512 0x8b20a01a124c64b945643090e3998058960012240290601525895ca044ec68d4f008914bc21015ec8c5ea03e2a8842318503799cd01c4520501930af5c980699cf4983293809780ab2187042c2c0106c83644008cf6b10f42888029ac4804433c010310e042078a52e32cd10302121800038a67442a040f16124d044ae098e3039403224834870908310052b434c9815498ad6002c0040d8d480a312c48044714ae2f80c825260e4c9010482d04a4b8446801cc60a14f2b0056b8a23354a08ce10288350ceb6b0aa728a582e446822d011123280e00d2c745ca028ad8c4a6039a1880d28a1007a4e100e06639a82986929422029a7629457942b10605610e75ca05744878a8688c5c92914b0240f9154c004e06a0324a8c771642742226346703a305a98d2808292a2b082290a5a20182f701e4039624154b0120a591af00966 0x7b1c202d68184e12ba2090870590a262c8c02a26884e8039e74984b431865a8a2010f050867008ee9252941565589ce64140109000296640d45011224bd4a045a68c591019e01842b08864898710490c204e1815e679e32049047492f4ac0a63020785023886f6854a288616a0e320cf1021a83386e01d83092084a58e3124b701406b42f02a0e736004946090c46794af6380500c4a6b1e0024012c54b00440339820096192d484842b2902a03c69789e42be02199d20156e28e25584cd7860621c0c090a58048a545e98c14d015b0031ab680ad02a0b5916534245430aa6c20b3464600e4a34940114316bde3230ea039f1015656464c001021c1900158a00461030e12b1e13c92f300080312872c88329080a968040ed4b80d62d7292590912202ca0e6144359448380680aa46018a474251028877acae635e281830420e6)) (joinBits 5 1024 (joinBits 5 512 0x2b4a90354c184c403d526262218c8001052034b289c205b9257b403049ab82a458c5714110f29c054a8053424982d028aced6310803d2c5882601928824ee894903256c645ca5a206040ab1b1686a9ef5adcc1a5603b52c000a17a22a03911421f20056262c22041ef69081299c44240902c0c118727088b8164203106238cd2c5f04a54b18c61095d160a2758d4c0a56a89c2c04a457880e01c71629a33b45032ca45092123d40004c303d2c59ccf78145441f031d640280281968020f001431000a38496f0224c218a5524c41242e02c0092dcb58e4388912020e932dc3328c51462691c0049445290ec22e0a8aded0824003d62615ab03ca70aca07920382a061200431ced03dc47a947419a0344507c1a31282600de63ac81024e238dc5041006c012048c64018a891815394d021c842dc94b58b038040000f31c51730eb 0x182093984a4146708911408ac0006d0308379e0031d0a4a4a37342d005316002e049ef92e460220f71e4b00e402c400915e059de003e1048c23341e24908903ca92a4ab59c8d132280be455240a709c11854a32e4701dc603c693222102d2571807948e433ce65ba428a5520352c58606020606a99050e4d701040497059d6402845915e7036071348f0216b599f17812f5396e01e0f1a8a04b0283312002c403248b145ae391272916428567748ac025430ad6e30080021b0621ae02de9534c69104f18c852202b5206904007292481399242e0b1b8634164901189295cf011ef13985045e460d670056d4296d7b927198ad029d14a560215211ae2f0404241a029224f4302c42e2d3a944801215a8278ad650b823039102c12a029af4c5a8409008046e1452f088af045016a8903ad062acd183d623c2030314278a0f00c8c) (joinBits 5 512 0x79c820395193dc4238315bdae13e427140f001646b22778c50638e50282a29c52039a07c1c45ca32711a75961153e520100b5b1a968922898c051d0362600015c12c04a0282a3496b0122f7810d005430a82b0264e4922c02d4c03ca438651510c002d8c20a41302262260a88841104ee300414a9c8611e72896d0114c520c8000eb79da07090a89500404262c9460363058403631718462e0c1d21b461018848ac8603607735090182d5084e01d0670c6f63547680ac0224c7858791c877ba290456669c29319266182e08d85401d2638eb090206b9c491c120188a72c24040cf345251b225598277c8cd10831038016b04139dc37398948405531b103807691aa045cf895e0018a3544d100ce76488a4bd496916c03e026296413a22395320462050c2182a118460b43981021cd18d622498f5ac042c82003cae1c0e802105 0x120e604085738420224f23d2202a0b498d10406610c201a9ee2b5e3038a700a451b56193d4700129209cb5806a78006346200a00d884ac7310e224804195203ce91b232048883416e296420a82449c310802d041a34918b5900a7220a798a90adca038e82c9a50260b0b90c004a42c149021e33bd4f1c9a8398d101ded241e723cf1426410400103e4453e4a0392453d0b339ca0c4c883512585516c20b03c6a30d81014cb5956f4386c6b1a308042509cb005242c57231cee64a2463d8259ce20152b1840802d8589c0a040b048c29038a03446a5454a1c4a30164d5892e3a1c55a92902532404835a58d3a16a310098b90c39e313406c5a9af21424015d2888250298052da033431541e20450812c6501c92006064a2095c10b53c305902f030461962f028460c1a8005456ca0f019223b8405bd03794b2031f049463325ca))) (joinBits 5 2048 (joinBits 5 1024 (joinBits 5 512 0x645e90248d72c0e020a74a4208c0e749dcb421c3184810200a5a80731daa389864a14d001ee04040711c800daf2456c01d80595e7010d278c2d5c20d3b962024650140f0894279528030ea3c0c87c56c8b5e44bda75a0af435b14162f1b5a3039e60118f11a12014251818749c4a48daa1142c9310702d4022a4811606645304c880420e603cc42ad110284628e31048915c58e04071331d0490278ae0800d8812a4d211c612582014f080dab719cc33dca11c2d2012c395253ca035005162c8b012223a64a03d43146260092751d903890020c67019f070d1290e0d0110d700476990a0440e6ad64009c2725720462c5388e0246c4164d434a459405039c8589ae6b06b7860f00e201adac61967084483bce628c9291187840083912a410870189143ce700c080c94f541460b0ac2943221a0d0388a04a065262a6c50c63d62 0x4a9c0002028452a298c42c17201164084807ad6d4a0847954c13a303c44458caa7902e102110498b5210c0018e5448e19000898608382521c8a03da82b6062803102c8913d81695f0011af3418b0286f504cd011514c5b20306e6118c53a504b1200186858520715d08204a020c96b2022862a6ae4714527144ec40c296ad4892c4c7b82403ce96c4d2004f03300252e446a1a32b14689c4101861140ed0ca51424617a9473846d00da90420f01a452a4e100112005a60104031ccd7114e12da00481232cd1414a570e4b021a73b52878a2d8418832584001707120319d02334eb1b1a604061200800460f49a4d3958b844a8514ea529ec039a27b0ca60dc45c87083d88920060120688a2d0403130cb1031715c030048a06b1317c20c6b9e30312091a042a6114110f015623c0c95022c2acab80a423aa415ad2b68811219a0) (joinBits 5 512 0xb48f024065086570e4c34042005327053200c1261230029508c523019ac619694044750e5201cf18416812527745a904860614e81a021330e9631ca120ac6950614091028aa2a8e404a50694310006702cef0808f92e2f5b1071846b036253c8ec2980074044731228954803ce50b8e801001802080064e88e4e01dc80108e4024060140002262c20d3180a8348d03d6a23c8b00cae1c60042a4f889862c98a80103895832a4e5020c60806c0364b93c2d1860930140049c830a09044e7935aa8ca4a93952744c01a9c8045aa494820312178c890194524103044e890d3149249024ae02568500ac32846430ec029c2288107b164324e82910c714516c828408a13c52b52cac0284123c42014ef4887263c02808c0589c06990d01a104c4d0288e5801c71b8c01390d0482f938830008a536320406668e200280a09dc07a9ea 0x735b191d423ac02011a388a22000e8249ef02130325e30490a62805129c53140900a02845021264f4486b1a9c9841510145223247011cb6a92c008ab619810292983e2281529429c9045722b54a14a51640cf019c709db1520c1030e6429cd524500a0e03446b102208c846020b150d4203011941e38b5d038d12224a47ac810164642d305822311dc34344023510000d2414ca0218f514e60210d50924035b08848e5b46a240a103e271a9e80c98870a2f009687ac2430ce950d6e8c543920a009da02808d045720ac450320763a06018ec61945309a30ae292ad2d62962041a8928710a1e60bce5309d06020d044ce6a4cc0186f10e4c045c243220014a84b468930093218a019e83922e2bc10899e20092682c703ae077990f792004ac001b1c963466038aa880240306950dc401e218164e8a111428c9749924220f01469)) (joinBits 5 1024 (joinBits 5 512 0x68065034267a4122ad413896f0244d2282230da16863202daa2008818009145ad0952032da56006d690ee5b1632c110025ef391670096b1bd90000a8932474194e6884a001e71b92c404e55b9a0128ce9456c034c68022c00e23249ef0440579a2a02c8829de80ad00540e00292f6018e0806f81e4d03a316482481026214127c420509b208ca3424245902158cce009e0888c2030905c5842056f1ae23491087acaa00a4639cc033c0a1c82670d423b4620406073151021ef6ae04039890996d02492214a141c8b1c52500a252ba4f52d2638cef0092d23de772603634ef1922d1062680a012ae0f004a78b06401a04539ef0114e125c574229248e069408329210352c2aa30598ea248ed019822b44100cae8b22c03d092b8a0044a240247010201c469138eb4b4210384463247104e519a44010311844f61243244c392568 0x60daa6350690d2f026511a610406265c843299b162c67001a41bd88029f21b1aa01c6e1984c01cf0204d2004523a12e0214069583895ce80a02031a5049a83c42e639611c5d21ca5133d2069de47b5e7288f103d0a9464601d66349a142d6d404426c1ee422070340f3b02a6a860208245096e6bc8802d8f4160100e484a9e602d003482e00d430120a0956871d48025122c5ad6194c2116202c6e019a660906518a72b10a011926b4114c24e39dae6958704871680410398f21a2b13630309077925031c9001c32190900c500305675bc0031651038e92b2090081070d82015120c5ad040b2618003ba0f6aa4501a2d1ade123c0b3a87201e501c10e7b5e24818f3bc868b88c81d688a06b5b06d3b0f101172935050394489449289c51044739920725e2040f16c4ce0264c0c4505924188901041617a02e0002e4b11001627) (joinBits 5 512 0x2b43258c510c6431c1b03940953e086c4436a4cb4c2410118333dea0144d629a56b165398b1609aa5ac2704a4e0916c3942e429c239c02528e002da37360e03e4d41c810458610169001ce911ab12ce9084220446921c047190f811670018e7160e8b64c6888811d49031cb4b8cf5bc2f6920223a430486b429a0001f1398437c5801a9f05c0716189003c232c86812c10925e978543528d001d475444a038716b4230107204a250384b7a031305ac50970005812340c715451290101ccb63cea0bd4669e2780cef09caf6c80021167214a0604e401da3580af03cad2ac0472c4b8982f2a1af39e0f020041a5049200639cf249e241314902c6b0ad6300c8630888044641c209005060aa4e6c1e5604ea0048413549438c41ac22034101c84b181e65ad637092c3956c885604485120ca80c8c7028b03896b03c69818a97b831 0x6c84c049f23b48b04867440e004982380b09408783e4f019ae70463744e9890a102d6658170114830c811125a9129c3685af2a0ca899b17adad0256d420e402a0388c927b56f3a8258c9471948904a460c410788b188cad81d715152e031e9208c900c4f7b644015a88ade3028cb715418b03021630000a87344991d800160f01480044256c889744e339c6b9354e5b008230a3631c5782110120972603048c020e464a8cc4a9ec521b07ba4f015a8844425a1a63a90c590492b1e600e47795e700ce112d6901dc83008d03ce9680b0314c0894a000947901226198192cac015648406f1852e595e083dd23b0e301e46738a52c58768d47044500c52c03cf14244b8b8a74a025281ea5252602d2b01842820a21864661de01308702d4a1240b0422e64530022091a929025ab62d2d2808849d24034246286b111083a0a902224)))) (joinBits 5 4096 (joinBits 5 2048 (joinBits 5 1024 (joinBits 5 512 0x81c0e02e4f235451bcc00920e525e172c87019c984110299418357111e432b0af032037c626004260106d009a25400e009a00aca4101b27b1af015497a90d02dc002608040480ad1013cf02b1c0800f24b5d232889629a0339b07b523030c240c4603987699ef3a2274be4762c63644c6020630850b628cc21e0943a0a94829015e552d0c03c6839847010487aa2b02c4739dec3a943498c9048c4244616b02d18152016424190d441a5684200984c5c9862b0504192e004867a9a604084701460299041d7129012698812c0cf684ab02d328c46141d874c988789e590060018e71ae30018b23196a0089208000048ae935a31b0263be470284b419404464f69151000a43454f1946149006038e9941305a587109ec5110d6102d0422d1c5e000caa4100a4a1001a9c03a6276286d040e8901c94422d0b1c22c1b0719430062c 0x5b1d03390d8350d03572415628b9c96924c585253ca404ac2d93567549b0688c00106c2a8c8019af50d4a096210a1cc92ce081c0002245244e86b0893198c0406081a0700c11234290416792d670124f32c26048e38c1c62aca4030aa028c778ca013dec0080e024282a525580d13b1c5800114213192dc491d445416f3108e0297240524029f20294d139e6580460b4c5348b00098b0010a31dec4ac20310a09142e0186938e2e00deb634080046c4a1ec034a16888e5864c5c0ee02848810e77b4c79244800d928a5f04be2e91c466b9c038c69016248a920039627256802de9924d10112a30c8162991205c331d0c79821049204bde66c96e3c1e7018073b0c801241429c203d830ae2302cae39c470164358a4e1c4a0091cc0156d6a2292a5a652564029b24884e2b44841dd223922930a35952e2ca275a20f8a4010198f) (joinBits 5 512 0x635217b80243886024903390f040274aa2d01560144630362b22d2c4906f48842008c03498d40c67229060495182dd2198307364d1c9263a140142475a0a41059081d21040897a98e01188698c23c1095c82b608a2341c9010e062d2d19a252c63280a4e7246f031c76c422020e8488e002cc894963005d26992878dac49c40002207000b608492c80802c894c0ad3202a22424609452420a48ccd4b8210b1a38a5220043070005012093882579cb03bd5181c6b1b0c30415148c685a99163d6c6adca795210097260605024854ca44004404a5a902a44415a37046e600ed028cd19586018cd234290090960e2d3c0486450a59d84248013158e7b4aa214913a44200502480ea02d8601d2e3048e7b64a444052b84b031d02b400398ec80c8c7862052ce3041b11c0a0005033a82c018874148a004af948e60006b9358903a2f 0x3c0322a22152d6d041ec19592009a86c0673a54f1b48c821ae41531011611806a728e98ba2982c0b804ef008ad6362c00a252180800de40b0080288a2a44022d32636090222053168041cd948cc001454308061947034ae748253456b5c4f2285e279d8a908ab0146f8bd400224632248895656112b304822a4ce03927242252854c33d451954a28ca2015c0494aa03dce2b0c3000a3111f20202338ca261d2c240a30150730100135e85104f01c0f09e31400604b9090102278c3120cb00b10f81931004a30224b5b63200204600710adc011def614c18242d018f001d0e949099494189c0d79e01035624c24b0351103c88030ac3908f014ad595ec8318d2bc32034a14a6251bd8c70e320258e0ae5278546195c6798876c52743924001c70c8eb1218d0482c2a54d019ac5ad45540f01b542021ae48d8100e2c08e2189c44)) (joinBits 5 1024 (joinBits 5 512 0x818ab70da80b56d020e90c50f040ea3c5ec025eb43ca1325e461a223058d4c60b404917124f5350d0102c03c3049c4a028a041cf29296f629a90024e33648044aa338af806322895229db112c25028297b16304542711c10254c204a4048e2782095c0814aa4e00da7189a772c4b3356401e400197190d810a23248d677a18c59ca7216424822f4adc2004b23b96e048a100dce8186e61080005868b9c7040d15c22a18c613442c0b9824a00404a097b98a04901699280022a0210d0002b4b560808a900c9101e49691ac33e0c2c9800390071ca73ad3022ccc14001240441b05009e0c7a8d02806001cac09db1030c51188b3a1e723152340007482f01d51089515086c01851628022c1a8015e5220ae0240e624c1025a96c8f10024f084c180400605b203e309124773dc12342703c89588e57411118dae2a0c45a1e71b5e6 0x924050316310972699a71257000caa790ab03629538c20116d1254001c0e38dc701a329256b71130185450224e38002685cd0b5a4014c5298ce60d272acc48ac2c8063050e4f5c4212a08730c0203c8d3bc4800cc27ac32141eb20570618d11c44001c6692da48450330430618e12a02f049255086900caa30ca20390b2b12f03e40942210bdb28a4c902e42310246a0069062800541035c949a2a31c4e39140498ab934ec486011a94790560044848bca00462652a4c3087208de55b4aa7c48c0004a59c506058d849515b8821240f01d8960604035cd2420f024700b0e803e2d39c4633443609a80059272c70895a53ae4902a2d0860f3c8104264d609b260d2958cf14ad927808b81c700162e78c06010c8519c1714b22a8620a64428d8400e080ca40010633aca893d0b5362f008e4695ac0354a3adc900426531ca03828) (joinBits 5 512 0x2c404908ee9404122c213b0ad0a64a73c45038038a0a40450e420665460a4bcae385c13b0a80323030dc5319a40b166428a06ad4d004872b120025b2928220064864049020cb4a2317a2451952301db272d087840d4352e01ccb194ec614ce721c54060d1a56a7bc4b638208158644650014435352c04449315c26a8ce641cf90e404088e0420452d248154f7940b6296719e10035c629d2802c0840551041047a150028602322c6880d201b0005c51c9622886118a12019433aa2f31c72124a518107528205a571900eb6348a195e1005ec306200494b8b16f62e0029c690104b688a40291073d2510ced199ec3986258504012250a06200da611065014c008250038cf93c85089e622182002476adc78382f29c8f02641281d1410425344d334a04092e8c84778c6a1a9e82155004626894ac0382539d242bd220250988150 0x83249008006c9ed030c51b62101868038c90458308a4993609204e40240702427749d201a3184428909cb635e25856b199854c8a001c0379ca401dca0c48e218d07a4927aded698420090f2012f701204a5d10b403239f1024e794466042065a182020cf646270288b8b9e3230b0125a00218e10a4c01db07a222028e094485341277b48b2ba055a9444ad6b08540286310084503d4459972014e8209af491e2114016c5c3881d2045a3480cd78601038ad13a4a5022e03da612a060006422c20040ad639080122c4a06b5a98362221014a05c44869d053996b021e85248548d2131e0e78c527bd8f901d212922581e431588001cb521320416e4c40342481125ed0a0e16a0ea021c33946d029302394c89883515b201648895a903e223b98903820421f201ce17be52436048a4e40284c70de05c9cf08dc302169505e60ba2c))) (joinBits 5 2048 (joinBits 5 1024 (joinBits 5 512 0x91c86692105b8c972805328280094a7b906808ef09502040462223001484916440018e039810024191201020b04adc07aa0018801035467b460438e929cc3038522c82a5240d30a508942a2c5a85908e1a46d890510a4c1028513ad41026042b90d246052a04c78d0a428c10344358c43345641346e79e2333ce7011d17019200dea92144009012c9040486f206054bdd2410a2015224c0848016a8b12e025a94aa0d930aa1b1422c55234403608ac645a72284009e43018d15148c040015058f934aa1c8ca2b8301b80300c112c9ee801528388940cc70c4ef040124304c035a50324403a2660d6d01e26385891042e700e2049711a9e6632500a52302dc4111ae3a4b22c99281c459148b78541944e13b804129800422553020005836840e5be202b1a58220110d4e034ec93167488660ca28730f04ac08025316494d040cb 0x3b8e300e021b0e92b425618634400b8b949105a7231ab3b825820f10452519d4c01d0e7adee7802b894454406974900034ca52832294f15b584315c8840460044f52c49029603acce00d6b18960038a3690b17b2402382d0208e7bccb33dc968d80045ca90c2c9344528a301b82094412234e02ca32048c0595ec004838912a03e115b4a959daa8a10280d008c1a10396e31a2e809e060627620284a8cc039e869e450118d0014904506701a6011a48ade062605424b203d403880689d514a6280490689a075c9656c20338d1272d6751dc520488449ae4388603d0a20d0c03c6d3c4204046f60c627b8c8334920008c4ad4f8b427724668ae4f7c41203dd03956801224218120084a0208a00e03081d07c5701886a020ad58c310b027835ce041207886a90db06c90843d710494971223600020b4e63048903d677864002542) (joinBits 5 512 0x591cf0218f1c205029f18006f000cc435b101e4168c8f798726242a01de11860b2bd1282de802cea5248031c0a69c2d619e0302424a48c131c6730e832a0d02d2a730e8044b07bdab18c62235f0388303120f011e7949253b4cb33825324a01192a04a438386f018f1915100200b784ab02e499052e1b20e4844900c8e8b04363ce8744ab00c005a8f26b8f0931c0590e70ba003084c52df04c5c139da1029703a88100c07390e28a60c311c040e12239a90418d6a9e4215c58946e4a48c5c511049300850f010483840c041c358ca4048208b82f701c958e510312228d321160183d9202c2f4a58a6c82459a4e0a108119059262e7440c681606b9ce01a2b1a54a014cd790e21924e09d803c6219442901d094a0621a0a86bd4a02cea7b18a018ef3c80e028a0249f0020495a00000a2b0882788424704c8048487a6321b0a9 0x90caa03a0129632042212964a6180668067199e2698080494061926695cd2310630e266a82e03e4602448020a36a58e000205162d03d21888ad73421504310206d234a0921607186003c806c80a43530438b178a1032972921ee3c9ad539646ad49028888049204a2e0c863289ea2056830c8731c8c049a042a011c52f048486c8600240b040e2239ce01e073b5810422f8140e024458a881189050160a021e028dd151dea411010254f59903209884864f028cc4c22300e224410890d05419880112678200049f25100b2287000cab21e40485cf0404e605ec124226960b6c9887154801cb1498c602a2f73911019e4594e5028ec28c60085ca4c64a01a4d9102649dcf094680460f7bd043a98c900c98316711cf100d834ad905c4b13240200e01440a7048e37a8ea210604c0684b18080d0e0002a02d00201a32c5ad4b4d0)) (joinBits 5 1024 (joinBits 5 512 0x7382a01d862a0110a60843cf0046034c64b1c4ed3141092a0f788289444f908f23bcc41a4cb0258e93d20018297c92e0c1e083da70b04d244e2048284b82a6280c618a67c54660251021046b5d102947090e8039023496d008cc5a0e2005ab3088e032202946e710666bdca0012c8048f092101455142811709008896b3ae0c2c165298490454d5bd3204109839c60288e10daf0c1e8424880054968a2f6952a534ed9300f521d1028cb949f2001ec4404302d871a1af019924aa0a5b5090c00900470286498b50383a0d049cd105407aceb52070598e72b048298c54b0e32c5220c64b035e709c520302321cc748c2d3c40f89e050158700c4d1284c7120561ce54910633411035a41ad6c0106f219c8034617c1c0019048460f6480d40dad025e0519c100a49898b00362f49886308523c9e4116486b10c2b04a6390e49631 0x4ad2591e52604072384002c6600647611240304a1b4cc035ad7342103ca628503634a69018402881685ec5a16763d300224060e0901509530c990c83124ac341686496f82d6c32e0b00c4f89d4c03a08934d1108ca0a8c2849f05080c02a11531c34c8e8899f1709455b9ea0264820169030c4780520180939d90045a31494361a00824ea00ced38e4c69087489f101c0e621e03b64249961904a292c8a2add220c6c725030a0200024222060014c9585cd1288f7958e582044302f02d523c900304cf6906e8086390920042508c8c8045e38ad600120a0b4680218e58a491424a82ded020a1709608498e6284d0312b8be01942407818c3464538d8730451105f18ca223ba310414c2280c03da6801819162c095cc08a45601ae01a11789d2691c10bced0a5ac3a1f002d6460e470156a814060422003a4c01e52629c8921ab) (joinBits 5 512 0x4c04a39824928e67c0d05384f00c1021cab0318b88ca3624d24a5b0701108850703d0050e4044864930c180c917018f02a444b906031b29346302a288a822040e22ca281bce75296404246885c363a5061049032057206e3c5a223e123256c924e40c20d8c6526b08b505f1001cc3c22d01912229cd095d27946b4396f0404c028ae131657c5e502a2e1288400a0802d4828c100456c5bd22021456c567021201218b884c854608041402092c281c762da30346b940c0499c823441942007c925741e46a10038d0e934310022f43985009c31a9ca2888f40e4068ce4885cd03c82148052300879dd07094178605004c7929f0006000a0b103123610aa000a14055221a4294926045c67ba0634591600d20046a4b41261569215e91384b6bc8913948200310c5d092647021ea480e4041a16114f1b9ca3b06730da128cc102a0c 0x31440291193545228124190b014ef688d20462961164041c682de860140318260a0b18088b08631328058c1488a42c04005334e9049e512d2f8c002932021298870d9201549510005042e2942349a08638060096260986034c55496f029876a451000e809d0e6a50b93101010107210f5c0814ba4d039a38adca6bd1024605385404b9cd009a6308e4629410240603c0d19e4701c2f0998b7b020035ec5a4e48a5c4009ea4b566011c7180ed408c039c04005f022dcf021262be4101c20744890014a194a84310993df200a11140a054650529920440e3980a235606b6217bc50481611b5129241131ce7240f20092a7c80f01d72044870c4435354763ce1808c6011500b043292117ad903a94464863004ee5398d01004805c4039ef90a4a02a0022582240ed7b94504952011d15bcec5a64a006527a0c10a10b0ac4e920e6))))) (joinBits 5 8192 (joinBits 5 4096 (joinBits 5 2048 (joinBits 5 1024 (joinBits 5 512 0x79cd13bd863b207024060a949521c40c4a38c50d8424d034223b251018014c1b20388b69d85029c67c62e41d0d09e2000d60428c70300b94849024e35be2641ce47c9cb338ab6010312df0925224801082a210190c01d2f005e76180a62c24421aa7ac0071ca40016b72dab92cab60e44639a86ad620324470943034ef2a965038808152a00a415400d78c406ac44024444c8522102c929e5025f2589cc74a476908738e2f5180971de1591436912f79cec0448c594ca022502b0f282a2d1bd84691c8600600464f741eb09644602236a9c08ba410346c7c9ab029cd09c70011456a88200c21741f120def8190700dc8539cd00c1223460045440c58c58243189ce0260591ca2829911c40d485a932031012028399203d033952b532259410f79120780e0012325324a82025028ab7c9aa6255104183714cb00d042154400a29 0x4118b42cf219cc53b40e628e2614118356541dae10d8d01c6f58db002441204b28258d1b2431820941564039202490b3282b73cc968c88749a601530138520116b71890006121108e0082372227611ab7114a014208c9ac1154190902029ad0a1900c0e201dcc3014580df0086446b1ee9458361a29030f08140200072018f20b8a0098cf5115259c630424d7b88d898c0140ce18650115c3044e712565030ca7180c0220a4a1d202c476a54d384093b46c0246382c2b805706458c020c40c40944a42244514b1cf50043708f0521856ba08389e90301259421030726b966418c461e11740b091031041268196f6a823311662b0924b6310216978dd20048a895cb015033956b031483aa0c394ad4c160011ca8490084165931c20160278920115cb595707c1c95b9ef61086418e8129651b1e20014b48045020220860a335f2) (joinBits 5 512 0x785ea01d2d82e460492a5ad8001a0151a4451c439296c02c7149d4d0a46b2a9a2025ab3a95141048111c9811ed19e0e918e78b432490688a1eb049706a08d0014909a017a2091199029a126b4af000c089ccc2c1672b9d02191211cc2044eb3058c03631718ed035e06956404570494aa881637008903ca7109678ac42224880460069e48925499080e638aa11524799c75222d6a10a28d4002a2432247010ae1b0e31904779c05799e20b521044cd6a4af00c031a4844490a2b14c02e3148d2f03846338c502e4813e45029517a5072b8203a8020300181a08538cb7a5c3016028900b18c892be0332827444cd6010a04027298212280a0394f8a86700c2909832385ec838ed2a0ca746030418f321ad3822b088e90822a0adc703cd280cae0122c6388a00e32000a0039e58bd6382de26b04f026272362848da521a2a03cb1 0x53e02005e713a215c82d738257a58c1946e038ee72143384d032c70186227a6060247259844021610b00103ccc545ac00020298126396f30ce3039292a98b5c2015aa1001c4c08da4805228c52662524801854a5a18ae4f294c31c9ea001893850001da71056689527511407150d49981004cf031cb2ac52810d2815290995002c0e530c2041003ae4601e0b0b5e5000a052020434e503e4a015ef58a490098f739c8001d223e0891532794a312004908ca701e2682044c8120a08201c8508d64039c174930104d070cc27aa0d12525008614b0890ba4b4355168d0849d6d0450a4994d034a952548008cf014830222b5c18a301463b46203d49411eb29d233394202d625b080545aa245c07348a6340f0442913a0f4390c041a20182081cac0098a28d44311901316323612000a903465108681ac0e5bd043a48a02202000d2)) (joinBits 5 1024 (joinBits 5 512 0x5c44f3b0ae03a2503e2831c2a2300a898834c0a301ce27a9a17264772248528a6038080c10b0388b631a058530595085a220721e30144242926890a00b0c93956541204038a75c8c5015e1708aa00a119086c02531644506bca98c93004a322252f7a5ac1ad0a038098ac2c018504ac450a24f335493b128094e693c831c44d00e2813607044ee00a22425ec3146930dcf80cca025d1945ac2b0ac029e290150180eb035a980d7003d4b930c60156f28cac0448e00c5014086205a1008016856d1c805611670210738d036bd612300f3bdc039a2a014245204c8a9a12a1ed011100bc310480c42589488ad13a426418983568038e96458830c645b026928c02b84a0084f0396f0194e64527038e64085201d49945e2512090b52304907124856a4627104b02d6218d608b620442424b60962a4d219b2608ef5c44c7a52b03c25 0x8a90f7240c01904028b0594d102e2a1a5c20496e70983038ae628011b4e93b9e0029045c4ab730a56442b0260f1b96f32dee912237aca8616111124f6a4c0899ce79903021ec81dc003dc16a0b1606458a0cf7912e68165008494bde09056324a31724aa20a4801c903a5820282d9300e0119293e4602a4643df17c4028ba2b0260052124284eb59649024658004c20a2e2c8884993204a3270824229a893586234b202c2d11d6502020610e40c9914818b446085c160030329010c6422a54927514e98364a020a052cae02120115c6018e05c8e6020ac00d4c6a8882c412011802984288a212a90c016325a18f014aa0394749a031c9b20a5e839169538e0038430418e409e90014d3a24b5a8a449c241822f88804011e9029ef1bdc0094890bd4028d0200a10801eb01c68795e7035088008d02d504be511a92d102100296b) (joinBits 5 512 0x4398b82ce03c4c802cf05a8c102c848b86704591330512a44a7ca0f0144529080919e73280b94923180ca01c8a03d6b039cf1a5ef02e2678e43009860992559e500c84c035487a940411206a84502d912a851639a01b20c386317b22f01d50098a1689ec74127038464c06903c434280831c510c6283352c02d0f012401ba0f83ca25c0802bc2e4256a0456d4a4c103e065a98903c701914e01dca4a42b8914d012270104a43843939c02423201a040ada28182e68888709e24442f48505036082146e33569036086156d0082d1088e60c807c44072d61635a6030046118c7b1822390a29a050c88401e025b58e0225258450015102358d039af800c184822448e50423273c2b3b4e90ac08001b1684828ade491487546285b9e110a4f18e0439c0d5906c035aa79ca400de7910ee1100f631e33b0607444d0298d839e572e52 0x8b820424c7325e6039634998b7304c7488c049e20b5cb7116f8c06c921886414070cc92394b20d3233083035c740502046294c9e039d32820a289d5272030030a2184128b50423ce85a8a2134220091212007004f2320670102e119ef02e0d4a0e6925c77464702cc63b86a2454810a5000d0a4314b7c0472c54b149a4291a503d0b2b0a48ac06734ee02c613ac090184a00a2f1b8c82a130489c58c14a0322670468719e68a9622206d7841203e0d70c720494a69ce602c0a019e602d30605302403279100041af6b86b316067bd27025e09310239c8e0398e41a40100e350c2f8987193e2c910620092e681eb01ca76ba1212e4b0a8ef9096f6a8c60340144a2e215c582e52810e219a12034a84910f0162a611ab01d8e2a10200c0d7c80061140148a000112528cb0c844925c10392f0ae2293151925e6221e7095b20bd65))) (joinBits 5 2048 (joinBits 5 1024 (joinBits 5 512 0x414900320049dc0480c542c258a5508480203e0f8812000c409098d041702c1240499218caf3b5502054e0248d321a9715f16a58203d656494984027145a1409097c44d21526535100bd450850c024016b0a10486680e0d82926644f2030276262a0492f2a1ac62cef72a0829e0341d62015eb1086f029b16c6060080908d4603920880cc44641891a0034a0730e26112092c0600100940e5825c9388e6208912c5a1088ca73572680e71a08200ce83214f0282f4164c599ea012481a5ca8c630045492a5038098c11a502062071d460200f4182c040c240849046441051203ca6522063244440c8003c850b0ce12521038a3016469446c5b02c3be1054480230c04ad6a7840c2a9b23264a02de10120502c8529884811884ca0680984200460444949228944cb43ca273d87229d0000ec6bc6103cf18c44e01ce7621ec01da2 0x790a1699a07458e40550081ec4144981c500316f6018102a06095630080b939657c1b1499010190853450394f09398c2390021cb2020e463984021904a9a4018a1004240414c7c8a61824e0a14f019ac7894d406232008e049ed0a528205ad33d8653de66264713a284b151619913a868044645c88300c4a2092a5c08b8bceb1b4a0824c60084982c250a9d12350d924268b127025a438c20019c41b9f101c00514610120791d8d08d11889600402a22deb1a50d4c62a0224d0a8a73aa2688d055c9503be41119503ac800c40f61172018492ac7100890080e77846d04a027442f895300246e6ade93b0d06b9a61b1110b6480344621c32021f062080014527a4e402d51388a62c14c93a2d03c7001568680604a90d018910a1a80a1010416d0464039229749ea6900c209a95852d0280f64a230212a001222950758d46908e6) (joinBits 5 512 0x4a063049a28a8cf00502820b28b9202991202a4e53845598d01210d02d0a699401a92b704717c14502deb6056c60a412bc8e88c62002501048a005447bdc883645789a31b20c834c80050303900825e980d407098f42c690354a338ca049b123c11044292b9ed01d6d3c84a3c42763e41034a1238c3435620b18702046449ec919ec244668ca32411aa14465904887c56b9220f011a61c1c103488514c51c5818c541200445898f01d30039a33263282602635b129a2c0325024612011837a188039000c98200540049c72c58019607015a05348e2362b6494b0025090ccc48cc01198f2a0e912a2708a27940a9524f07aa4601026189d2048317b1e90a0a12142228e0d0962c0006f130f27124a8a06e71604619ad0086f34a31001cb73809011807220c011071be45518f29424002a2948df0281ca6be0102a456b16c01c89 0x5c29092b03df232da111dcc01452315204912b52060540a949064009e77b02d02c2b49c0900ded13ca601c6f508c15a8e0042240016e8a4ec48d0e90d8901c0e9382a11540010b04192412d2989c6c73e008a9e4738aa0252744620002256388769a0e1248a0894a18dc502185599cc01e471b02801c900b4520252a49c4f009d264620039ee110c6014616c8230c5645b125020682a1306c4c5629920446a829ed2380a5396248d4f74252308ce2a4320a4690b809009eb588eb040e41b1803a925705849440862d6203e0f1c22320a2a21d83248311498e00ce90b8e30298d2450901d72799ea009708197228d27014cb014b1948ed338288b07203e0d720280380b28d466bdaf0204c8c0ad796325149060cad0310333071028e14100343de07a62379a05104800306f0324401a0953dac68a25430ef005296a56702402)) (joinBits 5 1024 (joinBits 5 512 0x4c4440154c205e610230499c924528399d1014a188a2d89147919a50144e8000102c6d8c9069296a204ea488b01a1290344d4a14620c0e020298c5a172ca40246379a4302d440b02204a30034ae044ec849845b491110f002cb1720287388430905040ca419a7804448198a8c96122c4360d64915a812531320e203a2b0ae210416002882441092b14c528221c1a4021a652d8411a415ac5029542584ef01a110a40902026024b000c2730d8901592232267262803d6e015023b2404a8924bcd00485042482131126340e7398b1c88e58821120220a98b3202d0458621525044a618c8e898f03c04558c7088c2903c0f7082a701e52a1a629467040f100c275a645004918be31025ad3c906040c67c1af31571739b101cca230f14bc4c04a2c000002922b8b43172e10441e7594e0119b14b1a07354b1a50801c417a42402950 0x9342f00a408248103e0a1a4f2048eb6c42101de76214c184ef0482d02d6d13227200a86288c02d0318c0c61d870b9c18012038428644e6784eb145e82bd4300a421404a0446508d721ad896b5e2215510c92a02daf530ae6a5261a1cc1b00489823048455a4e8022491b82403a2a0918f038ea3b1445154431d11000113010d9316788cee000831000a7ae06149422b96071d6a2096411e4b38a48524e20211079dcd0282b21c296314c199cc61950108ea010a952472304ad249d07a5308094d049321a884028eb638f002da85c10e04000340cd19d09911cb04a43524e36a5214bc520314d4ae064b96c0118c2ac2b89ca239e2e0a56f3412809546011c98a18b00c6528de05c96761144580f230d0702c2f84981428e36348d6a2218850301e2d8452700e4221c680254f4c9f203e400a9e0880084b9c0034ca241680b209) (joinBits 5 512 0x53002c2b3154803508821044a9a8710666c12339112000e7895cb1904f938a73461149468020301a8ed00d2921872008c033e0801d07711e12b62c49c450488c418697ba4c5092f00cb168dcf7ba4f101a23454a609a01492020ded6b8272408a025008416c029a182c695418e4220a038110a8c6018c27b8ee482007ac72295a0139e004811338ee038311aa450456f34564020e21444b30dcb2c5e6044a56c4cf6054e1ae31000888c1506405240d4d621818bd03424cf0008d1b4a58ade900a30532250446b615c64b2226804c8a2406a9cc03cab0a8ea50221909842c50342446041494b588009047a506004e0281e70482b7906188a2e68147039600bc28884f071ca80314d3212208cee78606144f1745cc12e2c69c076b1ee52a03004b129d70024cf7b8b149c464a0c98b1695c8a802d887208389d128c8e2205ef 0x58c4802ccb6b84b2c58e84946008832a611608a73a8cc3ac428816202dc24b4e9430432850b00d2b920f001209845aa53c201c96928a2069d66029e0425254346130c88109cc23dae000f25200803d2a881ea0098c301420096b7406489da55c511028236840f68d12395e701c4e3b483291ef6acc6149ad324c818d22538817040f3c0c1005c329daf0084a891af6b8ca63631749281b1e600465725c55b20060580140a5889840319239ced028d14c0c20106c5c6020002f090aa7ac6a59a0002d0d93d295a17263d05041104994f7362972c83244d233d6664962120001212c1c88c0010948d8c0193080ccd69902818e9246083c100010837c1ca80d08801401a8725c0c60224920dcd03651810c203e4d321a90110c38cc21310749c8602580041604ad511062e0382458d6472591394e70454819ce4204873498702629)))) (joinBits 5 4096 (joinBits 5 2048 (joinBits 5 1024 (joinBits 5 512 0x90c507bdc4529081118f0c566024c6701b003d4161526035cc4010800c525acc96918f335ea000c37206114a05331c300dc0081c3789eb821005a2224358881227131a67b1403a04b00925349ac01829181258b6476122a540a35206701d018460311ce03a4014a985502230058369a220380a645a801e2980108048ab205ac024e03a00c028a43486d18a49048e203450721ed1b92020d416bda1128b0799c7516285853093ced01d4b4b98d014e02a44d0b5850ae443b08090867029c039d267c2003c88359583342400462011a4c0242e921f100546499c10486b7b5640b4ab909ee0014e8a0e00196b5382204872045c11b151090e593c252c44490a2a8142a89cc95c451026522a845012113248a39632205ee4a84a59180009f1501a9120c65914813d3251cc5014836962a014490b4ea014af7052a0052c78dc150e40 0x7aa4f8301111cca3b4ee3b631001eb88e05036468054629c8373508635c3218a90352680d004046e815e40498552a4e014925bc320310561092021cd3964c00ccb391ce0924a0adc00396f1a1e4940a30b991032306402e39c826a480940715b0e9491a45c94d4c22e6c8ef03de621c6702e20606101422c881c55160808c8b028725c93029c0f6a8ce718d2424c201466314600264d69946022438c8c7011e04b0f28116a5148c0390f022293290150a03015e02462f3964c50605438f2541aa1c9428b08f1a4ad1c40e031a709243048e7521c93a0290890c1164372a2c03c6359a410bd260a96e709ac0920f034a930450010aa09cc80064c831ea00952820e7541eb3862903dae8a9ea439911958202509305a3235858bc721b9428254d040684a92280507019cd00cc4680e102910830a44c9a330c2e78d6893d4f01a24) (joinBits 5 512 0x1d6a0188a20c4e29da24b8f20212b48c281316e6256a008007250a48945919a80122411d087b0a73858432548128a1024681c525034e66a1207b24f40d0a494288a62f011a5195ec684eb24a034259144971010e14b1e0021a74c8e9025a25b80a03ca08ba25318ef008a3038025ac206204c4b4ec02c61424683b925534503b06013da2380d2281c63b12d93962016115a5850112873932491661a58a010cd60451025461352e28c46280e43b0526248e0198a190ef0095162c4f01db26042f0252a53d4d3855253e47016299020b538317ad6a00cc4184e880400639af4a4cc200e20015254a2c68daa80dae021d17be04028207824804506830b15c8e95ba09041e9591e393067490ab64110934c201cea6049203d6f72d460062a625c403e2059d2b2c96e3998202d66685485488a1142901926189a368480185513c1d1 0x5218d49ca064860021614c0903a20a725497448b6adc10146c382230160568d6403d825348703d605b0ed2bcc9138a203d405408e68849598c2014eb5b1e088e0d13c8e2820149cce5b9a151e4181c6a8a00b02e005810a005090b4c8816223ba2b93db252c90020b27c812695e928828930c08056003db02256601d04584b004000645880244d7c9af3c08129c41049a24088b185a63144f005c07a5013ac01011240a9520ad8021585410c759421215c2032204b1ed0302083cb1531e84bd668860c19cee0218100dea9310612c4e21620509a6009e52021002a4a2b1e3039e1925ab009289161193a001c5ad01a5101e4b3b9a98894401a469092b0a9e11ac074bd2658d651bc8f18d8b011a60c0c900e4588d810144c834b273c661c48c1c1402c84c01a27428035b82473d201a246098cb036435b58603e059396e01191)) (joinBits 5 1024 (joinBits 5 512 0x69c4a899072864110c925c8831ae3072a5103a2571980024f029a2400c906b0c90c1c309da551a4a239a40212b59a11029a918a2a8b86b32c41021a81ad72049273460301a286b96f0344149c63728288194700246828b25c4ed039ee0014334911808c612165915b1401c79408c60007710aa53e24016042a15103a2659ce38a8e00aa49009726b56c0014119cce8c0d083d6e145ee890c0019ad295e00142b449d002d0d11566048e71190b844292b9a602c448b88c23d832aa47030e9836518450a639ec480408bd8f321b08812e6b94640980028202c2230162f305421888a5be083b2228c64b0210431885105110418e7318a21a4903c84421ad035ef8342204a5272a1201dc94a1d11b04c240af019cf0bd821c502614cd038711c4928120109926249c0919468bd505b0ce48c85434310290d3402f040825b4aa54903 0x88a0000f07ace7038c30c64d02cf078c6f5498f33cb0038f22a8300952c92d8102e0b848ed01ccd210b27162f335f17a848545833c22b4a14b03a054c5eb04405125f07980c29102081255c82201c500a810414c06458651c691802102572090a70244e0a560020a83854301129830714a9cb91a0a014ef1aca821083415e003e4062222730cb039059010b1c9ab118e411c2c1c024519cc018a87864e001c46a58e425f20ad92330e988d4d0396a0095171860309e15b4ae0a42200e2722a40014a3289d2041af5a4080352d5a5aa649a0338a700c06401a31c4310498604630314618c0e892ce74b089029a273a262c1309244e51e500482e7004201a2f8351153207591e0118ea0286e049a07acb03a5663102f12e2573232012450ca0300626509c9009060add203c081812d2c1070a5a5010a14a9878ae457080203989) (joinBits 5 512 0x43d840156a5498342a4229889831e1885410086082464780401a8c3446094b96c0014b721c10144e5c9a001405109e00396029c091ade204942018026b1ce38c282a0c0030ec6284b6a4e7208814ae0682188211ca4388e3a0118a91103c92290a001101024ae725702258e630a9181040085173024790ea942294c4a952d6e030a8914c1039e401a10009813400d010e17850640d6308d2a028e2691b01ac22328af0188d6c1b048a0d1b4ce498041b0071a00f0accd8262a3a2010458c135d102871684313c804090a3100c5825aa010423b4012a9f27adb018c41829af03c913894a01e4563d0f03dad0c5ca040d13846f5a8c38080701a490c2003244d148e501851598044a88330a2b2c90c2b9c6841d27b542799a25224703e4b79622025c5241e14900273d8468a467aa440212b5488b31c028c04f52209685310056a 0x5206d8a0af934ca02db09188a481a2135f11bcc6890c15862c4a83058cca71e4b0462c4160502d42801113b4ac3986f484602442204942038ea0a12029d01031057842900c80894250462b7ad3202a4a0204a015c2819892c4cc2be02049400a48b6c90460d40034c100a0f33d110b8106806712a4010c9150d707a41183d6b00241629210312b384041b6277a8ed314c83a02d00da979c00402435b4ab334225c81100d7279dd2049cd6a8290320e1a8c400c609360e895d14a5ec0092a2c4ca29ca98c4800054d6843039a0a30910180a032d4740daa6ae4e3252944501020f223c2f0024241c102bdb058cab1182d10a4100c6d6adab6420c208e94214a52d2e03c91444ce046420ad52022031b0b200dea72d4f5a0058c163048e57a9e5326443b4c5004014aa4244168828eb91143818a7300e07a62c22cce53021001cd))) (joinBits 5 2048 (joinBits 5 1024 (joinBits 5 512 0x92ce31b9e32100301d6b3c8290312d5b1720312a699f103490880ea5014420e29026220b4e41bc6d4a9310312214963508802948d734c48404459ced4908b61dab8c4f204926938080298a0ad24382526454e8be0f3804f00c8b8a9cb43543088444816484a31039704ba240356193c400122f100a30450d232224800e02503010a04322490a041a4e00262b88e2f480427112770dac69e2c5260b53dc6699b03282c008283a94e0014583084600eb9348061567598ee020cf18d695b0a5618c84108039ce1011ec54463049b180e32048606016901d8978030501c74280a0402d348826acc341071028ce20927591b13c41161e0582d117ae235046f902500114d021e813c6a036528c828111e342de73a8072896402e44900057a9820ae0c2aa20082110440e7c422018287b54803a485ae060218c246435c8e61158e045e1 0x2456e0a0624846e00545835e00416d729247261211c8341a4590deb00a2e88d8710a037360d5b6523a4d1009a89100f0122f2290000e0e909ca00c2b00dee69c8968d820120f41986330660010b03cae7a5622b4c6348a07020f02a0822446595c26be2032a1100d113221100c262492101563400e860e22518a7045a83286321d2241604405613b9a7040ea8a96003246490c6002285a9030240461180894c00b09103d433860d4a043380f0014e5809ac34a046c1ee489129242a885e01bd2b8a4aa1184d048a910ce8030e6025a32422053560649037c9870248e519c20a800124b13b9eb40da0040c00244b0344448e070052220d6700849545c668802610a900606518473bcb07b1a400d27880b22b481311cb12e413b02c001644c9cf33222039a4045a2209e002c84280a40408c5a07103e0f7002204140545a071d2c) (joinBits 5 512 0x7a84a7ad2e30cce000ae61c47930843198201ce01c8ec1296e520e03c8a903c098340112022598cf5b462014317ca42049e06b04f4a8a06bc10291e61492f020014058f4c1522314491d2b495e50004c3ba120448e1b8ac039e48210804a0319d8b6446c51dc301870390666be0573461005a66c8c6920ce345f27800140d2b32ca841947101aa4c0af014068b2520420070d65844cc4b8a553005428c404245124614ba004880c60d2e748810398382e2501e32724a103c68948e20040760e238908a5c030031e53bdaf300894a1e5000807042f2318e89564015ec83e062a4a703960745625064100c8103d2e00020025447b64511d64514514112902cca100e071c6f338279424c13cc1004ee400a20024051007028842a16101427085ef5b4409380601403429a70840b5ac870492a821cb5198f4ba2b08de6430eb4a983 0x4a8eb0380d7344e53248885f263c4448209044cb1804300d8949a5202ccc394640406f4c24c916308b84501d2d73da009e216ae020112193a314b6316b583021ea4be09012001b5a4834ef405a8005e9891ae01c401b06573cce115ae894320218b0400809d8e7182e445f18258f6844202989015110344d330e20022723d67041c0501f234910705c2016080a64e3bc284342600e4c72cc131cd24494b64a297a0273b82c94530288c10b9a10024b480450162623c058b172091e24a96b2a64403a2821cae08c4b08a094b8a72b1c60346d4b1f000d431256e00126480b201d67415329348182800011a26b8ab138ec834910444b730824a5cd31466242414980b4c5ed0a841785096ba32045820acb100da192d503c1681ad2482600590f0019095a5324a5805b4106bd20521e6025860b54801d2c145a9004628acee04a0c)) (joinBits 5 1024 (joinBits 5 512 0x6254642c467b2489210c2a4201296e39a100390b4458b031a922087894e4880d24a8ca49228049e402e02520ad22625410c079151038292216a0222f8b121018ec186280102851840831a628d4d0216354961191cd20df100dc092164691415996179c5269d2852ce6214e3385686946a0250b23d6c039a6004a932a284a1a94804013409011ec4302d5a4724c8ca00c2e22d650412158e2e01c84131ec039e338ce004a306385149d6700561031e20116790e297a03203c0c28c681a1f072da80ca4f0a1723b24a0ca41431905bcac03d83598d0018500008f62cab035e4329871ad460288a7b0a082d0d129c93acc2285c701c8348d280144f908a8008800860e020118bc69544a33a46c0150972ce7434060c1ad03c725a2023a9c36bc64648205a8926c9ee680e52a8871a96c00d918c44d0308170620715310288a525b2 0x54a0e02224434a7014632216c325470394802ccc8208d22567504200205288d1151e4f5460b70651039912b9ae2a146249ab1a1a9041853c54b0048b3984d948aa41c8929ca95be0f00009881eb0c16b0adaf881874bc7100e4151189002260340c02d8d2c60c010507408823ca403d500108434185339e1484840216d190e8311ce719ad1bde439de4518ee43c0f23ccc2c1e2024266057002c9258d060bc6002dc6924e049584005a08804422c4d004c7310ec90def02950330c801928791af039cd0320f048e022d0c1bd2d7818d019c07ae2d48172001d0015c4520514b6305822c40c0b68847519b2521b191ce17818103144689ed00ce90b4843c00d684021b0676bc0b0442301924601650b5860482e63a4c045050292e0064733609035a06951202161401c09124e62ce7035d059823315300111202a435c0a333c0b) (joinBits 5 512 0x345a530c0a8ba40638c48bc48045710960d901e893cd23c8641b06d01d078a1e7035649344c00dea2006f038cd7b40753180920a100db0400416c0708342903c2992823290850a4e392824415ec6b131725694952a8bd650122b40025048ec7a1eb70c71804c042de2001e50300691d6a791a5011043b1827c88b001ce31cef042482b20002d506ae4001945921c82c42d129ea03cc79108878d4773ca302cb20b0a57a0e7898c932c4f595707a54a034240100c7851103226598cf01ccb7a2403008d400f209e4e8b86601088304ee09c07398c9120c55b8d2031af189ac01a11188c60124a8898104863329a501842025a400d2b600c73012091dcf0253092d008a4ac7bdcb0b8d09314f3896d1350078e321a8e604a424280f024817b18f209a020d11004326bc69025050ac107823268443010065b5e600020600d103e26 0x32620005850360b511a4494ed520057c16b5146b5880c185c58a872030d034804031807a06423e024b5d11ba0f10ce7014444c5ea114072042c3bc2c599e6032055a5e1022420a192034af8b40800de329069321214956503c830a52c13c3028de50244713cee330a6118044a18a3052673e286357228104519c2049cd8416d01a49614e0801a25c1425046a33e0e0202d645c2521d260a0172a0d74a1203c031058a045502a03203827244230100c1064b5a5827c86d0112738086916050a5c7035ce3264228dc35314028431500a9685691a49138e223a64b0182928e430048d6adcb7a98a635a57890c110920450043a0b7316a3b44d08142240cd0102c78db10192852dea00c8481d82035c1619468850b13842035c19146678d476a22a00e00920e360507445a762d4103e284210520dc7241230982f008024810500045)))))) (joinBits 5 16384 (joinBits 5 8192 (joinBits 5 4096 (joinBits 5 2048 (joinBits 5 1024 (joinBits 5 512 0x9ca7009e2329840446c7b50a02d90684e30096d01d6b08501739e500628505e57b9876a240040027480a5bcca0adc7810403a5318ac70021053ca30025e300a09330470080c73c0e518e08896d51a524840803e03924475012d6ba329450d68624001a4519680410d01e230197043811044c6090849464c90d44009cf7b10c3090d698ac02e2c0bd00101e2180e678de91048d895a45b21021d037c611009a663d8b00dc952a4e39d238ba0a640ef629e6009e209e0b20c221ca11849e849c2301422941e002148439a1048724a84d0390094610080d16b0710016e53425414b02a5050282d7b1476be0149caa3a64329940610ad6396e849805b9af015a56b1e3019a31046d2c48078526625f138883030a92c50a4950e494b10441059de600c4d5254a0154e52609000ac3c14c024c883d4830c2c79cea02e2e1be4a88a10 0x1c88a02cc958da701220198672856d1c24584866690a100d4f51db104046794124a90f8904b00d24380c2020122c0a700060024c000c083008d83410115ac0416503df063d23705ec010f03a1c8424005856351928799872012a2a1319284a0c09203d863b822040cc3ba2b900cf611a42856f681a201c6e405b241ca06b8f17a9203018d03ca16b490018518a24902163721ab035cd8022c844f2685a003ca0885a5498b21152a048a7200ed381c84c9c883cb26962373444501ea21c4b7c0d1029002a44c00d320090a635ca435a4326401b488044718adf030d6343920725c532c30005a74314201440128700220d80d30029a088e2a39e09021e0040486288310072411e903622590654b506630c3205a80ac87590200022b70c0a0c0c202c244a040001cb62e12732021a0712046003986024871a220325ae4bdf04a46d) (joinBits 5 512 0xad6e0412b941e67c4e80a60304907819ab4b100600d0538c718e244a471835650000443c8b039085a64f020063004c50ce06154a1c8b019d4603e508c5eb238625980a288003b031014290214102006549aa041682b1d1021c740566908316154a02e4d3122e640268a90500e232988c920af2b584681e48a20e6346c63c0791ca84086c02c2c44084049675256d920ce4053110c6c085c6010b0115a81c4e550a4289043844af042272480c039ec198f1029c73a5ed02dc56880e0bc8d295d0045cd115a14b9ab63942011a231cec20970785ec2b5618342d2990d014e68948408129039c24bc12004a1521e970d918c06d0094762c2703dd21c140016522be470002f7356500849685720002f5c4e1008e71a9e201c043a4716c4686bdc800a00120e71958c43cef0102d130aa0014c54484294022a8ef749c11bc0a3c5f1 0x148212dc9049ec22986945ef038e013d8501ce77c863019ab6ace3021a42a242339a1635c801400535e27bd6213167039e062020724216a1618206c3c844344a1681205356f21588019e37a0c6030917a0901ba2f718f14a5ef39d2b00de95996788d2b20c4a419cb302420188d4b2490440c23cf2045042250b0061029504785403a222021904244f43ce083cac01c0a1a14850832881471082e441c8125a751cc31aa4e88cc400c09198e70350b935cb23c4b2c5e18c9af78d050346a321201840251a0a906204a2280306a1856f02d0c1c60a01a007b0260098c935f1044b05814b010af2bd2d549084284f0380c31d0f93027021116c5625422d8c1a4329309452832852002015346f035032052689c2f124e960171580880104c5881169c8c7994d2b22111583020ee510ea020a9839ee029813202500d206200443a44)) (joinBits 5 1024 (joinBits 5 512 0x8c0ec62c2e420910ace5540a00160f1058c0112e59e2c4004168c213be43834c7004e06092272866949920a0cf6224102dc07c5a900df18863101c4680cc803430709af83c920890e0265211245541816b40202d671c0044b2224a908708c19242b544eb339201c0a54b94a0402840de0024697152d3b86681dca621838c90d005f2939e06c4494c44f338511ca0a04021640f0011826a4c303c2a115b1034cc489c67c432645a6008102b8a0598aa8ae0904a0a220f22184e7a50a32a4f28812691c78192f525a06bce7001a0390220456d4382f10d673ca0b1014f5952e01030021491bcaf645668994b530a90414889592014ad22521028650ac6304a2633460219ea029e700e106998d7b12f43450028ed13824348400100200c2592d720c16c58c8a490681950f0384473028021678c5e0716043a4a2280a8128c903c92 0x52c840396d7380f631e7885480018830904325e84898a028e480a4931da7230b07b50443a2f38928090ef3354714160021e941d4d0264c7c9248256100def28a5103d63038d10188d5a6115a1d12406e4c52901d278388c002083b9870342e2940e03605821866a08f1802300e117bcf07900469cc5019717462d8c4e15c8233ace02b24743d70891411aa2338809021412b8c903dc52c0e32adc46407068d201180d035a92c96178505791ae8ad41404aa00e4063943001497290400e101424800e0671d0148dc1335610386428da44c94c28def0124d822419112330867841a78a8d02a4618218f190e2224820198f30c320408d0ae02814c8411c169c42626200450b6a80b201697bce192e2f3acc40410911c5000c2b889e2020e48962502c20228a08802753910041e9192295400519a2201a312306a13cd26853178125) (joinBits 5 512 0x490c344642408e802e11291c03902f7c1832824b2a0ae02e4c88da6035882b58d049622862701c2b2010f2b1f051a4d0488023e420b1282ac2b024452a1728c00c330ad424a283dec9290d88648821424281203d0c005a0008475150a0980c80c4e1c15118de1038127be2c0b643431201aa006ae4801a2e54111021c94488a015a06010102de01c02e70da064a430245180cec52e47380f203e0222a23321482988d03523634f2698642a1c26b02d10c0202548915ca03e48831725c1c62256231d471310c01c8811c4a80d7153c4d884a0044660092473de101e2d21d0a00a4738a4e01d307ae0f615860806100548281aa38d6f100520388f305672060604a486914d3bdea2c52b59a2889db1111a701c6a814900084f29d2a3a9808c071889601ad7103d0c3442158ca40b108928021a8ee028cf6a1af0264b1b96900d68 0x214256060a43506391ad731a7925c24c2080920d83dc702ca31b8d101ce2718850b44b285424a8c5409510316d819425ad843bd8a4c9e689206015261886a02a288340e0044e23110024ae2c9867998d6a084019c56a1c582cae7449203d425adc059d6c0c585325ab290467c04a3a4e48050b63dab015c9701ab0010c8c5681aa0020a0e911f211d270304289c2e1064a1484a8492a31d4004008104ae0440f3c5ad0108462d690256e891e66220d69c4a032322398e1c50d8a8c40056633c89028688a0630c9a80a8ae0a8470c08009a502482b0024e29a4501822235035082a2a80381da86c9e2031498c552684c30c8123a0c8391700160c681320146c4ba4d0064c81541019e869164539cd02052009e411e406310634402018cb7bd5183c2a429219194f048ee7b8ce80e097b54b19522036091188200cc4595e5234e5))) (joinBits 5 2048 (joinBits 5 1024 (joinBits 5 512 0x1105101472134f1004853a52b041e3145865bd29494c603645598605488d038020252d6c9a0412116408403d2b79dea1358e9240343949635b2020af585ce039c42ae4950cc3080e571cae1090902dc7048f243e0050c9180d27544f102c6d7a5b003610626510204344868000af441ec225ae788f2001c61b1a0285922c08d0102069c8e5156632e208c049509c633c0d9154c41d4a4888802209938e6011322a1d06bdcb5ae2084905099230292a08e037a4515a56939de41bdd200c4981e2600cea94645014e35c046000e25a94a245a03b8700108f50cab520cb38043039cf8060311204244817264e5b629639e3301662208a7098e02de72b86c034094c4125b8e261921449ed5c9c903dcc1c4053190128230719a154430001a44254e030602095200240948d0038e90c607024cb8a0b00418a939c64bc6863a0401168 0x1162c044f2729ac514119446c6996e71a290340660890781c094089080815c12a01a2a92149048894a44a04909410a103da08288e6090342d4d00cca0c6065846604a3103828638057b2238a5a4499c268e4a6a4203b60e3982d1454f00d2581127014e848c66035043b8c47a44550deb00dc08917020dad5ad2973e4138dc20492b7999101823834090442a2b9920498d81c27529c493e3000cc941e0271c8f144090016e3a120086487060d79cac808918256b235b07800e545c501cec3ad8100a276086970181809c46222c60c6203d309110a82d6b4a46f58db2848b1019a38948800182434ce03cee0a601006067a8328910028123040302495220849334e40454a79581398c309150515487a912011073c9e42044f43072034ad5444e0316c2ba04695c909df18090751d9202de72420a73ca09202a4290f3898903d86) (joinBits 5 512 0x1caa38da01b62a04588329430c54f14a2d6b592509d06057189d8d03d4430a2f0308e9164301c411304292d229018c18c8009927032054908a1404853da541cca4a98a016042900f0424b58d4503406609c403c2c2c6326262042c88008506b0e64b84a70d8f0092a1180829847405067c251826477ba5201622690c6841e303d0e8b14803d08880e83248063e4e4a22580d800316d5360f8880069d30439095a426049c32b2010149079d27000640a231048044b9e972503585c9021708042038a003c5a7021a6130a7084c8025401a8a008c821310938de0119098c0200484e1a9e001ce43a5e1241a2324b27256c7b9c9030eb41ccd21c6a5984a309110842e01d86042310106d88ccf021d261128025492b54861dad2ac610182f109cf92ccb8b10e041c46bd68609472496b538a69302d230907400c8394b4c80b03c6a 0x3000540a2b9120c0086180131011c44a982001ed5ac45028862ac507240302003009cc849123a222291c20356682892934b05016353def38c2e01a0941dee7306d1ad4a0190a289c700cb1204c27824033d460396a5c8c50284111ce1225094b5860ae2e521ec01ca92164801109890e7016520bc49042011a9272a0c95b0a9009603854322d271954304000699906aa03285d03b9e81c22a20d2180a3112e480446601ce80861100a47626328b865120e743d0a928470480a0ad866206b23442208680bc4e02140285ca0202f91d86044a073809014458b9d001e517100b049917c0274c42720166014af4c2125a0cd73e204bc916810a28d0d54080439af13cf0025673462800441685ac8912f41cab7c5cf12dc7041e4480c20940b329294a8e0680850389031132030cb63d4a02c285bc2e0360d2004d341af725710116d)) (joinBits 5 1024 (joinBits 5 512 0x3248c93a433b47203067944a1031c871cad3108f33e0409cd26198a0200f41180198cf7818b7350551043028514b4860490a291e600c50109e303a0b286513b4610298e00ccf59cf0125ac81d4a0142e0a181234621282a2ae094905258d2b900af7c9a122dd10284c1c80a028eb098ef33d6c330f020d2663e290390590c05696108a0e39208e1b90701a4273087040cc6bcc2038ee5342400468044088a84e5207202cea93d4c8890a6a065020c67c8a93a4a619d0e09ca02a06b544c019ca68a2324156302da26008e00a07819b08c4c04865243065329a200e484c806829cf838102856858144040ab38552045a53380503e22895e5045a80894a324cf03863031c5602294420262112041e10a511436220a8cb4b926588e891da73aca78052759dea0044d835ca01c101ca07919e43110a91de3224a401ce02940928cf1 0x88d296062f0c88d0020b9288f3016564448011ec685e714a50929b17b41078e2843202631f1042310b461032114022903cc589a0a3900320cc0098ce51423018c56490a430e6534a70108051d840298e82806029d1395a0048247c10201a3219126249c068de0000042412e62c811a4030492430d8c69c600a9465a0f0435f1709e75416e2b5e811dec0018f699d2019e9115ed348a2539c752871019c402869949ec68dee611623ca2e20540025ca4b8c30406e549e90240000d23008838282f4a84252186046129447169a091b00201e20010b239588241a831dc8124ed3196059ce931ca179e0c0024262c43030af29224444433ba516880371d230188683191544526aa0e0216538da702ccb0282b0484e8320a0090b6c04a04983840a04804079d4403d6b93582829d06894d019cf61623426096aa4d2814b1156b39e43) (joinBits 5 512 0x2392e01a12015b2149800b64a895e871d2702e490c1c10185043647004318984a014a520581194267c203025ca218e26c08701a480086a93a01121a670d0e93dce59d073a4893bdc3534264b0300064f484870116430ded4a4c98843271d4d04a070100c22c2532d882c8e7805406c046024843458e025122142b0419169412038802020e5c5ed32d6201c23205e149d4e90ca000065799c541dcd28e321b1a9740ca692230b810835015c1c00446750a2c0490c1ac6b3902f19d2a609a0294e6024e51c867301f27b5ef525e10b9a7042056ca0a01e265ad8f020c8894b003d444a1c680e4a041280388d830c652a28818a20182d93de50280e63a4a539c1840ef115c47846470091425c8011c74b921049921258d180c4684a0080f29104b0046861cd01316e139cb3814101e2c0192b635f2019ed3350b00cc393d4e02626 0x3c4867b9af8295061a0c1184211a4e1110a049c03102500dc05348249e0340de56c8af0b5e0002277952a63826499cc68de071a51028864390500ca881a060102f04105010a32062148e4c29d870100181402629263484803cee4bcc16b5250422b33dd10812621503618e12c1d053c4504571124820452240ce4781405a2048c840525220457032ce301c6c5881023dc6214ca036233060302d605318001d0a8c245030ee435ec61d661982d002093210d80987940ce035ab590711c4e2125a5811c964a270b04a12cf20990d8800002e2a638ae00e09784e1591013c132829b010d60034c45bdb06401121126149c702a4d035f0210ac04528900af008e2690eb00485539805344b024ef04560021506b24e1990e02620291321464c541c21b0e08b4ac4c828632263110f7ca4201daf0b5c8024061a60154920610a701050)))) (joinBits 5 4096 (joinBits 5 2048 (joinBits 5 1024 (joinBits 5 512 0x1994f030c8641b1042228480e4ba31188e101ca781cad439c229ca900d92580428c61169c407092259e0b8122c42e044c0e74ac8700a46106470148a5c0e02bca982547130ae104b200d2a6a80480d6e6c5516a80820829045ab7b40200e491906d01851898a7024cf6060621981900a003d6d091a15a8a70c9ca021d10424f5a50573c518488c505c211db142c5090d67830e802c492a40d000526a0eb884aa7016d914652904203c086a9cb6a5e8749e530c8173910015097b62501d0814630035ce7852002de2408c920e4e490cb028c02c240905a149232040e890644638b21b985248447a6205bc033a88070c0d6b92802962240ce01e48504082158121a326158c2b1ee02dec385c338de84265160e2f92e5100dc55b5ce00d0960a1101240001b1000314a0e368da7218e2048319218180c4d33c0a001ab5254c015c2 0x69c478318f88c0a4316391170034e692de4489e34819140a0a7b52e0296823d710204f6b00104a30921a100a31100265302061ca0019a5101ef1b5064a821010868b5b252caa3b9457ae4542ca9025cf2c1061c4512854c0390c6490001dad41dca6b8cb8942f4011172001004eb92cef8bd2758d0c238822c22c0308e2b064039a3315e00190982dc600c0e79e425a0a4325f20352c6a206215f02c1cd005403a02022030638ab94a2c011261463293408344e379204019c239630010443996204406895f1608c379d64005af1c14d62447704c890082828cc0202730c8d008a4319c2008252aa220482f509c51842e4bd6503c4f28de93196c4b9e003db01ca2741deb2946e788a373c085a88a638043ac8719008005115b52d0288732d64880204a425401a394551031e04294d230a88c5893aa063b044039824398b01821) (joinBits 5 512 0x695010483064a4a2096022dad6014a3c1c2598e3024a313020239a604851849e1020ad80067845ce43d2d2c0ae82005014426b5607364f2c9616286842e50010e228e280012e810a303d2f1316d0462e5046b141a76a20500548929d02b542508a0001b120cd26bd636118b028e4336318a1106a88e4c1722ba4302089209c2022091406d530e31b0c56908b181ae044c4428e213c307a98148224798d003cc074186001c25ac2c04a21580a401e24629045912d49501015d12c8d019d23581cc02d4301c81118855b04c139ad790b258d666ba0a885f05aa0a00848711050498c33846785c0135f15350e4886e00c48641c38196c23dab098661800d0056f8358402d608940803a2419d4f021878a4f000a486ad4403446484d14c16c445e90456043a2e894cf185504806130a4049e453b9667194352122049c7820280220f 0x48dcf0487052480001ec2b641020847188502126581ed6352b4a9c2044cb1c16419a497be430388b3b0923a5b2839b1344e07198f3b08400d08284215a865031c3228810484f2b8c75940c2a641800a27480e00ced3252d68a0b6a8870b9ec88941044037914b028127a12803c2188c6d03e2e619258b24b631230386a9042f60c2e325e9030ae1a8e110c6440a402c452688ae69c472882d5c23102c51030c66813201963729ce81c8e005e0501e1319cc03c2e2c0e63a84184a435accd22cef048031a80c0404203629005c34a588048408c1cd5884739922011ef74904418ce38d23004e50c00c20427520e58b0e66a02c731f03b45061002225ed0450e61d0d0008e2a484819466b44d92c4f64809030c48a06a1b20763486400a9490670457133d450018f8c591035d18a0a6034623acac24480220c0001074096e7a9ed)) (joinBits 5 1024 (joinBits 5 512 0x69e4600c0e8a545029ed2342371e0753e2a315ab39de6002219090f011c938dcb1bc85211e0018e0481ee018c55a1c80162012212029a97260d8b90492d6003d8460e4c4350093a47021c4885cb105d07a5278860260c08841b031a286002b41db2041c70c16100052401c45a9a218525210ed781a0015063142678182631697b98070620028445b9e50150f1b92601508120a502a0f021c42052d119ed02deb4365059481204af035038ad2d91971191a51096c61a12040a9581259094b244440492a62daf009e7641b26c0256452579400498aa049a82b2445906019d448bd427b0cd014120860d0398e335ac009e23992f0396b8a1b09050b320e204929625031c9d29220202c8d12c0001c66839a44962b58131229a881883185a78a526040431c592001c33860e79d85700923a8701c5e7004a03953069552239a852a31 0x1a521040080484d4a08988a100012b4adcb6358c58cc5145ee5418d3889223d88118cf3a56703426035ec005717c022138006196a4882a8080402df0601d149c820a56b33985690b200967918e5004726ac70026471aa4c0224219c43600a95b10404a2018247225cd10805048c10c24a781ed9184d61007034d1331096398d29cef0286f03222299290462728ca652d6390489608a2228b2031b1224f08342c59e2e321e569a0701970791e10162f3216f044ed48c6e0200c1c47008c00894af02583689d08b6324c10e005ee288d17163290d2051ceb4c9c728931144111a1002a10f00886881e00412f39424230ef8997270cb07c445032445292c49e310c54e400ce326480148e411430022c03d0f0058b8246e024444422c130a91296b019806aa494104b831a5029b14a1657a84b128c443d0d30e0b70cca6444973983) (joinBits 5 512 0x1204019dae08d2128d71014ae02e288c884031e773dc8021c251d3200c2523c7009daf22941024717182b7984f700ae021204048e79dce335e8449700a8f08a170081d28c4ea08450004e159c04039e644165335028302b509e2304ad018ae22c314054743609590ee3a5ee005e580a2f010c78bdae0440e9086f039914c96312de039c5003dc541a2c0c02d2a608005898b421308e802ced62864636503898932d451850318c8d0450133da703a266061104410680ad635302ad83018a463c6f018847018d03044688c5035ce41a020020e09844016214b5870406030e262852c82a480450840cd08922721969020095a9cd70105884ce326522a4463256d1b20c8b09071845014504390a040e9189af3c8ee800c7401ee5a5830280e841c6449678a98a1c0288004a0189208a470360d69811000e49020c00cb21050e10d41 0x41841526400c1667c0cb698260056e5962203424918256496982a2288825914e600da75150b50432140816ba4c33cc2009ab61c100240a94801008d23004a014b2394c5294c4330000088b415ea3842510c0503d26340a05a60743dcc829323086219a4b59d618080b79607031f223231015e931ce028086304e084504211ce0352b5b1b18be42520cc2948f4b0e4021e352930000ed92cf203e123b50901a46430a053cee82c27021cf3b0ed8398d444ad0010002d0b540ee92200498c689029389ee6ac401a88a521f20446213e0b001214303133ded69508081d158a060209131548405ed2a149721243200c0145183a42020928a10701cf101da4040c28a1e57c60668a220022e48daa8164339008034e492a290a94b394ef2a16a8c9e3038678ac4c0c9c693c52042468b949004427b240945832c5c07bda1710a001888))) (joinBits 5 2048 (joinBits 5 1024 (joinBits 5 512 0x6c44602c6e400124184860cb20349248dea5120170830000517158f3a0802c0e361444315122142843db231588145c4025c680642019c32b04868c602c98512a20331e90298c43526815662192c8b22193469008c42a1510280a730ec019e91ac040392f61811381312c4b0021ec23dac444c11156003023920920b93210e2652560729e351d87440ec910044c5b20252c58512038c68b6400488c5346581c6b9008403c9114a4689d9001d6541d524b4c9038c98908300904290ec02a2063d520020b61189534601948f00e490ba0c2ac690bc0c038250a58c90c8d72cb11240432e04291e558d913244302e21048af3bc200214934867921cd22a3162a2a039c2024c72b84e1ae507be286c1c014931042418922e004f0814070360340c08019205c0c934041194ac01424710903bd462a12b044529444c7be0159c4743240 0x614b1844710424f049d2634406844c9116d2c5ef7886d00d3013dac03d284810b01e4923c91031d20b5291c8805040b00440714cd7ac6c5154703d811424a29e2f79522735e45c06010ce79148b1096b8a5a8010518b90f00a0b4b56a8c4c80b4878158c59cc2001b2291ea53046720505460359ce4001a63b4f1025c700545006208b4ce026204b8aa6019191e4602647785ee085b253c800384c8c1c88ae0483c6b39440446022b08a49d2d81c30094520352d2c8e30080b7154189cd18c5ac4b06e30d4a00190349c959ce85890573460004af04a263c4a201c2c0bc03045d0399800044b8088671dc28158f049606906969e209490e0484c491c05b507739c9344111c9040b02522c0162ca519449008e81a8f1039526196253e012b14c2b02010db20246f6a9238bcea0248679608400e1041601886e0018c48e2100171) (joinBits 5 512 0x8b98d1ace8834315c1117354a449024240b6a400791e6000cf799ac001ce615112b5a3649a86998d33a30048a37306382d492202f790ad72168010e24400300c229190e01d661c5690000e510ea2414b239240116c736226886129d51004010902453daf42c4730ce66bc811844e4912530920146100184f1bc0a011aa799056324020245715ed634ec029e37bdc96416278c408055011801044818240f0344f540810094d8196d00969721855016772008042105842d030897ad32040af40e4290dd204985805444448e8bde07858579205509a40218c1288f010e73194f444e2391ec2260c11dae005a56c52750c0c714631a4ed14060024ca62404008e870e32001a04052a01163302006ac0b9198a00d0b645e61ac4a09862004235418e820af6b5e62a5220142c2b8929353242d4f781c70020291e25035cb781b101c52 0x8b4d0048ca0bd8402d125896e029a9104a95a5cf4015102c2f1a4498bd6074446048c273069009ec02d05725b00a1e021d0b1bdf148c301a645001c369d6b029e77424920590899ec74446239300392f5a9aa731a15b0124183111dee024eb1902001d4c2ade00443120868028a309d651388a928ef021a7085d03c2272816f00ca08c140429c35c4e60a0b2598123164628d6d6b4a7645c4009ec1c96a03a26539a8125a4629a6834c9645c202c457958b239ed4408c431b08b10203da502e2c049a402e200220703567002020ca41088e04982f00e4e949d24a2128c0cc02410621634a9478460e7158c62c2f41630484034848f6acce03c0a480c500d87334c5798324086e789ef31a4e03823921017c1d250046248620c1ea02622914f102a446c16c045f17006402e2f20cd2680cd4ca4c039ed43151792026394a000c5)) (joinBits 5 1024 (joinBits 5 512 0x91a0800d2a6b550391b2925c0004e0584ce01de502d26585b0448680962209582035e8246080344809591020aa3c909034203b9ed2a12c788920452592a3073dce689ee041a9111670b629785238420e2a5d1628207c90a6108e08cd102865124c60383249d8823c4d11984711401a14f038248ca4c0bd6c58da95c9061850703041220e604547839e702daf63d0d02a4d78e4f434cc4386300c8d8258560141611670056d1ba065120a0b9457b521631830465014a207ca484c410018c24b4e602c6670e0e2a5325896d79cb18b624035a30bd41739c83304049d87291600212692d280158361d2100c8b4c82e03c92295ed2c1ec22003010ce389a513dc43c5a803810398a369a26482018a1cf29c4e44240098a7410265259103c0a71de603990395929253118d02534664a0a9009272a0211a0cc824c55ad261282a04048 0x2c214bc694a8eb0102161486805d149046224ea43c487c52a0858608cf16b9ad04567535ab014406998d6c5a009da8739203c0050012d5414f38de99314289d0669cad028835346503da15444d041270c4cb0318022984925a1241a1040c17c8cb01e48214aa01ce7594a739da18c4631c9005192083de3911a0545270296e021705112300205648cd441ac9304789d6648c8a0298e285c96b0e389c604056060a120450101e45002037bce10054732c0004a4940de22bc9183c4a00d8a50dc33ad0080084025604a9857be10348c9349a0686420442c79cb04a10560523048cc30542025e76292090e513c40133d517496f01490630d2612113b507030a453e4c03c2d2a4470424b049ae0416e20ce80346474024819052b22e0422153c70745078984903860428e4290f210a24426073adee508a37ac8e3046c3b8a10418c) (joinBits 5 512 0x43971091ec51c06021007956d029e922626035cc5922d03066139ab484e390882048ec281832ae496a1a00282a309292a88b514f253c2f3a9e73360b0ac847094f506500319120da304621439e8689e15a4c264a2a4ae4800144090c0214e568e25189421aa2a038b00c5e6029ca23d26000d0031a9040ef2b0472c86c098ab00a407c4c78282621631005675a84f8a067788c5949684c94a1c46a9458a634626b0c9039277918a02e418c821080e728443501821140c0282573dd21448c415e3828af68e4c024e0029eb03801935cf020206ad2102606098ae6996d70ca504527095470064c591e5001c21154372946488ce2b40e4bc2418da35818c4c9aa6290a039c75c54f0046c3a5a9224cf2c04584041314ae045cb581ac12161009ee71da068504034865046b0102b81a2f04949430cd0158991e479093293921021c0 0x83625341858b08504429921a004022400609406c19d2703d85190e5018441a5a0719277114f3b8a07407203cb23286e039460346a020487a644029a538e5050a266c2480340a099465944b511c8030444a80b7260d6bd858086e090a632a25908e59298283863035e5335c30448e9054888cac03ce0005836020304086648ce94190334633396591466019a35a400049e991508039ce138010442a82647125e893d5002dc9794a68c52d704a10050b439cd79d4f3c940408ae32da2341c620929730415ac7003c6220c67040a05100d64060609ec0b56340031041ea43520949305b14c030823a5e000463795010340c71070000ea30c260280c724c764248338e8015686424f691c86384a01d20729885c9cd1c941601ab4a64940ca96b029298e8685e802c04038f101549229d278ca06c04c1c1685b4e80448b7a52c04440))))) (joinBits 5 8192 (joinBits 5 4096 (joinBits 5 2048 (joinBits 5 1024 (joinBits 5 512 0x43c3181c0041823015525ad452990d83d6b03e2b426312946c7c9c183d290c44f40d8e33c6c6800551c6f034cb3c0ac0104c849cb50ca2341c6135b214401030b209d2b94a4019c4779a0c60ced0148d808b102d125096b03845735f0024c37216e124306c9900046d4817219caf89042048ee390893c1485144f94a2a209c3780688b4516b8ce5982002c6649951010e863d1042889745ce4446f3060d0302269ce0848ee339ed73108931c10215240a0f049ac82126025ce2b5a50246c899eb5bd4123a4a011e04498c3264f7ac70034a06ba48108e612caf51ce32b0a7739a58a54f085e0385a203a2f91c03030672298260e50145020406753cd0020a1412242820e929ef53645588aa0364660a4f042422460c0282f1b220048e22824a0acc083481015ac0354c095014be2902c65728ca031d03a8b0810cf425ed32d20 0x2a0d2009064c04f8a88a321e661d300a58d025e13464d005607a5d100c6c2b58f030ea091c423ca581cf2044ca196209102e69da4005e909c2c1354311a472c16a6b588105918c4ef53c4c24a2901d52305f0038308314548a44224a043588025ae030807290a000ab68d2923d0a2c9c20222650cce00d0f7924f0456e92c23000a05b9d07122b0b5ad02c222a8706b06c1c5eb0498438841104b030e4e735c01a206232307c06a329d28380703906938e0044861b40110045305614492e1180b011e4639878c0235c1e6688266a47200cf141561014ae1a88e0048602506011ea590014a98f48c31019ef49de05c628701010389042da008e12044466060b5843122a5219d683484b9160503c90538c0046236214a721a83b482508a462047024258150c48c2a1346a8498b7498304201411220014c42ca303cae3a13002cf0) (joinBits 5 512 0x48dec0424c0c90d42527119ae2bdc614029000494480e02dc5884e8284807a5c0185e749c20048097386e225903a841615001bc460348841910034ea30891019e6499a90462463ceb104aa1b08f0244d498a5538708386d0284a88dcd5b627498b1480e7746446ad2472c825206f698ac01d852346903cea7c4ac60ca44b22993c4069d2c044cf4804250d486bde560d2b4248400e237c9c40442829d240012f42c12011e10c8cf7316a940e2019323b98609caa148a402c6020024735a2631ab63004415b0299467116f8398b33d87048af7ba0c00a2c042514386e119c5729c55492a0200f48da23315160590504a14c0920448312584028cb81802041e17393202ca32994f420724c0ed02cec04a44235a081e21029096352e7b08f594528880083c27791ca43c122806d79c2302c8f8950c0404f63ce870c0c649eb094cc 0x141aa035e33186503cae7390b011722c82f00486635d1226248450c00c600a5b1145e41448009d52830c98b4907c5860846c73528029e71c54701dc45446a3954608c710910a51e2f00ceb88563089f27940a240ad28d510464b6b4c90446c0b80c021ef33d8a00a114205038ce08190c014ad448b23c12b748d00064d88c8961622321d00b5a08b1238b5cb5ad037046932470040611a82e015d0524a561c910b50309d52484a0030222a80d3c84a6258b1224c2a146019e66b52000c0379d2d0258782c000206572d4064949284c002d6050d0f71170329ec0390389648138056b1c419846604e93bc0a715eb6c4e0589c500c4b449c8035cc799f23308639c896c12d789ab039ce03cce700d01b4a14b1ec3a0c0044e300d0304022021b200a007aa010258d4b5b20a4263a6270248a1292b5a1ad33dca038d26a82414050)) (joinBits 5 1024 (joinBits 5 512 0x290420ada28248779c0d83c320100730dce1c5cf29a2d7b10c421c40192911642038ec481b1030a96a528034aa209528a20069807035e1091e6621e55a4430252d4314a8114f1c5831b432331650250394911000318ace002e25719f1008cc481a92400488420231f149922048ad72c0d94144094a75b8a42b98c03cc6924c0038e659a0d0092a00962010084c5e438d093a4440308a69dab9396148a4c0018b5c92c20d065b8ce3c40b2b64f69d725b10a514f289a03035910b1e6024b10292862e2f3404c70c4b7322f0102602d442aa4c800aa348843346b0346819649025d26a9710086c69160001e12b40c7994a6388103825398c772e2b0162e03a52649eb58d058bda552e200b80b145cb2154d534a041443031b22ba4e0288200832730e08a864740616002c0448318c6a4464623a518acc450c0201d025390f04651 0x8c9ed026033186b448a03042740852680278c60342086439443a1a7028c018648009e31c131791a83ad6a81440180c7034428b82093a4b249ea22c52194060000b14191031c0301c80486c49d9003cad70dc4311cc62d6d031407aca78a5605b08d025327b6310884a73a204c1c92113293caf5454b808114c56e025ef8ba2a00130432326a9a5215d1505b24918700d465bdef8482b0a82f90d2532d62028cd8360e040c188129049c24864e01c241910e680ce4098d01202141a27244d7400b004c39493229120021121148e7b403349b2529aa905692a82b009c394623045e15c8121321143caa481a10ad71010483c1290c5c87884b640608b9e80346a71480041898b4c8021ea4802b0490e32104130ae3a244014c173a487948159d4f028c000a44711c93b16873ced1c88628c928982128c312188303ccd0459201503) (joinBits 5 512 0x1216801a255b5060454441a11048702053101244045e46222613c2e0192248d6e108427c012001a55b5011ca0e82868820c08ca2770909836426015050e2d0258b5b81003c91532328b22a106265852788cc802a2008c6e928d2204c72c40b1b9a90152d3457100a22235ed049897c60d048e66a88282960035450182a429c04280310849045ab034666c2427b5487b4650bc4a70cc3585ea13ded80588030325322e02c0483d61535d2699e720c8e02523005af48d81498af60a0b530cd301cb025c07a0c8040c43a0ca0380b32824014807c9242a8631922b0350b386471b20b790c4028e8349f07a1a409d512a00021c04935037ac4833202485c00392b748020307108108930c82184a520e44010700de081e013061210da9598ae0218a044b2629090480253808025b1181e80080762c2340d4180dab00c060a8815c9cf 0x631e00248902e2301052541aa3c844791ef5c50463572008e541223095010c57182d6b2094e03ca6840e10024e00d6d01900115c8015af5a12e038401406600466729677c62c50ce201cce9244f3104e32d8b52c90730c338428296045b00363cae00d10031cf041c88b88349e29218ec18dca83e0a009d06262a3248a8c14979c0033e2f029e92bc2f019716802d014c211e0701469635687ba007192e0198244112500cf2a86b0292428c8952861348240062d0a9466bcab68dc55b1ca6ac66014060b62802c8d0459202c07145ae50c604244902a4489c238b64e08e017b46b014f000547189ac004e372c8c030f140a490312f3a52818528341c80390e79149420c0638eb0180208de488d7118903439c721a0c408c9691c868c1181a280104b91a27014045ac2260240519b2545897350c011019160d4a8a33900c181f0))) (joinBits 5 2048 (joinBits 5 1024 (joinBits 5 512 0x738a9015c82b8f12122c52d0e03ccc53d2f4bda4829d27380a28c8909c2051c903a8cf09ca2038d2298eb024634ad86314206c82891908929c702846735ee6a1a274a0c494646a1290108a0c9e301461888e303032912450200994246218727b18503cef3b82f014cf32800009e7705cc51421241ea7a14e538877088c6bc6d1a9ae8c4e0028cd04931008cf81df08ad514b1842b9a1204a0019631380d8b4cf6484719c012316700045628d103a08189e303640380a70053029581341ef3aa310186822cc390112580e500105438726161140440382471ad47890c90c24d2456460c0100ce212ded0292f8a8691162c74822200b171e41049c5384eb6a94c93c3158ca2801d200480300d0024830bd23030ce1014704972895713b8ce784c8039c04988b108ee104cc038300a0466b9a94ae2a70c2940e485c84c839090c5e9 0x316063856469a2d5ca5133212034ed0208400583518ce0461234646024c102c6e448ec1a86f04567480a26916062245040a0628a56ca297a96f29cd13361180e097401092c675b6270386b7be30025482a0a75108778d8131c0e638d104a446ba460ca405bcc47c42d0aa240118d3808402cee495060451059a0b0304a2194411e407ad9201a454c5ac73a097acaf0406e1b1c2121093ad508b13222d908adb169d90928611492001a0a394e10094753e2633d072a94c289040495102489720710c8cf78d22712205c62700a519412102d922a62301e406b0120420c5c4004bd04218e501a446a160082200ac12030e9431e1014e4015ec88ca35a4c0649cb7208a488f08104d034477995003d2632c82139c26c02e33161915a200531049d018e5212a08308a5314ee019c63b8ed025604aca20156b3454d001517aa29534b0) (joinBits 5 512 0x4802768ce01a1ef285f00c8f0044eb130810248a22ca22ac253ad8c800ed0452c00091304882400813c303b9264340e005c14b526021ad501b202824195f0008c88a9c7780ea28dd2026453c245530b28114303da61b4ef68e246c9f28ad2803d096c9ae2942870dc471a51049209208b034a22a0a0529623010f3396e2a5e00214a606402bc60198c65be29195ed0004790185046504b563040104340902241411c15c9ee6aa0902cec0a54d2ade23249001dab49a2569e324952941c5118e0e6282c61d064160d395cc00d8e3c8ad048a633e2b395048c5a06a94b088ed01ced58d631184f10e0118c262b4e302849381f1030855a25003083280cc049d248c2788d6f92511044a67c44f62c240c5f00024939627031064408d1356239d0e5ae303a46e7a08029d2600d50024430384f11ceb8898b4200534a276b5c900882 0x9452604072739aa5b8cf1188400d71711709190c62e4600ccf3904082c0a415428060722a4f204cf0094b789294b06401a4c7c8ee039e9544283bc450914931a0b048cd01ccc630a562db2498a3711ae444b2000d06c0c502e2419451004a8034d00006e684e52c40c4c0ee00c478a4440a9698c04101c0e831ef700d159d2f90c0038e022364f2b4c4708b2810c7015037a601038ca63d2e6c802910a35aa3252126046123a8f2731009098e08da36c96003c6808989029b1340a6035c75890904208591ad109a92480a01c001ad05499d209a3004a4c7c0c06b1e532543684903c181934c209403098c369103019c9481af03c838908f118001286d610e24a88b0064001e4c625e359d07224ca78c4f0182f648610256d838230384168def03480381c73ada441e0400d496b9aa61dc058461029e853863624f1044ce5900f)) (joinBits 5 1024 (joinBits 5 512 0x78cc9208cd244ae019c95bd80198825b040224d101032005645202a045ee198320264e7c0ee020ac4022e2c08a22e050198019c40095a4088cb031f134129601aa8242e7a92d804116b1f04392a19dab48d4e03c526b00402c4c125a2738ea4258f23e4f58cb204072131915a127118e21c8671255002de67b4e200dd24bd0200500514a10041092c882112b1a624049a303c237809048620005a469da45142f1c46f444423198e7922142602120c130c2d00481584e002121788802a1ce2886f4c204515d1029a779e4548562230434a9407ada604510698800290892e07024a7341660040b525e492cd27ba24031808254463d696460500c0102061400af9103009de2131af10601840ab20249698cb01949928ee02cc80b8c35c4021b191421e0635c2024ce6924b7b1c06bd8d948aa2216b0202f0814c00c477a500041cf 0xa88072dcf649464144c138605150e63cae32e477406f034e5246310388a716207ad8c8b8875a86769ccb009205c91108a04039892b5c98ad700062838869040e238a46029880b40502cc7114c62c53073c8003c2f6214a1a40b83d800448429c0630deb4a8d14b4ef345a6348ca51cec02471848f104586621410090060c504b5006be4078c923854301d918492d319274262352e0b419b102e1234a45014880be4f00812044c0000ce825e2414474bde4020a5946032ae07612400324b50d0260d853b245494c67c0e9931d132d8c6b18179de2028d26c0e9028a0638ed5980e6a40149105605b20360b021ee431d12124e0146d6c0ef00c6220de0046054c4c4008ea6c485021ad3b00763c0442da001c034a94d0314353ce901928010a73bdb0119e0410e788a25916494004110a0b78a110041290e320364f3264184890) (joinBits 5 512 0xa9e70202c515e2041f2910ee025e9904616452089e49040871adc23b5ce83c07020d139d056980c82d4d7a2250454a5c96404870625ea4a0a2015084499203560108e788c4c91c0b51167549cb0148792d08505504b40a61c2e521f103c510145001ca2584ab018a5308c9012241164791a29220010396730c40944608ac8501a00228eb694923105219e4d381e4185095190b204a71089102cd21bdeb00ce93022d41e478484f72c31739e80180b6b56c105621b8b11394500129049722240904881126230446c90d2c029ec10624290a0412510446f28e43389ed5ac1200ca610d48015aa5c947901c392c854b96990d8290c87240d0010ee7a56a048241ac4a71871932515894d224450108e92dab22def080411a5ad815090122580a2602580545a0038092052d00d86780256c02d2246f03d065c1830b5a14010d030a7 0x93552031a5001ad808400a04a90d4691a4c015d16bd2693e2a6a6438a9921c8ea0222a6308a021ca528e10312d9300a044608062b39e2844100049a3320cb1c9891c9a500909138cb2361249201491297400f19c237854f1858b73a0301d8381ce701532229ed8b2089084c4092f38a4b02dca8a986614479008b48db01b1310002f43d870457091a4c038522450902c474c22b0bd3088c8401541309e53a8f05b5860420c6112f7a5af5258a5b23171d4d2c20f284635c8c219590010d290e00001a8689ee4258394a201202d7bc62044b29424058e3259e478a0e263ce004011114af009062a9ce03d8b5c9050422e4c44b71cce89a2e0456c3b5a5144ca5a9710065249448844c7131ad0a1514c184909d268da02a0ab0802d035ed3a0240244e42c4982de171d922922e4894c0400e4b64029c2e7a0e658cab51c8c04960)))) (joinBits 5 4096 (joinBits 5 2048 (joinBits 5 1024 (joinBits 5 512 0x5056364043001ee03a204c5e060e316454f509216c86f715cf58629434b02a54c0259023c4902d4282c32645c778c89211e06004b001e86a64f29d91708e76bd23129a30347151dd0029283804703ce82c8720202b404e7539f0889e8038eb3c9cb7b4e218a47049e2430ab611202358162e526ad06498d172c05131f053da60186d5022b0350f4be247486e4c5a20954f284ee029d14c80751429426251a8cc1c840038d049de5019b06a07004225940cc01c2b6456e395e45202b00e4a7a9e39284d6214f0316c5454e02a454c9c6415804354d20527440816b8a1921ea009d11c98d015081488c31d8b8c94a525a101148045c323a123a4c9910926a5e9444890061223c6502560000ab0282e1856e00ced199087ac116954e02a10239f103dee22d2203dd08804360c836418073646008a70084d91871015629000a01561 0x3ade55adcb9082300c412041204243741460060951a49020517b1e25218e0322700507044286a822319470344542da914624281e8012201b4829389130ca3808d271049042031b512019235b81023103938a4524710364c021b210440691d00c049540a549891000e1731e602df2296520424b2ad800294c806082a98f3c86001080488648a1872b22c00e4f03c502392829945920ec7486e80d257a48e298d019e05042496094f03212391405b4450bc46535ae3a92a0240660927530911114312862229c3028303410103c8c5202900cc0634ca00c0878d09428036b58200c7064649021c1385610412832042635ec3ac66221505c5c638e413894a2bd00435cc00c623310901800599e54180a49d204258b8952b0398b2b8f1225e973cd070440349cb02d8b3308e02db2348ed01003388e8001832b08850de48860e008d2) (joinBits 5 512 0x61c6b3aa5180d83025e392cea0308189e315820a18dd192c0531d8b00411834d05c4038c1814422310182025086a627000b1581200006e1bcee03c294ba400862921e1204a098a106124f13c9e7016406162d5180663d2450a491160c3b1e422d4b0c250885c5038a121066038882360118820808ac188f0545a3030d121d92589c2234b02ad12509ef03e297ca2f0258f72deb021916b18503087944638b8806bc45035c9041910441253446040c94846d5906f918805920214501595467304752dad808a20192b2120c0280f6be09715e05b64760dca71e4d01a107a8a71414d14a0651d0b02d810054b38643008b28a820018260441102c30101f06094771cb2021410a24163571015c904141940e56450e08c412ae3101843619ee63e503bdad0a44d02cb2814a70410d6160358c0933c8a180834365101403308ac6220e 0x739c18b8267146e040673b020621035a50a040220a84994848209803b8846b842899a86182d5110a5344b0120569d63004e2491ef0456a4418f841af49d0f00c8719505500a7421b15048a4c4a30351102c47009c012c250114d738e7044678b9ea7b9eb4a4a20140979c8e694725a9d002e0a3118a1816313d4e4b9e918d031206a3222341e4f8b4e803a2783e270260623948148e1240242c02c782430422828cae610200be5260a4e1c503029b21116d01a4d20141024a51b1440064d0a06a5450f31d81018e95096e18c4679a0700ca0824ab419434c08923911428ef901d223d86708724b5cf021cd0bdae0414f300c73b8e64b06e6c087382000352f2a4e013dd13b025184284112d0024d6316c03605814c2034482904601ce0492083190053449008f14023138d487196603c6b2158450c61549ee0864722e2248c41)) (joinBits 5 1024 (joinBits 5 512 0x9414e0216b90ccf8ad8b7c0e38294f0a5c5024ce63dab00a0c8006c018e85088a0042a4c8625346312d8d019241195063a0a3442503e2e4062a8c54f43483085ee7a2039254d9058a6b08b580aa026083a20800d025a96a09a2b7aa017406f3acad02005481f129da280141889700ba43004eb1c2230088f6a5a0048e07c9a8025802b5b2519ed2ac0a025a62904e4ad6e5b9cf020a483961681f21bc85329c78a06060dab129e259a463c64000c0d41d0f02a2e82a4e2020930d464b9e762ce400d0478106630832b06f18c0178243041c34ba0c01d69415cc04170409c3000910c4d15c5e61c1d101ca2195621c84739ce6026446a4ad680015988e699ad491a349c625155289d256a540039886488101c498196a348807108f731c62c1a5024514ac870414a02cc68b4057280b0384c22d00044ca0314c015b12c5c2019e2 0x2a8632a9a48146f8c9901c0e03362b1395102901498a800089631ae2056901530404408bd10025ec3c5b23bded48c2f49d603b432034308352f01d8e721a00080e61e2e029ac03541725a794252011c132c461a9e309ce30148f08a325320b1b12f30dec834e94382e64127035f00c0910004921dc704547100a57a4a5218312a9206314300dcf5ac88401c94a8ea8305238e240286e3888702c06295120408068e23019897a1ef32442194520120f1a40549a49431ad01dc5209c889dd23c42328cea02e49292094094e8950058c42035301b4a0029e98340f12da528cd273c4b4b04f001e590950099c668dc1000c669e2702d264208200023045c10296f4aa4902d002a1cf0144264a01021825c24e43d8f830280412e6380f434ab50e22595005bc0400a0519dd03b92c2b1f2028eb12ca9018285910a0b4b03be4c1c502) (joinBits 5 512 0x524240314b12531006296bd2b2022919048010b05458e13c72328a5000ad78ded0b9a880141208cb93c054acef888a66012d50030019f15224f029b123411201f051126524c07c0ad0196e800a3308e42b2216ba284a0610380519d72031ca7a4a30157292d6a0414691909912300144b025ec1964580460548e0038e0949c5641e86a52a715f08b2203c848841c530c2e7a9e90044473dec04100311c08b64c78d038b8638bd6703c32885409348558cf128c648b1690062e0c8710360d01e2604a08030200142e51a293a5ec79c8303d007394441c419312c045c538cd1642003ad2548a4d3bd44905310ad520b5694b5a4010ea6c4e1008d11060d5486340d40241ae191c80484d89621211c04ac220c48b13525018ed21243049a84460803c80119e902cae80e324bc694822b015620a832729a174966001c274a05539e4 0x63cec71de2218ec24089044030280252cc55a2305a5e604a4e2b56003dd21142102a05815700006c91908031024b92182da048dd00194e4b24590c2c0a05103e120a1b0241466a1c6621d03b40e3a564485a8184af020a800d6761c660042d0b56b518ea295f0148eb200c70386073d4d3256a518504118822621045d059146015473b44301c6b2924c02803785ee628403c4300018a19d6c8a645285f003cad915ac520e7100a1900cb088ae031a4105aa5c98800c9201d09901ec045b0538283857120c450c4823a5200216b2980f944ef5b96e02c4d49c7102e111088700e0c2a5a4049c759d2502e4423c50520c4189800080c3c94d4bc01498b103d0f51e275ba4d500a9724c58186a4a48f311e3319844162200432512110458d414af3c1c058e2009d6483d4601d7190a100a46221d44621ed5c9850023042c3002546))) (joinBits 5 2048 (joinBits 5 1024 (joinBits 5 512 0x8914c040a77a9c22b0ea511c90c16e90d025312083cac5bd6132d4d028d028009011ef9418c2c966590723293240a320459068de35310a14a4b2b0622c14f0250e20d8e031cd6c98a036485299104889245a8632257810c02d1202e51880e479182008014352848c71140af19cac4b249808120c8e290440745e40406c7b9a8010890958413a4e880c489032440e501dc3930208982043832738ad8456202c873460e0054d8484e00c248b0ee001867450b0888e6b62b030c17243241065239f102e269016d52640421f268da004507388624820e48584821c6026418bcef010e35a0e5598a32304b525f112e030342d715c3399001948523a2f898a4000f2628a702c2a104c3001b2028ef0014e3c4236886669e06008074b228529e72b1c1030807850719cc08a1cb2b0cc139c30c4233b60383cc01996b046411984f024cd 0x695500496e91e4c021ea78da30480e788e200d838494d12c8a1260f01803481c378007031f103c0e48db0240221b0ec5bc20491af705305888a4046a1c1a8011af194eb01e465294033a2b111c45a042491cc0442b905287ace028c8311988781a6020c762069046027bc830344c1a1b0049ef719006050032da1031052accc821cc018b00318f8c56c20a01141ac28a3141960734c56a1c4648e7181b1021018bc04015713ca2e6b4aa084a739560881eb0190a3809123deb1b5ef72003834c6041ae80c800252c7286a039c72bc600016024928084c900df204830114467286791d220412911c4081e309090350892488cd03de42420918d8e8b968049c76b05201d25115a3005c52c22001d063904401dcf734004248372ca258d836996603d486ade501a2331110028c683c4f020ce2805200d2b134070146e90208908a1) (joinBits 5 512 0x639480364e540c90465169c6f328106062f614f1821600408c616042a1428884d20c6a3a1cb019111b0680152e0a912044c08856d0402c48e06030c64b80b0462c441e310c6523e2503caf3320b63d8393c0b6a14a311a3388a32807292409591b2009a550c8203d0b414e16c1aa11c4d7acc020042028cd2acac849c62b0102140093a22019a72108400e2a231a001a471a62f0098f09c11334ad435660294f0c9a0195c50aa2803c8c2a8ec6148f88e42724e3044ec5190049de0338eb0bc49029a4224ed0013248e2911cf0132420a9e08445203ce90ac21098a069d644c0873c9ca0096c19052021249042a00d12008f0030e9715728b02b72d6b010022b92779127289ec011845048273ce3035cd5446a190023b248529e362a102b22c012426486c02de4949c76a603612102a20a404ab0482d7ac3142cd103a1162180 0x238b2005cf636094310b7a94b040c83a16e18d6782528705074b0e4041b08a84f90dc902028039cf940650382e2198949580699258b9c47816d02de2608443988d4b42e6ac6770ca00156f08a0a04861831a5015648bda3005cb3c8ad08c2c8be280490a480000be263bd41014cd449313300f8847138caf2c9aa00004725b08aa2e44061009d179031009a573c2b1000400d8532c008210602c9038e04505705c82552cd091468038ac3c8c8010202a0e30194d3b6470396074620439a44458103a07520856812300cd2041c6899512488c0198722870135213b59109c8191e3172584005a222165035a771d2a09d91735b059dc77024804a475a02e5ad4a29846210a391c2c01cec41403029d23100e03121489c7005235bc0c520273396203640784e36354083011035493b9528462e8982638d903a8a00ad670b5405c58f)) (joinBits 5 1024 (joinBits 5 512 0x785021a18e914a70412b7a9120386d4918002d91501e90060a111b1040c118d475082a289c901cc310590514814158004a400c146499cb415632960e431887148383849088287a1040208791507020908ade06be30581c991a29890c7045ea9450f3be0023d49044a211e3001dab118a20364a301a601c724846e048e54be498102078de10022e494e31c0a1124020198690a2d014e82822613a127964c94945015053bca018166026454ad1100da38c9e141092702293306922ce00460b8991003d233305182d432adee0204b22c0b03d010844801c8f51d0803dd04a1ae834e67490702c688adac120c3514ce029057bc85424f093e064222e0b508485e762943040ac48e0a03e046c1a503c61131109100e6864521d6592a52024c7114283406439d9153dd12055102dc19294f00cc85920c020e681140019b1048710a5a8 0x4a48118dca808c648e4721080048e81440100d657aca808ceb20d423458512a4a018af9464619963431644c8c083c2300c2c281860188c035ab004a78b929026236b4a9790d14a4270208e349c1802411c489020c26c451931f214202820d14982c8bd401958f48ccf61565001e02018100241220ae215004a4691a4ea3b0af00002428027c9a81c14d5854d704060088f210ab008ed0356b000706ad0c018c0184698b0a130961048e4305290b54d53a2a045094122d318027894d81ca0228b13844a71a4e320d14c52b035d06443004a02620ae1484a4a8c03208b8b46d03542695e093408409c82050b72162030ac4a1450350a8482f005212220801881139096a86a5240c00ca0214a271642682270484b11c04749e1701601ca4c411619194a401a31021021123035c55c405021c3319439344049580901c9835c4048a2) (joinBits 5 512 0xbc62031267a4e708e24280c103da95b88210c908112603d890b0b2799e12a8f00404b029ad6284238c892b96989dc2038203a54401544294306324602a4d02dec12448015a74404c1a42818d4492111710ec0390b0a56f0106354163028cc8220d0246c511a57a0508b23102a4511d6b3a5442850f03c2f91d723c24b3861133d00141c141508208e38c95168c680022388ca500652631298b88651dab48c6141144025a0090869192f7a8f08944132811009a351442039e512e0902e24620890444e899a9080d09058e000e654206392293bdc1010a98a5f05913002585409493c9f07b2501ad3129cce30547048294b144014c8596409384371c8392c6123e2e03e2a748c32c15160c4c4050079e4201531142280192a38001031a87bd41021e05396e8c850724ce0402e30da154510421e1038d082e2b7a4881b5036892e 0x801a059450139d1008cc1aca32824d10900518aa21cef044a3420af03e4f69a070086703c0b014ea598ad014e891071011207acf268ca6799690494218d2c90c470ca083c170091906a5812001088ca42390d0118b618a203963734c90be0f612263892e444e9022327b52118cac3258a3a6400110703d30139ac00c610a9cf02ce062d030005122e31390cb6bdee029497c5127122143080049ee0ae46121124884d215870c16548067909642184469567005641460a0362a6356e081831c4ea5bccf43891004cb32dd26c24662ce53c1200bd8300889108ef0119128c8903d622b5d10360c91d4c5052f09d4000569020ca33a047c229020a27a849901128089092c6b794d169c923a8508c54b7c5ab0056e28527014c54884742032445407c58080ca70022618c0e248e56a58d1808d7382e0148673d8403dc97810503809)))))))
end WeiMod19
end

section
namespace WeiMod19
noncomputable section
def rWord := recode 5 96 16 rTab19
def uWord := recode 5 96 16 uTab19
def aWord := thetaTree 96 false 8 0
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
theorem numeric_packet :
    wma 16 aWord rWord 0=wma 16 4913 (packetHorner 16 uWord 16 0) 0 := by decide +kernel
end
end WeiMod19
end

section
namespace WeiMod19
open PowerSeries
noncomputable section
lemma word_agree {k x : ℕ} {f g : S} (hk : k≤18) (hf : WordRep k x f) (hg : WordRep k x g) :
    EqThrough (2^k-1) f g := by
  obtain ⟨P,hP,hx,heP⟩ := hf
  obtain ⟨Q,hQ,hy,heQ⟩ := hg
  have hm : 18*2^k<2^96 := lt_of_le_of_lt (Nat.mul_le_mul_left 18 (Nat.pow_le_pow_right (by decide) hk)) (by decide)
  apply heP.symm'.trans' (EqThrough.trans' _ heQ)
  intro n _
  rw [toS_coeff,toS_coeff,coeff_digit_eval P (2^96) n (hP.trans_lt hm),coeff_digit_eval Q (2^96) n (hQ.trans_lt hm),hx,hy]
lemma word_nat (k c : ℕ) (hc : c ≤ 18*2^k) : WordRep k c (c:S) := by
  refine ⟨(c:Polynomial ℕ),?_,?_,?_⟩
  · simpa using hc
  · simp
  · rw [map_natCast];exact EqThrough.refl' _ _
end
end WeiMod19
end

section
namespace WeiMod19
open PowerSeries
noncomputable section
def aApproxP (k : ℕ) := thetaPoly 1 (2^k-1) false
def bApproxP (k : ℕ) := thetaPoly 1 (2^k-1) true
lemma theta_approx {k N : ℕ} (hn : N < (2^k)^2) :
    EqThrough N A (polyToS (aApproxP k)) ∧ EqThrough N B (polyToS (bApproxP k)) := by
  have h : N < 1*(2^k-1+1)^2 := by rwa [one_mul,Nat.sub_add_cancel Nat.one_le_two_pow]
  have a := thetaPoly_exact 1 (2^k-1) N (by decide) h false
  have b := thetaPoly_exact 1 (2^k-1) N (by decide) h true
  simp only [Bool.false_eq_true,↓reduceIte,V,PowerSeries.expand_one,AlgHom.coe_id,id_eq] at a b
  exact ⟨a,b⟩
lemma word_A : WordRep 16 (thetaTree 96 false 8 0) A := by
  refine ⟨aApproxP 8,?_,(fast_theta ..).symm,(theta_approx (k:=8) (N:=2^16-1) (by decide)).1.symm'⟩
  change (thetaPoly 1 (2^8-1) false).eval (2^0)≤18*2^16
  rw [←fast_theta];decide +kernel
lemma data_as_series {k x : ℕ} {f : S} (hk : k≤18) (hf : EqThrough (2^k-1) (polyToS (dataPoly 5 k x)) f) :
    Rep (2^k) x f := by
  intro n hn
  rw [←hf n (by omega),rep_data _ _ hk n hn]
end
end WeiMod19
end

section
namespace WeiMod19
open PowerSeries
noncomputable section

def hasseCore (x y : S) : S :=
  (18 : S)*x^18*y^0 + (14 : S)*x^16*y^2 + (15 : S)*x^14*y^4 + (12 : S)*x^12*y^6 + (8 : S)*x^10*y^8 + (8 : S)*x^8*y^10 + (12 : S)*x^6*y^12 + (15 : S)*x^4*y^14 + (14 : S)*x^2*y^16 + (18 : S)*x^0*y^18
lemma hasse_duplication (x y : S) : hasseCore (x^2) (y^2) =
    hasseCore (10*(x^2+y^2)) (x*y) := by
  have h : hasseCore (x^2) (y^2) - hasseCore (10*(x^2+y^2)) (x*y) =
      19*((-947368421052631578 : S)*x^36*y^0 + (-17060000000000000000 : S)*x^34*y^2 + (-145065342105263157894 : S)*x^32*y^4 + (-773937948000000000000 : S)*x^30*y^6 + (-2903080876004210526315 : S)*x^28*y^8 + (-8130491936463200000000 : S)*x^26*y^10 + (-17619211797031916421052 : S)*x^24*y^12 + (-30208217313138024850000 : S)*x^22*y^14 + (-41539479685307630557968 : S)*x^20*y^16 + (-46156155742537696889622 : S)*x^18*y^18 + (-41539479685307630557968 : S)*x^16*y^20 + (-30208217313138024850000 : S)*x^14*y^22 + (-17619211797031916421052 : S)*x^12*y^24 + (-8130491936463200000000 : S)*x^10*y^26 + (-2903080876004210526315 : S)*x^8*y^28 + (-773937948000000000000 : S)*x^6*y^30 + (-145065342105263157894 : S)*x^4*y^32 + (-17060000000000000000 : S)*x^2*y^34 + (-947368421052631578 : S)*x^0*y^36) := by
    unfold hasseCore
    ring
  rw [c19,zero_mul] at h
  exact sub_eq_zero.mp h

lemma hasse_invariant : hasseCore (A^2) (B^2) = 1 := by
  have ha : 10*(A^2+B^2) = (V 2 A)^2 := by
    rw [dup_add]
    linear_combination ((V 2 A)^2)*c19
  have hv : hasseCore (A^2) (B^2) = V 2 (hasseCore (A^2) (B^2)) := by
    conv_lhs => rw [hasse_duplication,ha,dup_mul]
    simp only [hasseCore,V,map_add,map_mul,map_ofNat,map_pow]
  have hh := fix_expand2 _ hv
  have hc : (hasseCore (A^2) (B^2)).constantCoeff = 1 := by
    simp only [hasseCore,map_add,map_mul,map_ofNat,map_pow,const_A,const_B,one_pow,mul_one]
    decide +kernel
  simpa only [hc,map_one] using hh

end
end WeiMod19
end

section
namespace WeiMod19
open PowerSeries
noncomputable section
def gradA (x y : S) : S := (648:S)*x^35*y^0 + (448:S)*x^31*y^4 + (420:S)*x^27*y^8 + (288:S)*x^23*y^12 + (160:S)*x^19*y^16 + (128:S)*x^15*y^20 + (144:S)*x^11*y^24 + (120:S)*x^7*y^28 + (56:S)*x^3*y^32
def gradB (x y : S) : S := (56:S)*x^32*y^3 + (120:S)*x^28*y^7 + (144:S)*x^24*y^11 + (128:S)*x^20*y^15 + (160:S)*x^16*y^19 + (288:S)*x^12*y^23 + (420:S)*x^8*y^27 + (448:S)*x^4*y^31 + (648:S)*x^0*y^35

lemma euler_nat (n : ℕ) : euler (n:S)=0 := by rw [euler_as_deriv,Derivation.map_natCast,mul_zero]
lemma euler_num (n : ℕ) [n.AtLeastTwo] : euler (ofNat(n):S)=0 := euler_nat n
lemma euler_pow (n : ℕ) (f : S) : euler (f^n)=n*f^(n-1)*euler f := by
  simp only [euler_as_deriv,Derivation.leibniz_pow,smul_eq_mul,nsmul_eq_mul]
  ring

lemma gradient_zero : gradA A B*euler A + gradB A B*euler B = 0 := by
  have h := congrArg euler hasse_invariant
  rw [show euler (1:S)=0 from euler_nat 1] at h
  simp only [hasseCore,euler_mul,euler_add,euler_pow,euler_num,zero_mul,mul_zero,add_zero,zero_add] at h
  unfold gradA gradB
  convert h using 1 <;> ring
lemma gradient_euler : A*gradA A B+B*gradB A B=36 := by
  calc _ = 36*hasseCore (A^2) (B^2) := by unfold gradA gradB hasseCore; ring
       _ = _ := by rw [hasse_invariant,mul_one]

theorem differential_ring :
    euler A = 7 * gradB A B*(A*B*(A^4-B^4)) ∧
    euler B = -7 * gradA A B*(A*B*(A^4-B^4)) := by
  have h₁ := gradient_zero
  have h₂ := gradient_euler
  have h₃ := jacobi_wronskian
  have h₄ : (7:S)*144=1 := by linear_combination 53*c19
  constructor
  · calc euler A = 7*(144*euler A) := by rw [←mul_assoc,h₄,one_mul]
         _ = _ := by
           linear_combination 28 * euler A * (-h₂) + 28*A*h₁ - 7*gradB A B*h₃
  · calc euler B = 7*(144*euler B) := by rw [←mul_assoc,h₄,one_mul]
         _ = _ := by
           linear_combination 28 * euler B * (-h₂) + 28*B*h₁ + 7*gradA A B*h₃
end
end WeiMod19
end

section
namespace WeiMod19
open PowerSeries
noncomputable section

inductive Binary (x y : S) : ℕ → S → Prop where
  | zero (d : ℕ) : Binary x y d 0
  | const (c : K) : Binary x y 0 (C c)
  | left : Binary x y 1 x
  | right : Binary x y 1 y
  | add {d f g} : Binary x y d f → Binary x y d g → Binary x y d (f+g)
  | mul {d e f g} : Binary x y d f → Binary x y e g → Binary x y (d+e) (f*g)

lemma Binary.natCast (x y : S) (n : ℕ) : Binary x y 0 (n:S) := by simpa using Binary.const (x:=x) (y:=y) (n:K)
lemma Binary.smul {x y f : S} {d : ℕ} (c : K) (h : Binary x y d f) : Binary x y d (C c*f) := by
  simpa using (Binary.const c).mul h
lemma Binary.neg {x y f : S} {d : ℕ} (h : Binary x y d f) : Binary x y d (-f) := by simpa using h.smul (-1)
lemma Binary.sub {x y f g : S} {d : ℕ} (h : Binary x y d f) (hh : Binary x y d g) : Binary x y d (f-g) := by
  simpa [sub_eq_add_neg] using h.add hh.neg
lemma Binary.pow {x y f : S} {d : ℕ} (h : Binary x y d f) (n : ℕ) : Binary x y (n*d) (f^n) := by
  induction n with
  | zero => simpa using Binary.const (x:=x) (y:=y) 1
  | succ n ih => simpa only [Nat.succ_mul,pow_succ] using ih.mul h
lemma Binary.sum {ι : Type*} [DecidableEq ι] {x y : S} {d : ℕ} (s : Finset ι) (F : ι → S)
    (h : ∀ i ∈ s, Binary x y d (F i)) : Binary x y d (∑ i ∈ s,F i) := by
  induction s using Finset.induction_on with
  | empty => simpa using Binary.zero (x:=x) (y:=y) d
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using
      (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma binary_mono (x y : S) (c i j : ℕ) : Binary x y (i+j) ((c:S)*x^i*y^j) := by
  simpa using (((Binary.natCast x y c).mul (Binary.left.pow i)).mul (Binary.right.pow j))
lemma gradA_hom : Binary A B 35 (gradA A B) := by
  unfold gradA
  repeat' apply Binary.add
  · exact binary_mono A B 648 35 0
  · exact binary_mono A B 448 31 4
  · exact binary_mono A B 420 27 8
  · exact binary_mono A B 288 23 12
  · exact binary_mono A B 160 19 16
  · exact binary_mono A B 128 15 20
  · exact binary_mono A B 144 11 24
  · exact binary_mono A B 120 7 28
  · exact binary_mono A B 56 3 32
lemma gradB_hom : Binary A B 35 (gradB A B) := by
  unfold gradB
  repeat' apply Binary.add
  · exact binary_mono A B 56 32 3
  · exact binary_mono A B 120 28 7
  · exact binary_mono A B 144 24 11
  · exact binary_mono A B 128 20 15
  · exact binary_mono A B 160 16 19
  · exact binary_mono A B 288 12 23
  · exact binary_mono A B 420 8 27
  · exact binary_mono A B 448 4 31
  · exact binary_mono A B 648 0 35
lemma hasse_hom : Binary A B 36 (hasseCore (A^2) (B^2)) := by
  unfold hasseCore
  simp only [←pow_mul]
  repeat' apply Binary.add
  · exact binary_mono A B 18 36 0
  · exact binary_mono A B 14 32 4
  · exact binary_mono A B 15 28 8
  · exact binary_mono A B 12 24 12
  · exact binary_mono A B 8 20 16
  · exact binary_mono A B 8 16 20
  · exact binary_mono A B 12 12 24
  · exact binary_mono A B 15 8 28
  · exact binary_mono A B 14 4 32
  · exact binary_mono A B 18 0 36
lemma euler_const (c : K) : euler (C c)=0 := by rw [euler_as_deriv,derivative_C,mul_zero]
lemma eulerA_hom : Binary A B 41 (euler A) := by
  rw [differential_ring.1]
  have hW := ((Binary.left (x:=A) (y:=B)).mul Binary.right).mul ((Binary.left.pow 4).sub (Binary.right.pow 4))
  exact ((Binary.natCast _ _ 7).mul gradB_hom).mul hW
lemma eulerB_hom : Binary A B 41 (euler B) := by
  rw [differential_ring.2]
  have hW := ((Binary.left (x:=A) (y:=B)).mul Binary.right).mul ((Binary.left.pow 4).sub (Binary.right.pow 4))
  exact ((Binary.natCast _ _ 7).neg.mul gradA_hom).mul hW

lemma Binary.euler_closed {f : S} {d : ℕ} (h : Binary A B d f) : Binary A B (d+40) (euler f) := by
  induction h with
  | zero d => simpa [euler_as_deriv] using Binary.zero (x:=A) (y:=B) (d+40)
  | const c => rw [euler_const]; exact Binary.zero _
  | left => exact eulerA_hom
  | right => exact eulerB_hom
  | add h k ih₁ ih₂ => rw [euler_add]; exact ih₁.add ih₂
  | mul h k ih₁ ih₂ =>
    rw [euler_mul]
    apply Binary.add
    · simpa only [Nat.add_assoc] using h.mul ih₂
    · simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using k.mul ih₁
lemma Binary.iterate {f : S} {d : ℕ} (h : Binary A B d f) (n : ℕ) : Binary A B (d+40*n) (euler^[n] f) := by
  induction n with
  | zero => simpa using h
  | succ n ih => simpa only [Function.iterate_succ_apply',Nat.mul_succ,Nat.add_assoc] using ih.euler_closed
end
end WeiMod19
end

section
namespace WeiMod19
open Finset PowerSeries
noncomputable section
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
end WeiMod19
end

section
namespace WeiMod19
open PowerSeries Finset
noncomputable section
abbrev aa := V 16 A
abbrev bb := V 4 A - V 16 A
abbrev yy := A - V 4 A
def normalMono (i j k : ℕ) : S := aa^i*bb^j*yy^k
def slice (d : ℕ) : Submodule K S := Submodule.span K
  {f | ∃ i j k : ℕ, i+j+k=d ∧ k<4 ∧ f=normalMono i j k}
lemma normal_mem (i j k : ℕ) : normalMono i j k ∈ slice (i+j+k) := by
  induction k using Nat.strong_induction_on generalizing i j with
  | h k ih =>
    by_cases hk : k<4
    · exact Submodule.subset_span ⟨i,j,k,rfl,hk,rfl⟩
    · obtain ⟨r,hr⟩ : ∃ r, k=r+4 := ⟨k-4,by omega⟩
      have h1 := ih r (by omega) (i+3) (j+1)
      have h2 := ih r (by omega) (i+1) (j+3)
      rw [show i+3+(j+1)+r=i+j+k by omega] at h1
      rw [show i+1+(j+3)+r=i+j+k by omega] at h2
      have he : normalMono i j k =
          (8:K) • (normalMono (i+3) (j+1) r + normalMono (i+1) (j+3) r) := by
        unfold normalMono; rw [hr,pow_add yy r 4,y_pow_four]
        simp only [Algebra.smul_def,map_ofNat,pow_add]; ring
      rw [he]; exact (slice _).smul_mem _ ((slice _).add_mem h1 h2)
lemma slice_mul {d e : ℕ} {f g : S} (h : f ∈ slice d) (h' : g ∈ slice e) : f*g∈slice (d+e) := by
  induction h,h' using Submodule.span_induction₂ with
  | mem_mem f g hf hg =>
    obtain ⟨i,j,k,rfl,_,rfl⟩ := hf
    obtain ⟨u,v,w,rfl,_,rfl⟩ := hg
    have hh := normal_mem (i+u) (j+v) (k+w)
    rw [show (i+u)+(j+v)+(k+w)=i+j+k+(u+v+w) by omega] at hh
    convert hh using 1; simp only [normalMono,pow_add]; ring
  | zero_left => simpa using (slice _).zero_mem
  | zero_right => simpa using (slice _).zero_mem
  | add_left _ _ _ _ _ _ h₁ h₂ => simpa only [add_mul] using (slice _).add_mem h₁ h₂
  | add_right _ _ _ _ _ _ h₁ h₂ => simpa only [mul_add] using (slice _).add_mem h₁ h₂
  | smul_left r _ _ _ _ h => simpa only [smul_mul_assoc] using (slice _).smul_mem r h
  | smul_right r _ _ _ _ h => simpa only [mul_smul_comm] using (slice _).smul_mem r h
lemma in_slice {d : ℕ} {f : S} (hf : Binary A B d f) : f∈slice d := by
  have ha : aa∈slice 1 := by simpa only [normalMono,pow_zero,pow_one,mul_one] using normal_mem 1 0 0
  have hb : bb∈slice 1 := by simpa only [normalMono,pow_zero,pow_one,one_mul,mul_one] using normal_mem 0 1 0
  have hy : yy∈slice 1 := by simpa only [normalMono,pow_zero,pow_one,one_mul] using normal_mem 0 0 1
  induction hf with
  | zero => exact (slice _).zero_mem
  | const c =>
    have h : (1:S)∈slice 0 := by simpa only [normalMono,pow_zero,one_mul] using normal_mem 0 0 0
    simpa [Algebra.smul_def] using (slice 0).smul_mem c h
  | left =>
    rw [show A=aa+bb+yy by unfold aa bb yy;ring]
    exact (slice 1).add_mem ((slice 1).add_mem ha hb) hy
  | right =>
    rw [show B=aa+bb-yy by unfold aa bb yy;linear_combination theta_add]
    exact (slice 1).sub_mem ((slice 1).add_mem ha hb) hy
  | add _ _ ih1 ih2 => exact (slice _).add_mem ih1 ih2
  | mul _ _ ih1 ih2 => exact slice_mul ih1 ih2

def maskThree : S →ₗ[K] S where
  toFun f := mk fun n => if n%8=3 then coeff n f else 0
  map_add' f g := by ext n; simp only [coeff_mk,map_add]; split_ifs <;> simp
  map_smul' c f := by ext n; simp only [RingHom.id_apply,coeff_mk,coeff_smul]; split_ifs <;> simp
lemma maskThree_coeff (f : S) (n : ℕ) : coeff n (maskThree f)=if n%8=3 then coeff n f else 0 := by
  simp [maskThree]
lemma mask_on_support {f : S} {r : ℕ} (h : SupportedMod 8 r f) :
    maskThree f = if r=3 then f else 0 := by
  ext n
  rw [maskThree_coeff]
  split_ifs with h1 h2 h2
  · rfl
  · simpa using h n (by omega)
  · exact (h n (by omega)).symm
  · simp
lemma supported_pow {f : S} {r : ℕ} (h : SupportedMod 8 r f) (k : ℕ) :
    SupportedMod 8 (k*r%8) (f^k) := by
  induction k with
  | zero => simpa using supportedMod_one 8 (by decide)
  | succ k ih => simpa only [pow_succ,Nat.succ_mul,Nat.mod_add_mod] using supportedMod_mul (by decide) ih h
lemma normal_support (i j k : ℕ) : SupportedMod 8 ((4*j+k)%8) (normalMono i j k) := by
  have h := supportedMod_mul (by decide) (supportedMod_mul (by decide)
    (supportedMod_pow_zero (by decide) supportedMod_V16_A i) (supported_pow supportedMod_x4 j)) (supported_pow supportedMod_y k)
  simpa only [normalMono,zero_add,Nat.mod_mod,Nat.mod_add_mod,Nat.add_mod_mod,Nat.mul_one,Nat.mul_comm j 4] using h
def frontMono (d : ℕ) (j : Fin (d-3+1)) := normalMono (d-3-j.val) j.val 3
theorem mask_span {d : ℕ} {f : S} (h : f∈slice d) :
    maskThree f∈Submodule.span K (Set.range (frontMono d)) := by
  induction h using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i,j,k,hd,hk,rfl⟩ := hz
    rw [mask_on_support (normal_support i j k)]
    split_ifs with hp
    · have hk' : k=3 := by omega
      subst k
      refine Submodule.subset_span ⟨⟨j,by omega⟩,?_⟩
      change normalMono (d-3-j) j 3 = normalMono i j 3
      rw [show d-3-j=i by omega]
    · exact Submodule.zero_mem _
  | zero => simp
  | add z w _ _ hz hw => rw [map_add];exact Submodule.add_mem _ hz hw
  | smul c z _ hz => rw [map_smul];exact Submodule.smul_mem _ _ hz
end
end WeiMod19
end

section
namespace WeiMod19
open PowerSeries Finset
noncomputable section
abbrev residual19 := liftSeries K zResidual
abbrev u19 := liftSeries K zU
abbrev clearing19 : S := (A*B)^1159
abbrev twiceProj (f : S) := euler^[18] f + euler^[9] f

lemma cleared_monomial (j : ℕ) (hj : j < 290) :
    B^1159 * u19^j = B^(1159-4*j)*(A^4-B^4)^j := by
  have hu : B^4 * u19 = A^4-B^4 := by linear_combination lift_zU_spec
  rw [←hu,mul_pow,←pow_mul,←mul_assoc,←pow_add,Nat.sub_add_cancel (by omega)]

lemma residual_hom (h : liftSeries K zDifference=0) :
    Binary A B 2317 (clearing19*residual19) := by
  have hAr : A*residual19=4913*packetPoly u19 := by
    simpa only [zDifference,map_sub,map_mul,lift_zA,map_ofNat,map_packetPoly,sub_eq_zero] using h
  have hsum : clearing19*residual19 =
      (4913:S)*(∑ j ∈ range 290,(candidate j:S)*A^1158*B^(1159-4*j)*(A^4-B^4)^j) := by
    calc _ = A^1158*B^1159*(A*residual19) := by unfold clearing19; rw [mul_pow]; ring
         _ = _ := by
           rw [hAr,packetPoly,←mul_assoc,mul_sum,mul_sum]
           apply sum_congr rfl; intro j hj
           have he := cleared_monomial j (mem_range.mp hj)
           linear_combination (4913*(candidate j:S)*A^1158)*he
  rw [hsum]
  suffices hs : Binary A B 2317 (∑ j ∈ range 290,(candidate j:S)*A^1158*B^(1159-4*j)*(A^4-B^4)^j) by
    simpa only [Nat.cast_ofNat,zero_add] using (Binary.natCast A B 4913).mul hs
  apply Binary.sum
  intro j hj
  have hj' := mem_range.mp hj
  have hjd : 1158+(1159-4*j)+j*4=2317 := by omega
  have h1 := binary_mono A B (candidate j) 1158 (1159-4*j)
  have h2 : Binary A B 4 (A^4-B^4) := (Binary.left.pow 4).sub (Binary.right.pow 4)
  exact hjd ▸ h1.mul (h2.pow j)

lemma euler_clearing (f : S) : euler (clearing19*f)=clearing19*euler f := by
  have he : euler clearing19=0 := by
    rw [euler_pow,←map_natCast (C (R:=K)) 1159,show ((1159:ℕ):K)=0 by decide,map_zero,zero_mul,zero_mul]
  rw [euler_mul,he,mul_zero,add_zero]
lemma iter_clearing (f : S) (k : ℕ) : euler^[k] (clearing19*f)=clearing19*euler^[k] f := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',ih,euler_clearing,Function.iterate_succ_apply']
lemma deriv_hom (h : liftSeries K zDifference=0) :
    Binary A B 3037 (clearing19 * twiceProj residual19) := by
  have hb := residual_hom h
  have hlow := (hb.iterate 9).mul (hasse_hom.pow 10)
  rw [hasse_invariant,one_pow,mul_one,iter_clearing] at hlow
  have hhigh := hb.iterate 18
  rw [iter_clearing] at hhigh
  rw [twiceProj,mul_add]
  exact hhigh.add hlow

lemma dup8_clear : (V 8 B)^8=(A*B)*(V 2 A)^2*(V 4 A)^4 := by
  have h2 := congrArg (expand (R:=K) 2 (by decide)) dup_mul
  have h4 := congrArg (expand (R:=K) 4 (by decide)) dup_mul
  simp only [V_prod,V_pow,V_mul] at h2 h4
  change V 2 A * V 2 B = (V 4 B)^2 at h2
  change V 4 A * V 4 B = (V 8 B)^2 at h4
  rw [show (V 8 B)^8=((V 8 B)^2)^4 by ring,←h4,mul_pow,show (V 4 B)^4=((V 4 B)^2)^2 by ring,←h2,mul_pow,←dup_mul]; ring
lemma binaryV2 : Binary A B 2 ((V 2 A)^2) := by
  have h := ((Binary.left (x:=A) (y:=B)).pow 2).add (Binary.right.pow 2)
  have h' := (Binary.natCast A B 10).mul h
  simp only [Nat.cast_ofNat] at h'
  rw [dup_add,←mul_assoc,show (10:S)*2=1 by simpa only [map_mul,map_ofNat,map_one] using congrArg (C (R:=K)) (show (10:K)*2=1 by decide),one_mul] at h'
  exact h'
lemma binaryV4 : Binary A B 1 (V 4 A) := by
  have h := (Binary.natCast A B 10).mul ((Binary.left (x:=A) (y:=B)).add Binary.right)
  simp only [Nat.cast_ofNat] at h
  rw [theta_add,←mul_assoc,show (10:S)*2=1 by simpa only [map_mul,map_ofNat,map_one] using congrArg (C (R:=K)) (show (10:K)*2=1 by decide),one_mul] at h
  exact h
theorem projected_residual_hom (h : liftSeries K zDifference=0) :
    Binary A B 9991 ((V 8 B)^9272*twiceProj residual19) := by
  have ht := (deriv_hom h).mul ((binaryV2.mul (binaryV4.pow 4)).pow 1159)
  convert ht using 1
  rw [show (9272:ℕ)=8*1159 by decide,pow_mul,dup8_clear]
  unfold clearing19
  simp only [mul_pow]; ring
end
end WeiMod19
end

section
namespace WeiMod19
open PowerSeries Finset
noncomputable section
lemma order_yy : yy.order=1 := by
  apply (order_eq_nat (n:=1)).mpr
  constructor
  · simp only [yy,map_sub,coeff_A_one,coeff_v,show ¬4∣1 by decide,if_false,sub_zero]
    decide
  · intro i hi; obtain rfl : i=0 := by omega
    simp only [yy,map_sub,coeff_zero_eq_constantCoeff,V_const,sub_self]
lemma order_aa : aa.order=0 := by
  apply (order_eq_nat (n:=0)).mpr
  exact ⟨by simp [aa,coeff_zero_eq_constantCoeff,V_const,const_A], by omega⟩
lemma order_bb : bb.order=4 := by
  have hh : V 4 yy=bb := by rw [yy,V_sub,V_mul]
  rw [←hh,V,PowerSeries.order_expand,order_yy];norm_num
lemma front_order (d : ℕ) (j : Fin (d-3+1)) :
    (frontMono d j).order = ((4*j.val+3:ℕ):ℕ∞) := by
  simp only [frontMono,normalMono,order_mul,order_pow,order_aa,order_bb,order_yy,nsmul_zero,zero_add,nsmul_eq_mul]
  push_cast; ring

lemma mask_finite {d : ℕ} {f : S} (hf : Binary A B d f)
    (h : ∀ n ≤ 4*(d-3)+3, coeff n (maskThree f)=0) : maskThree f = 0 := by
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp (mask_span (in_slice hf))
  have hz (t : ℕ) : ∀ j : Fin (d-3+1), j.val=t → c j=0 := by
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro j hj
      have hh := h (4*j.val+3) (by have := j.isLt;omega)
      rw [←hc,map_sum] at hh
      rw [sum_eq_single j] at hh
      · rw [coeff_smul,smul_eq_mul] at hh
        exact (mul_eq_zero.mp hh).resolve_right (order_eq_nat.mp (front_order d j)).1
      · intro i _ hne
        by_cases hi : i.val<t
        · rw [ih i.val hi i rfl,zero_smul,map_zero]
        · have hji : j.val < i.val := by
            have := fun (he : i.val=j.val) => hne (Fin.ext he)
            omega
          rw [coeff_smul,coeff_of_lt_order _ (by
            rw [front_order];exact_mod_cast (show 4*j.val+3 < 4*i.val+3 by omega)),smul_zero]
      · simp
  rw [←hc]; apply sum_eq_zero
  intro j _; rw [hz j.val j rfl,zero_smul]

lemma mask_mul_zero_class (f g : S) (hg : SupportedMod 8 0 g) :
    maskThree (g*f)=g*maskThree f := by
  ext n
  simp only [maskThree_coeff,coeff_mul]
  rw [ite_eq_iff'] <;> constructor
  · intro hn
    apply sum_congr rfl
    intro ij hij
    by_cases h0 : ij.1%8=0
    · have := HasAntidiagonal.mem_antidiagonal.mp hij
      rw [if_pos (by omega)]
    · rw [hg _ h0,zero_mul,zero_mul]
  · intro hn; symm
    apply sum_eq_zero
    intro ij hij
    by_cases h0 : ij.1%8=0
    · have := HasAntidiagonal.mem_antidiagonal.mp hij
      rw [if_neg (by omega),mul_zero]
    · rw [hg _ h0,zero_mul]

def screenDen := (V 8 B)^9272
lemma screenDen_support : SupportedMod 8 0 screenDen := by
  apply supportedMod_pow_zero (by decide)
  intro n hn; rw [coeff_v,if_neg (by omega)]
lemma screenDen_ne : screenDen ≠ 0 := by
  apply pow_ne_zero; intro hh
  have he := congrArg (constantCoeff (R:=K)) hh
  rw [V_const,const_B,map_zero] at he
  exact one_ne_zero he
theorem H2_of_finite (hAr : liftSeries K zDifference=0)
    (hfin : ∀ (n : ℕ), n ≤ 39955 → n%8=3 → jacobiSym (n:ℤ) 19=1 →
        coeff n residual19=0) : OMA.R_arxiv_2603_08510_R1.H2 := by
  have hz : ∀ n ≤ 39955, coeff n (maskThree (twiceProj residual19))=0 := by
    intro n hn
    rw [maskThree_coeff]
    split_ifs with h8
    · rw [twiceProj,map_add,euler_iterate,euler_iterate,←add_mul,←chi19_indicator]
      split_ifs with hχ
      · rw [hfin _ hn h8 hχ,mul_zero]
      · rw [zero_mul]
    · rfl
  have hg : maskThree (screenDen * twiceProj residual19)=0 := by
    apply mask_finite (projected_residual_hom hAr)
    intro n hn
    change coeff n (maskThree (screenDen*twiceProj residual19))=0
    rw [mask_mul_zero_class _ _ screenDen_support,coeff_mul]
    apply sum_eq_zero
    intro ij hij
    have := HasAntidiagonal.mem_antidiagonal.mp hij
    rw [hz ij.2 (by omega),mul_zero]
  rw [mask_mul_zero_class _ _ screenDen_support] at hg
  have hall := (mul_eq_zero.mp hg).resolve_left screenDen_ne
  apply original_H2_of_residual
  intro n h8 hχ
  have he := congrArg (coeff n) hall
  rw [maskThree_coeff,if_pos h8,twiceProj,map_add,euler_iterate,euler_iterate,←add_mul,←chi19_indicator,if_pos hχ,map_zero] at he
  have hr := (mul_eq_zero.mp he).resolve_left (by decide)
  rw [residual_coeff] at hr
  exact (mul_eq_zero.mp hr).resolve_left (by decide)
end
end WeiMod19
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
namespace WeiHecke289
open Finset Complex UpperHalfPlane WeiLevelFour
open Matrix Matrix.SpecialLinearGroup
open scoped Real MatrixGroups CongruenceSubgroup
noncomputable section

abbrev I := Fin 306
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
def diagD (i : I) : ℤ := if i.val < 289 then 289 else if i.val < 305 then 17 else 1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
def diagA (i : I) : ℤ := 289 / diagD i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
def shiftB (i : I) : ℤ := if i.val < 289 then i.val else if i.val < 305 then (i.val:ℤ)-288 else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
def matP (i : I) : Matrix (Fin 2) (Fin 2) ℤ := !![diagA i,shiftB i;0,diagD i]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
def chi17 (z : ℤ) : ℤ :=
  if z%17 = 0 then 0 else if z%17 ∈ ({1,2,4,8,9,13,15,16} : Finset ℤ) then 1 else -1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
def cosSign (i : I) : ℤ := if diagD i = 17 then chi17 (shiftB i) else 1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
/-- Hermite normal form of P_i V in the primitive determinant-289 triangular representatives. -/
def permTable : List I := [
  0, 58, 225, 267, 292, 14, 243, 70, 9, 258, 254, 103,
  130, 202, 127, 95, 227, 17, 24, 4, 250, 299, 286, 22,
  36, 26, 3, 101, 256, 62, 134, 280, 231, 261, 34, 279,
  72, 233, 296, 269, 90, 2, 43, 37, 237, 120, 283, 66,
  144, 78, 6, 51, 245, 140, 216, 304, 252, 158, 257, 60,
  71, 84, 273, 215, 287, 8, 214, 40, 68, 211, 208, 199,
  305, 235, 226, 223, 77, 105, 220, 137, 147, 219, 161, 61,
  74, 85, 177, 276, 182, 289, 218, 5, 189, 94, 139, 67,
  1, 79, 151, 25, 197, 108, 102, 143, 55, 165, 297, 201,
  73, 155, 111, 173, 203, 154, 11, 83, 178, 44, 142, 119,
  109, 123, 148, 294, 184, 141, 121, 128, 207, 50, 18, 232,
  15, 42, 180, 176, 136, 75, 191, 131, 301, 167, 209, 87,
  145, 241, 186, 171, 164, 236, 195, 27, 210, 153, 41, 259,
  114, 295, 150, 277, 53, 162, 275, 33, 35, 96, 168, 59,
  163, 244, 170, 7, 38, 97, 291, 133, 56, 19, 179, 20,
  169, 188, 28, 100, 212, 10, 278, 187, 262, 106, 80, 293,
  116, 124, 274, 196, 54, 16, 52, 249, 32, 76, 146, 23,
  204, 228, 174, 63, 303, 99, 192, 240, 213, 88, 152, 205,
  181, 253, 229, 282, 57, 221, 194, 242, 46, 290, 82, 260,
  206, 230, 122, 288, 69, 113, 185, 93, 129, 91, 238, 160,
  21, 29, 300, 65, 39, 172, 247, 156, 135, 222, 45, 117,
  246, 265, 125, 255, 126, 89, 12, 302, 48, 107, 138, 264,
  190, 271, 86, 266, 49, 110, 112, 159, 272, 92, 157, 284,
  298, 31, 175, 104, 281, 224, 118, 239, 198, 270, 263, 248,
  193, 234, 81, 30, 149, 47, 268, 13, 183, 251, 132, 166,
  98, 285, 115, 64, 200, 217]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
def permInvTable : List I := [
  0, 96, 41, 26, 19, 91, 50, 171, 65, 8, 185, 114,
  258, 295, 5, 132, 197, 17, 130, 177, 179, 240, 23, 203,
  18, 99, 25, 151, 182, 241, 291, 277, 200, 163, 34, 164,
  24, 43, 172, 244, 67, 154, 133, 42, 117, 250, 224, 293,
  260, 268, 129, 51, 198, 160, 196, 104, 176, 220, 1, 167,
  59, 83, 29, 207, 303, 243, 47, 95, 68, 232, 7, 60,
  36, 108, 84, 137, 201, 76, 49, 97, 190, 290, 226, 115,
  61, 85, 266, 143, 213, 257, 40, 237, 273, 235, 93, 15,
  165, 173, 300, 209, 183, 27, 102, 11, 279, 77, 189, 261,
  101, 120, 269, 110, 270, 233, 156, 302, 192, 251, 282, 119,
  45, 126, 230, 121, 193, 254, 256, 14, 127, 236, 12, 139,
  298, 175, 30, 248, 136, 79, 262, 94, 53, 125, 118, 103,
  48, 144, 202, 80, 122, 292, 158, 98, 214, 153, 113, 109,
  247, 274, 57, 271, 239, 82, 161, 168, 148, 105, 299, 141,
  166, 180, 170, 147, 245, 111, 206, 278, 135, 86, 116, 178,
  134, 216, 88, 296, 124, 234, 146, 187, 181, 92, 264, 138,
  210, 288, 222, 150, 195, 100, 284, 71, 304, 107, 13, 112,
  204, 215, 228, 128, 70, 142, 152, 69, 184, 212, 66, 63,
  54, 305, 90, 81, 78, 221, 249, 75, 281, 2, 74, 16,
  205, 218, 229, 32, 131, 37, 289, 73, 149, 44, 238, 283,
  211, 145, 223, 6, 169, 52, 252, 246, 287, 199, 20, 297,
  56, 217, 10, 255, 28, 58, 9, 155, 227, 33, 188, 286,
  263, 253, 267, 3, 294, 39, 285, 265, 272, 62, 194, 162,
  87, 159, 186, 35, 31, 280, 219, 46, 275, 301, 22, 64,
  231, 89, 225, 174, 4, 191, 123, 157, 38, 106, 276, 21,
  242, 140, 259, 208, 55, 72]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
def permV (i : I) : I := permTable.getD i.val 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
def permInv (i : I) : I := permInvTable.getD i.val 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
lemma perm_left : ∀ i, permInv (permV i) = i := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
lemma perm_right : ∀ i, permV (permInv i) = i := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
def equivV : I ≃ I := ⟨permV, permInv, perm_left, perm_right⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
def transA (i : I) : ℤ := (diagA i + 4*shiftB i) / diagA (permV i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
def transB (i : I) : ℤ := (shiftB i - transA i*shiftB (permV i)) / diagD (permV i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
def transC (i : I) : ℤ := 4*diagD i / diagA (permV i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
def transD (i : I) : ℤ := (diagD i - transC i*shiftB (permV i)) / diagD (permV i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
def transition (i : I) : Matrix (Fin 2) (Fin 2) ℤ := !![transA i,transB i;transC i,transD i]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
/-- Determinant, level, signed Jacobi data and the four integer multiplication identities. -/
lemma coset_data : ∀ (i : I),
    0 < diagA i ∧ 0 < diagD i ∧ diagA i * diagD i = 289 ∧
    transA i*transD i - transB i*transC i = 1 ∧ transC i % 4 = 0 ∧ transD i % 4 = 1 ∧
    (transC i = 4 ∨ transC i = 68 ∨ transC i = 1156) ∧
    ((transC i).gcd (transD i).natAbs = 1) ∧
    (if transC i = 68 then chi17 (transD i).natAbs else 1) = cosSign i * cosSign (permV i) ∧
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

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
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
end WeiHecke289
end

section
namespace WeiHecke289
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
lemma jacobi17 (z : ℤ) : jacobiSym z 17 = chi17 z := by
  have h₀ : 0 ≤ z%17 := by omega
  have h₁ : z%17 < 17 := by omega
  rw [jacobiSym.mod_left]
  unfold chi17
  change jacobiSym (z % 17) 17 = _
  generalize z % 17 = t at *
  interval_cases t <;> norm_num

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
lemma trans_jacobi (i : I) :
    jacobiSym (transC i) (transD i).natAbs = cosSign i * cosSign (permV i) := by
  obtain ⟨_,_,_,_,_,hd,hc,_,hs,_⟩ := coset_data i
  have h2 := (by decide +kernel : ∀ j : I, (2 : ℤ).gcd (transD j).natAbs = 1) i
  have h34 := (by decide +kernel : ∀ j : I, transC j = 1156 → (34 : ℤ).gcd (transD j).natAbs = 1) i
  have ho : Odd (transD i).natAbs := by
    rw [Nat.odd_iff]; omega
  rw [← hs]
  rcases hc with h|h|h <;> rw [h] <;> norm_num only [reduceCtorEq, ↓reduceIte]
  · exact jacobiSym.sq_one' (a := 2) h2
  · rw [show (68 : ℤ) = 2^2*17 by norm_num, jacobiSym.mul_left, jacobiSym.sq_one' h2, one_mul]
    change jacobiSym 17 (transD i).natAbs = chi17 (transD i).natAbs
    exact (jacobiSym.quadratic_reciprocity_one_mod_four (a := 17) (by decide) ho).trans (jacobi17 _)
  · exact jacobiSym.sq_one' (a := 34) (h34 h)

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

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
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
end WeiHecke289
end

section
namespace WeiHecke289
open Filter Topology Finset Complex UpperHalfPlane WeiLevelFour Matrix Matrix.SpecialLinearGroup ModularForm
open scoped Real MatrixGroups CongruenceSubgroup Manifold
noncomputable section

lemma packet_holo_upper {f : ℍ → ℂ} (hf : MDiff f)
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


def cuspScale (g : SL(2,ℤ)) (z : ℍ) : ℝ := ‖(g 1 0:ℂ)*(z:ℂ)+(g 1 1:ℂ)‖^(1/2:ℝ)
lemma cuspScale_nonneg (g : SL(2,ℤ)) (z : ℍ) : 0 ≤ cuspScale g z :=
  Real.rpow_nonneg (norm_nonneg _) _

structure Bound (k : ℕ) (f : ℍ → ℂ) : Prop where
  holo : MDiff f
  cusp (g : SL(2,ℤ)) : ∃ C T : ℝ, 0 ≤ C ∧ ∀ z : ℍ, T ≤ z.im →
    ‖f (g • z)‖ ≤ C*(cuspScale g z)^k

lemma Bound.const (c : ℂ) : Bound 0 (fun _ => c) := by
  refine ⟨mdifferentiable_const,fun _ => ⟨‖c‖,0,norm_nonneg _,fun _ _ => ?_⟩⟩
  simp
lemma Bound.zero (k : ℕ) : Bound k (fun _ => 0) := by
  refine ⟨mdifferentiable_const,fun _ => ⟨0,0,le_rfl,fun _ _ => ?_⟩⟩
  simp
lemma Bound.mul {k l : ℕ} {f h : ℍ → ℂ} (hf : Bound k f) (hh : Bound l h) :
    Bound (k+l) (fun z => f z*h z) := by
  refine ⟨fun z => (hf.holo z).mul (hh.holo z),fun g => ?_⟩
  obtain ⟨A,T,hA,ha⟩ := hf.cusp g
  obtain ⟨B,U,hB,hb⟩ := hh.cusp g
  refine ⟨A*B,max T U,mul_nonneg hA hB,fun z hz => ?_⟩
  rw [norm_mul,pow_add,mul_mul_mul_comm]
  exact mul_le_mul (ha z ((le_max_left ..).trans hz)) (hb z ((le_max_right ..).trans hz))
    (norm_nonneg _) (mul_nonneg hA (pow_nonneg (cuspScale_nonneg _ _) _))
lemma Bound.add {k : ℕ} {f h : ℍ → ℂ} (hf : Bound k f) (hh : Bound k h) :
    Bound k (fun z => f z+h z) := by
  refine ⟨fun z => (hf.holo z).add (hh.holo z),fun g => ?_⟩
  obtain ⟨A,T,hA,ha⟩ := hf.cusp g
  obtain ⟨B,U,hB,hb⟩ := hh.cusp g
  refine ⟨A+B,max T U,add_nonneg hA hB,fun z hz => ?_⟩
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (ha z ((le_max_left ..).trans hz)) (hb z ((le_max_right ..).trans hz)))
lemma Bound.pow {k : ℕ} {f : ℍ → ℂ} (hf : Bound k f) (n : ℕ) : Bound (n*k) (fun z => f z^n) := by
  induction n with
  | zero => simpa using Bound.const 1
  | succ n ih => simpa only [Nat.succ_mul,pow_succ] using ih.mul hf
lemma Bound.prod {ι : Type*} [DecidableEq ι] (s : Finset ι) {k : ℕ} (f : ι → ℍ → ℂ)
    (h : ∀ i ∈ s, Bound k (f i)) : Bound (s.card*k) (fun z => ∏ i ∈ s, f i z) := by
  induction s using Finset.induction_on with
  | empty => simpa using Bound.const 1
  | insert i s hi ih =>
    simpa only [card_insert_of_notMem hi,Nat.add_mul,one_mul,Nat.add_comm (s.card*k) k,prod_insert hi]
      using (h i (mem_insert_self ..)).mul (ih (fun j hj => h j (mem_insert_of_mem hj)))
lemma Bound.sum {ι : Type*} [DecidableEq ι] (s : Finset ι) {k : ℕ} (f : ι → ℍ → ℂ)
    (h : ∀ i ∈ s, Bound k (f i)) : Bound k (fun z => ∑ i ∈ s, f i z) := by
  induction s using Finset.induction_on with
  | empty => simpa using Bound.zero k
  | insert i s hi ih =>
    simpa only [sum_insert hi] using (h i (mem_insert_self ..)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))
lemma Bound.slash {f : ℍ → ℂ} (hf : Bound 1224 f) (g : SL(2,ℤ)) :
    IsBoundedAtImInfty (f ∣[(612:ℤ)] g) := by
  obtain ⟨C,T,hC,h⟩ := hf.cusp g
  apply isBoundedAtImInfty_slash_of_bound (A:=T) hC
  intro z hz
  specialize h z hz
  unfold cuspScale at h
  rw [←Real.rpow_natCast, ←Real.rpow_mul (norm_nonneg _)] at h
  convert h using 3 <;> norm_num
lemma bound_factor (P : Matrix (Fin 2) (Fin 2) ℤ) (ha : 0<P 0 0) (hd : 0<P 1 1) (hc : P 1 0=0)
    (b : Bool) : Bound 1 (fun z => (if b then B_fun else A_fun) (matAct P
      (by rw [Matrix.det_fin_two,hc]; simp; exact mul_pos ha hd) z)) := by
  refine ⟨?_,fun g => ?_⟩
  · cases b
    · exact packet_holo_upper mdiff_A_fun P ha hd hc
    · exact packet_holo_upper mdiff_B_fun P ha hd hc
  · obtain ⟨C,T,hC,_,h⟩ := upper_tri_factor_bound P ha hd hc b g
    exact ⟨C,T,hC,by simpa only [pow_one,cuspScale] using h⟩
end
end WeiHecke289
end

section
namespace WeiHecke289
open Finset Complex UpperHalfPlane WeiLevelFour Matrix Matrix.SpecialLinearGroup
open scoped Real MatrixGroups CongruenceSubgroup Manifold
noncomputable section
set_option maxHeartbeats 2000000 in
def permT (i : I) : I := if h : i.val < 289 then ⟨(i.val+1)%289, by omega⟩ else i
set_option maxHeartbeats 2000000 in
def invT (i : I) : I := if h : i.val < 289 then ⟨(i.val+288)%289, by omega⟩ else i
set_option maxHeartbeats 2000000 in
def equivT : I ≃ I := ⟨permT,invT,by decide +kernel,by decide +kernel⟩
set_option maxHeartbeats 2000000 in
def carryT (i : I) : ℕ := ((diagA i + shiftB i) / diagD i).toNat
set_option maxHeartbeats 2000000 in
lemma t_data : ∀ i : I,
    diagA (permT i) = diagA i ∧ diagD (permT i) = diagD i ∧ cosSign (permT i) = cosSign i ∧
    diagA i + shiftB i = shiftB (permT i) + diagD i * (carryT i : ℤ) := by decide +kernel


set_option maxHeartbeats 2000000 in
lemma theta_add_nat (f : ℍ → ℂ) (ht : ∀ z : ℍ, f (ModularGroup.T • z) = f z) (τ : ℍ) (n : ℕ) :
    f ⟨(τ : ℂ) + (n : ℂ), by simp [τ.im_pos]⟩ = f τ := by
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
    rw [hstep, ht]
    exact ih




set_option maxHeartbeats 2000000 in
def alpha (i : I) (z : ℍ) : ℂ :=
  (cosSign i:ℂ) / (denRoot i:ℂ) * A_fun (matAct (matP i) (det_P _) z)
set_option maxHeartbeats 2000000 in
def beta (i : I) (z : ℍ) : ℂ :=
  (B_fun (matAct (matP i) (det_P _) z) / (denRoot i:ℂ))^4
set_option maxHeartbeats 2000000 in
def jv (τ : ℍ) : ℂ := (4*(τ:ℂ)+1)^(1/2:ℂ)

set_option maxHeartbeats 2000000 in
lemma alpha_V (i : I) (z : ℍ) : alpha i (V_mat • z) = jv z * alpha (permV i) z := by
  rw [alpha,alpha,jv,matP_act,A_fun_Gamma0_4,multiplier]
  have hi : (denRoot i:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (denRoot_pos _).ne'
  have hj : (denRoot (permV i):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (denRoot_pos _).ne'
  rw [Int.cast_mul]
  rcases signs i with h|h <;> rw [h] <;> push_cast <;> field_simp <;> ring
set_option maxHeartbeats 2000000 in
lemma beta_V (i : I) (z : ℍ) : beta i (V_mat • z) = (jv z)^4 * beta (permV i) z := by
  have hi : (denRoot i:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (denRoot_pos _).ne'
  have hj : (denRoot (permV i):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (denRoot_pos _).ne'
  have hI : (-Complex.I)^4=1 := by rw [show (-Complex.I)^4=(Complex.I^2)^2 by ring,Complex.I_sq]; norm_num
  have hphase : ((-Complex.I)^(phi4 (liftV i)).val)^4=1 := by
    rw [←pow_mul,Nat.mul_comm,pow_mul,hI,one_pow]
  rw [beta,beta,jv,matP_act,B_fun_Gamma0_4,j_B,multiplier,Int.cast_mul]
  simp only [div_pow,mul_pow,hphase,one_mul]
  rcases signs i with h|h <;> rcases signs (permV i) with k|k <;>
    rw [h,k] <;> push_cast <;> field_simp <;> ring
set_option maxHeartbeats 2000000 in
lemma theta_T (i : I) (τ : ℍ) (f : ℍ → ℂ) (ht : ∀ z : ℍ, f (ModularGroup.T • z) = f z) :
    f (matAct (matP i) (det_P _) (ModularGroup.T • τ)) =
    f (matAct (matP (permT i)) (det_P _) τ) := by
  obtain ⟨ha,hd,hs,hb⟩ := t_data i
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
  rw [heq,theta_add_nat f ht]

set_option maxHeartbeats 2000000 in
lemma alpha_T (i : I) (z : ℍ) : alpha i (ModularGroup.T • z) = alpha (permT i) z := by
  obtain ⟨_,hd,hs,_⟩ := t_data i
  simp only [alpha,theta_T i z A_fun A_fun_T,denRoot,hd,hs]
set_option maxHeartbeats 2000000 in
lemma beta_T (i : I) (z : ℍ) : beta i (ModularGroup.T • z) = beta (permT i) z := by
  obtain ⟨_,hd,_,_⟩ := t_data i
  simp only [beta,theta_T i z B_fun B_fun_T,denRoot,hd]

end
end WeiHecke289
end

section
namespace WeiHecke289
open Finset Complex UpperHalfPlane WeiLevelFour Matrix Matrix.SpecialLinearGroup
open scoped Real MatrixGroups CongruenceSubgroup Manifold
noncomputable section

def normRow (b : I → ℂ) : ℂ := ∏ i, b i
def traceRow (a b : I → ℂ) : ℂ := ∑ i, a i^3 * ∏ j ∈ univ.erase i, b j

lemma normRow_perm (e : I ≃ I) (b : I → ℂ) : normRow (b ∘ e) = normRow b :=
  Equiv.prod_comp e b

lemma erased_perm (e : I ≃ I) (b : I → ℂ) (i : I) :
    (∏ j ∈ univ.erase i, b (e j)) = ∏ k ∈ univ.erase (e i), b k := by
  apply Finset.prod_bij (fun j _ => e j)
  · intro j hj
    exact mem_erase.mpr ⟨e.injective.ne (ne_of_mem_erase hj),mem_univ _⟩
  · intro j hj k hk hh; exact e.injective hh
  · intro k hk
    refine ⟨e.symm k,mem_erase.mpr ⟨?_,mem_univ _⟩,e.apply_symm_apply k⟩
    intro he
    exact ne_of_mem_erase hk ((e.apply_symm_apply k).symm.trans (congrArg e he))
  · intros; rfl

lemma traceRow_perm (e : I ≃ I) (a b : I → ℂ) : traceRow (a ∘ e) (b ∘ e) = traceRow a b := by
  simp only [traceRow,Function.comp_apply,erased_perm]
  exact Equiv.sum_comp e (fun i : I => a i^3 * ∏ j ∈ univ.erase i, b j)
lemma normRow_scale (v : ℂ) (b : I → ℂ) :
    normRow (fun i => v^4*b i) = v^1224*normRow b := by
  simp only [normRow,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,←pow_mul]
lemma traceRow_scale (v : ℂ) (a b : I → ℂ) :
    traceRow (fun i => v*a i) (fun i => v^4*b i) = v^1223*traceRow a b := by
  simp only [traceRow,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_erase_of_mem (mem_univ _),
    Finset.card_univ,Fintype.card_fin,←pow_mul,mul_pow, Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  change (v^3*a i^3)*(v^1220*_) = _
  ring

def normFun (z : ℍ) := normRow (fun i => beta i z)
def numFun (z : ℍ) := A_fun z * traceRow (fun i => alpha i z) (fun i => beta i z)
lemma normFun_V (z : ℍ) : normFun (V_mat • z) = jv z ^ 1224 * normFun z := by
  simp only [normFun,beta_V,normRow_scale]
  rw [show (fun i => beta (permV i) z) = (fun i => beta i z) ∘ equivV from rfl,normRow_perm]
lemma numFun_V (z : ℍ) : numFun (V_mat • z) = jv z ^ 1224 * numFun z := by
  simp only [numFun,alpha_V,beta_V,A_fun_V,traceRow_scale]
  rw [show (fun i => alpha (permV i) z) = (fun i => alpha i z) ∘ equivV from rfl,
    show (fun i => beta (permV i) z) = (fun i => beta i z) ∘ equivV from rfl,traceRow_perm]
  change jv z*A_fun z*(jv z^1223*_) = _
  ring
lemma normFun_T (z : ℍ) : normFun (ModularGroup.T • z) = normFun z := by
  simp only [normFun,beta_T]
  exact normRow_perm equivT (fun i => beta i z)
lemma numFun_T (z : ℍ) : numFun (ModularGroup.T • z) = numFun z := by
  simp only [numFun,alpha_T,beta_T,A_fun_T]
  exact congrArg (A_fun z * ·) (traceRow_perm equivT (fun i => alpha i z) (fun i => beta i z))

end
end WeiHecke289
end

section
namespace WeiHecke289
open Finset Complex UpperHalfPlane WeiLevelFour Matrix Matrix.SpecialLinearGroup ModularForm
open scoped Real MatrixGroups CongruenceSubgroup Manifold
noncomputable section

lemma bound_alpha (i : I) : Bound 1 (alpha i) :=
  (Bound.const ((cosSign i:ℂ)/(denRoot i:ℂ))).mul (bound_factor (matP i)
    (coset_data i).1 (coset_data i).2.1 rfl false)
lemma bound_beta (i : I) : Bound 4 (beta i) := by
  have h := ((bound_factor (matP i) (coset_data i).1 (coset_data i).2.1 rfl true).mul
    (Bound.const ((denRoot i:ℂ))⁻¹)).pow 4
  change Bound 4 (fun z => (B_fun (matAct (matP i) (det_P _) z) / (denRoot i:ℂ))^4)
  simpa only [div_eq_mul_inv,↓reduceIte] using h
lemma bound_thetaA : Bound 1 A_fun := by
  have h := bound_factor (1:Matrix (Fin 2) (Fin 2) ℤ) (by decide) (by decide) (by decide) false
  have hh (z : ℍ) (hdet : 0 < (1:Matrix (Fin 2) (Fin 2) ℤ).det) : matAct 1 hdet z = z := by
    ext; simp [matAct]
  simpa only [Bool.false_eq_true,↓reduceIte,hh] using h
lemma bound_normFun : Bound 1224 normFun := by
  have h := Bound.prod univ beta (fun i _ => bound_beta i)
  simp only [card_univ,Fintype.card_fin] at h
  exact h
lemma bound_numFun : Bound 1224 numFun := by
  apply bound_thetaA.mul (l:=1223)
  apply Bound.sum univ
  intro i _
  have hb := Bound.prod (univ.erase i) beta (fun j _ => bound_beta j)
  have hc : (univ.erase i).card*4 = 1220 := by simp
  rw [hc] at hb
  exact ((bound_alpha i).pow 3).mul hb

lemma jv_weight (z : ℍ) : jv z ^ 1224 = (4*(z:ℂ)+1)^(612:ℤ) := by
  have hn : (4:ℂ)*z+1 ≠ 0 := by
    intro h; have hh := congrArg Complex.im h; simp at hh; linarith [z.im_pos]
  change ((4*(z:ℂ)+1)^(1/2:ℂ))^1224 = _
  rw [show 1224=2*612 by decide,pow_mul,cpow_half_sq hn]
  norm_cast
def normForm : ModularForm Γ₀4 612 :=
  mkModularForm_Gamma04 ⟨306,rfl⟩ normFun normFun_T
    (fun z => by rw [normFun_V,jv_weight]) bound_normFun.holo bound_normFun.slash
def numForm : ModularForm Γ₀4 612 :=
  mkModularForm_Gamma04 ⟨306,rfl⟩ numFun numFun_T
    (fun z => by rw [numFun_V,jv_weight]) bound_numFun.holo bound_numFun.slash

end
end WeiHecke289
end

section
namespace WeiLevelFour
open Finset PowerSeries Complex UpperHalfPlane Filter Topology Asymptotics
open Matrix Matrix.SpecialLinearGroup ModularForm
open scoped Real MatrixGroups CongruenceSubgroup Manifold BigOperators
noncomputable section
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


end
end WeiLevelFour
end

section
namespace WeiHecke289
open Finset Complex UpperHalfPlane WeiLevelFour
open scoped Real BigOperators
noncomputable section

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
def zeta : ℂ := Complex.exp (2*(Real.pi:ℂ)*Complex.I/17)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
def cyc (z : ℂ) : ℂ := (1)*z^0 + (1)*z^1 + (1)*z^2 + (1)*z^3 + (1)*z^4 + (1)*z^5 + (1)*z^6 + (1)*z^7 + (1)*z^8 + (1)*z^9 + (1)*z^10 + (1)*z^11 + (1)*z^12 + (1)*z^13 + (1)*z^14 + (1)*z^15 + (1)*z^16
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
def gaussPoly (z : ℂ) : ℂ := (1)*z^1 + (1)*z^2 + (-1)*z^3 + (1)*z^4 + (-1)*z^5 + (-1)*z^6 + (-1)*z^7 + (1)*z^8 + (1)*z^9 + (-1)*z^10 + (-1)*z^11 + (-1)*z^12 + (1)*z^13 + (-1)*z^14 + (1)*z^15 + (1)*z^16

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
lemma gauss_orbit (r : Fin 17) (x : ℂ) :
    (∑ a : Fin 17, (chi17 (a.val:ℤ):ℂ)*x^((a.val*r.val)%17)) =
       (chi17 (r.val:ℤ):ℂ)*gaussPoly x := by
  fin_cases r <;> norm_num [Fin.sum_univ_succ,chi17,gaussPoly] <;> ring

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
lemma zeta17 : zeta^17 = 1 := by
  unfold zeta
  rw [← Complex.exp_nat_mul]
  push_cast
  convert Complex.exp_two_pi_mul_I using 2 <;> ring

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
lemma zeta_mod (k : ℕ) : zeta^k = zeta^(k%17) := by
  conv_lhs => rw [← Nat.div_add_mod k 17, pow_add, pow_mul, zeta17, one_pow, one_mul]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
lemma cyc_zero : cyc zeta = 0 := by
  have h := roots_of_unity_sum 17 (by decide) 1
  change (∑ b : Fin 17, zeta^(b.val*1)) = _ at h
  simpa [Fin.sum_univ_succ,cyc, add_assoc, add_comm, add_left_comm] using h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
lemma gauss_sq : gaussPoly zeta ^ 2 = 17 := by
  have h := cyc_zero
  unfold cyc at h
  unfold gaussPoly
  linear_combination ((-17)*zeta^0 + (17)*zeta^1 + (1)*zeta^2 + (1)*zeta^3 + (-3)*zeta^4 + (1)*zeta^5 + (1)*zeta^6 + (-7)*zeta^7 + (5)*zeta^8 + (1)*zeta^9 + (5)*zeta^10 + (-7)*zeta^11 + (1)*zeta^12 + (1)*zeta^13 + (-3)*zeta^14 + (1)*zeta^15 + (1)*zeta^16) * h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
lemma zeta_re (k : ℕ) : (zeta^k).re = Real.cos (2*Real.pi*k/17) := by
  unfold zeta
  rw [← Complex.exp_nat_mul]
  have he : (k:ℂ)*(2*(Real.pi:ℂ)*Complex.I/17) =
      ((2*Real.pi*k/17:ℝ):ℂ)*Complex.I := by push_cast; ring
  rw [he, Complex.exp_re]
  simp [Complex.mul_re,Complex.mul_im]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
lemma gauss_pos : 0 < (gaussPoly zeta).re := by
  have h1 : gaussPoly zeta = 1+2*(zeta^1+zeta^2+zeta^4+zeta^8+zeta^9+zeta^13+zeta^15+zeta^16) := by
    have hf := cyc_zero
    unfold cyc at hf
    unfold gaussPoly
    linear_combination -hf
  have hp := Real.pi_pos
  have hpair (k : ℕ) (hk : k ≤ 17) : (zeta^(17-k)).re = (zeta^k).re := by
    simp only [zeta_re]
    rw [Nat.cast_sub hk]
    push_cast
    rw [show 2*Real.pi*(17-(k:ℝ))/17 = 2*Real.pi-2*Real.pi*k/17 by ring, Real.cos_two_pi_sub]
  have hhalf (k : ℕ) (hk : k ≤ 2) : 1/2 < Real.cos (2*Real.pi*k/17) := by
    rw [←Real.cos_pi_div_three]
    have hkle : (k:ℝ) ≤ 2 := by exact_mod_cast hk
    have hk0 : (0:ℝ) ≤ k := by positivity
    apply Real.strictAntiOn_cos
    · constructor <;> nlinarith
    · constructor <;> nlinarith
    · nlinarith
  have h4 : 0 < Real.cos (2*Real.pi*(4:ℕ)/17) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> push_cast <;> linarith
  have h8 := Real.neg_one_le_cos (2*Real.pi*(8:ℕ)/17)
  rw [h1]
  simp only [Complex.add_re,Complex.one_re,Complex.mul_re,Complex.re_ofNat,Complex.im_ofNat,zero_mul,sub_zero]
  rw [show (zeta^9).re=(zeta^8).re from hpair 8 (by decide),
      show (zeta^13).re=(zeta^4).re from hpair 4 (by decide),
      show (zeta^15).re=(zeta^2).re from hpair 2 (by decide),
      show (zeta^16).re=(zeta^1).re from hpair 1 (by decide)]
  simp only [zeta_re]
  linarith [hhalf 1 (by decide),hhalf 2 (by decide)]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
lemma gauss_value : gaussPoly zeta = (Real.sqrt 17 : ℂ) := by
  have hs : (Real.sqrt 17 : ℂ)^2 = 17 := by rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]; norm_num
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ (gauss_sq.trans hs.symm) with h|h
  · exact h
  · have hh := gauss_pos
    rw [h,Complex.neg_re,Complex.ofReal_re] at hh
    linarith [Real.sqrt_nonneg 17]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
lemma gauss_twist (n : ℕ) :
    (∑ a : Fin 17, (chi17 (a.val:ℤ):ℂ)*zeta^(a.val*n)) =
      (jacobiSym (n:ℤ) 17 : ℂ) * (Real.sqrt 17 : ℂ) := by
  let r : Fin 17 := ⟨n%17,by omega⟩
  have hχ : chi17 (r.val:ℤ) = chi17 (n:ℤ) := by simp [r,chi17,Int.natCast_emod]
  rw [jacobi17, ← hχ, ← gauss_value, ← gauss_orbit r]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [zeta_mod (a.val*n)]
  congr 2
  simp [r,Nat.mul_mod]
end
end WeiHecke289
end

section
namespace WeiHecke289
open PowerSeries Finset Complex
noncomputable section
def EvalAt (x : ℂ) (s : PowerSeries ℂ) (v : ℂ) : Prop :=
  HasSum (fun n => coeff n s*x^n) v
lemma EvalAt.const (x c : ℂ) : EvalAt x (C c) c := by
  have h : HasSum (fun n : ℕ => coeff n (C c)*x^n) (coeff 0 (C c)*x^0) := by
    apply hasSum_single 0
    intro n hn
    simp [coeff_C,hn]
  simpa [EvalAt,coeff_C] using h
lemma EvalAt.add {x a b : ℂ} {f g : PowerSeries ℂ} (hf : EvalAt x f a) (hg : EvalAt x g b) :
    EvalAt x (f+g) (a+b) := by
  unfold EvalAt at *
  simpa only [map_add,add_mul] using HasSum.add hf hg
lemma EvalAt.mul {x a b : ℂ} {f g : PowerSeries ℂ} (hf : EvalAt x f a) (hg : EvalAt x g b) :
    EvalAt x (f*g) (a*b) := by
  let u := fun n : ℕ => coeff n f*x^n
  let v := fun n : ℕ => coeff n g*x^n
  have hu : HasSum u a := hf
  have hv : HasSum v b := hg
  have hp : Summable (fun ij : ℕ × ℕ => u ij.1*v ij.2) :=
    summable_mul_of_summable_norm hu.summable.norm hv.summable.norm
  have h := (summable_sum_mul_antidiagonal_of_summable_mul hp).hasSum
  rw [← hu.summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal hv.summable hp,hu.tsum_eq,hv.tsum_eq] at h
  apply h.congr_fun
  intro n
  rw [coeff_mul,sum_mul]
  apply sum_congr rfl
  intro ij hij
  rw [←HasAntidiagonal.mem_antidiagonal.mp hij,pow_add]
  dsimp [u,v]; ring
lemma EvalAt.pow {x v : ℂ} {f : PowerSeries ℂ} (h : EvalAt x f v) (n : ℕ) : EvalAt x (f^n) (v^n) := by
  induction n with
  | zero => simpa using EvalAt.const x 1
  | succ n ih => simpa only [pow_succ] using ih.mul h
lemma EvalAt.sum {ι : Type*} [DecidableEq ι] {x : ℂ} (s : Finset ι) (F : ι → PowerSeries ℂ)
    (v : ι → ℂ) (h : ∀ i ∈ s, EvalAt x (F i) (v i)) : EvalAt x (∑ i ∈ s,F i) (∑ i ∈ s,v i) := by
  induction s using Finset.induction_on with
  | empty => simpa using EvalAt.const x 0
  | insert i s hi ih =>
    simpa only [sum_insert hi] using (h i (mem_insert_self ..)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))
lemma EvalAt.prod {ι : Type*} [DecidableEq ι] {x : ℂ} (s : Finset ι) (F : ι → PowerSeries ℂ)
    (v : ι → ℂ) (h : ∀ i ∈ s, EvalAt x (F i) (v i)) : EvalAt x (∏ i ∈ s,F i) (∏ i ∈ s,v i) := by
  induction s using Finset.induction_on with
  | empty => simpa using EvalAt.const x 1
  | insert i s hi ih =>
    simpa only [prod_insert hi] using (h i (mem_insert_self ..)).mul (ih (fun j hj => h j (mem_insert_of_mem hj)))
def twistMap (d : ℕ) (hd : 0 < d) (w : ℂ) : PowerSeries ℂ →+* PowerSeries ℂ :=
  (expand d hd.ne').toRingHom.comp (rescale w)
lemma EvalAt.twist {x w a : ℂ} {f : PowerSeries ℂ} (d : ℕ) (hd : 0 < d)
    (h : EvalAt (w*x^d) f a) : EvalAt x (twistMap d hd w f) a := by
  have hinj : Function.Injective (fun n : ℕ => d*n) := fun _ _ he => Nat.eq_of_mul_eq_mul_left hd he
  unfold EvalAt
  apply (Function.Injective.hasSum_iff hinj (fun n hn => ?_)).mp
  · apply h.congr_fun
    intro k
    simp only [Function.comp_apply,twistMap,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe,PowerSeries.coeff_expand,if_pos (dvd_mul_right d k),Nat.mul_div_cancel_left _ hd,
      coeff_rescale,mul_pow,pow_mul]
    ring
  · have hnd : ¬ d ∣ n := by rintro ⟨k,rfl⟩; exact hn ⟨k,rfl⟩
    simp [twistMap,PowerSeries.coeff_expand,hnd]

end
end WeiHecke289
end

section
namespace WeiHecke289
open PowerSeries Finset Complex UpperHalfPlane WeiLevelFour WeiMod19
open scoped Real
noncomputable section
set_option maxHeartbeats 2000000 in
def lowIdx (b : Fin 289) : I := Fin.castAdd 17 b
set_option maxHeartbeats 2000000 in
def midIdx (a : Fin 16) : I := Fin.natAdd 289 a.castSucc
set_option maxHeartbeats 2000000 in
def topIdx : I := Fin.natAdd 289 (Fin.last 16)
set_option maxHeartbeats 2000000 in
lemma split_indices {R : Type*} [AddCommMonoid R] (f : I → R) :
    ∑ i, f i = (∑ b : Fin 289, f (lowIdx b)) + (∑ a : Fin 16, f (midIdx a)) + f topIdx := by
  rw [Fin.sum_univ_add (a := 289) (b := 17) f,
    Fin.sum_univ_castSucc (fun a : Fin 17 => f (Fin.natAdd 289 a)), add_assoc]
  rfl
set_option maxHeartbeats 2000000 in
lemma lowData : ∀ b : Fin 289, diagA (lowIdx b) = 1 ∧ shiftB (lowIdx b) = b.val ∧
    diagD (lowIdx b) = 289 ∧ cosSign (lowIdx b) = 1 := by decide +kernel
set_option maxHeartbeats 2000000 in
lemma midData (a : Fin 16) : diagA (midIdx a) = 17 ∧ shiftB (midIdx a) = a.succ.val ∧
    diagD (midIdx a) = 17 ∧ cosSign (midIdx a) = chi17 a.succ.val := by
  exact (by decide +kernel : ∀ a : Fin 16, diagA (midIdx a) = 17 ∧ shiftB (midIdx a) = a.succ.val ∧
     diagD (midIdx a) = 17 ∧ cosSign (midIdx a) = chi17 a.succ.val) a
set_option maxHeartbeats 2000000 in
lemma topData : diagA topIdx = 289 ∧ shiftB topIdx = 0 ∧ diagD topIdx = 1 ∧ cosSign topIdx = 1 := by decide +kernel


set_option maxHeartbeats 2000000 in
def mult (i : I) : ℕ := (diagA i).toNat^2
set_option maxHeartbeats 2000000 in
lemma mult_pos (i : I) : 0 < mult i := by
  have h := (coset_data i).1
  exact pow_pos (by omega) _
set_option maxHeartbeats 2000000 in
def phase (d : ℤ) : ℂ := Complex.exp (2*(Real.pi:ℂ)*Complex.I/(d:ℂ))
set_option maxHeartbeats 2000000 in
def rot (i : I) : ℂ := phase (diagD i)^(shiftB i).toNat
set_option maxHeartbeats 2000000 in
def orbitMap (i : I) := twistMap (mult i) (mult_pos i) (rot i)
set_option maxHeartbeats 2000000 in
lemma qParam_orbit (i : I) (z : ℍ) :
    Function.Periodic.qParam (1:ℝ) (matAct (matP i) (det_P _) z:ℂ) =
    rot i * (Function.Periodic.qParam (289:ℝ) (z:ℂ))^(mult i) := by
  have hshift : 0 ≤ shiftB i := (by decide +kernel : ∀ j : I, 0 ≤ shiftB j) i
  have hs : ((shiftB i).toNat:ℂ) = (shiftB i:ℂ) := by exact_mod_cast Int.toNat_of_nonneg hshift
  have ha : ((diagA i).toNat:ℂ) = (diagA i:ℂ) := by exact_mod_cast Int.toNat_of_nonneg (coset_data i).1.le
  have hd : (diagD i:ℂ) ≠ 0 := Int.cast_ne_zero.mpr (coset_data i).2.1.ne'
  have hh : (diagA i:ℂ)*(diagD i:ℂ)=289 := by exact_mod_cast (coset_data i).2.2.1
  rw [rot,phase,Function.Periodic.qParam,Function.Periodic.qParam,←Complex.exp_nat_mul,
    ←Complex.exp_nat_mul,←Complex.exp_add,matP_coe]
  congr 1
  simp only [mult,Nat.cast_pow,hs,ha,Complex.ofReal_one,Complex.ofReal_ofNat,div_one]
  field_simp
  linear_combination - (z:ℂ)*(diagA i:ℂ)*hh

set_option maxHeartbeats 2000000 in
def blend (i : I) (f : PowerSeries ℂ) : PowerSeries ℂ := C ((cosSign i:ℂ)*(denRoot i:ℂ)) * orbitMap i f
set_option maxHeartbeats 2000000 in
def formalTrace (f : PowerSeries ℂ) := ∑ i, blend i f
set_option maxHeartbeats 2000000 in
lemma coeff_blend (i : I) (f : PowerSeries ℂ) (n : ℕ) :
    coeff n (blend i f) = if mult i ∣ n then
      ((cosSign i:ℂ)*(denRoot i:ℂ))*(rot i ^ (n/mult i) * coeff (n/mult i) f) else 0 := by
  rw [blend,coeff_C_mul,orbitMap,twistMap,RingHom.comp_apply]
  change _ * coeff n (expand _ _ (rescale _ f)) = _
  rw [coeff_expand]
  split_ifs <;> simp [coeff_rescale]

set_option maxHeartbeats 2000000 in
lemma low_trace (f : PowerSeries ℂ) (n : ℕ) :
    (∑ b : Fin 289,coeff n (blend (lowIdx b) f)) =
      (if 289 ∣ n then 4913*coeff n f else 0) := by
  have h (b : Fin 289) : coeff n (blend (lowIdx b) f) =
      (17*coeff n f) * phase 289 ^ (b.val*n) := by
    obtain ⟨ha,hb,hd,hs⟩ := lowData b
    simp only [coeff_blend,mult,rot,denRoot,ha,hb,hd,hs]
    norm_num [←pow_mul]
    ring
  simp_rw [h]
  rw [←Finset.mul_sum]
  have hh := roots_of_unity_sum 289 (by decide) n
  have he : phase 289 = Complex.exp (2*(Real.pi:ℂ)*Complex.I/((289:ℕ):ℂ)) := by norm_num [phase]
  rw [he,hh]
  split_ifs <;> norm_num <;> ring

set_option maxHeartbeats 2000000 in
lemma mid_trace (f : PowerSeries ℂ) (n : ℕ) :
    (∑ a : Fin 16,coeff n (blend (midIdx a) f)) =
      (if 289 ∣ n then 17*(jacobiSym ((n/289:ℕ):ℤ) 17:ℂ)*coeff (n/289) f else 0) := by
  have h (a : Fin 16) : coeff n (blend (midIdx a) f) =
      if 289 ∣ n then ((Real.sqrt 17:ℂ)*coeff (n/289) f) *
        ((chi17 (a.succ.val:ℤ):ℂ)*zeta^(a.succ.val*(n/289))) else 0 := by
    obtain ⟨ha,hb,hd,hs⟩ := midData a
    simp only [coeff_blend,mult,rot,denRoot,ha,hb,hd,hs]
    rw [show (17:ℤ).toNat^2=289 by decide]
    norm_num [phase,zeta,←pow_mul]
    split_ifs <;> ring
  simp_rw [h]
  by_cases hd : 289 ∣ n
  · simp only [if_pos hd]
    rw [← Finset.mul_sum]
    have hz : (Real.sqrt 17:ℂ)^2=17 := by rw [←Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]; norm_num
    have hh' := gauss_twist (n/289)
    rw [Fin.sum_univ_succ] at hh'
    have h0 : chi17 0=0 := by decide
    simp only [Fin.val_zero,Nat.cast_zero,h0,Int.cast_zero,zero_mul,zero_add] at hh'
    rw [hh']
    linear_combination (coeff (n/289) f * (jacobiSym ((n/289:ℕ):ℤ) 17:ℂ))*hz
  · simp [hd]
set_option maxHeartbeats 2000000 in
lemma top_trace (f : PowerSeries ℂ) (n : ℕ) :
    coeff n (blend topIdx f) = if 83521 ∣ n then coeff (n/83521) f else 0 := by
  obtain ⟨ha,hb,hd,hs⟩ := topData
  simp only [coeff_blend,mult,rot,denRoot,ha,hb,hd,hs]
  rw [show (289:ℤ).toNat^2=83521 by decide]
  norm_num
set_option maxHeartbeats 2000000 in
lemma trace_series : formalTrace (liftSeries ℂ zF) = expand 289 (by decide) (liftSeries ℂ zHecke) := by
  ext n
  rw [formalTrace,map_sum,split_indices,low_trace,mid_trace,top_trace,coeff_expand]
  by_cases h : 289 ∣ n
  · obtain ⟨k,rfl⟩ := h
    have hh : 83521 ∣ 289*k ↔ 289 ∣ k := by omega
    have hi : 289*k/83521=k/289 := by omega
    simp only [dvd_mul_right,if_true,Nat.mul_div_cancel_left _ (by decide : 0<289),hh,hi,
      liftSeries,coeff_map,zHecke,coeff_mk,Int.coe_castRingHom,Int.cast_add,Int.cast_mul,Int.cast_ofNat,apply_ite]
    split_ifs <;> simp
  · have h' : ¬83521 ∣ n := by omega
    simp [h,h']

end
end WeiHecke289
end

section
namespace WeiHecke289
open PowerSeries Finset Complex UpperHalfPlane WeiLevelFour WeiMod19 ModularForm
open scoped Real MatrixGroups CongruenceSubgroup Manifold
noncomputable section
abbrev qN (z : ℍ) := Function.Periodic.qParam (289:ℝ) (z:ℂ)
abbrev wide : PowerSeries ℂ →+* PowerSeries ℂ := (expand 289 (by decide)).toRingHom
abbrev zAC := liftSeries ℂ zA
abbrev zBC := liftSeries ℂ zB

lemma wide_param (z : ℍ) : Function.Periodic.qParam 1 (z:ℂ) = (qN z)^289 := by
  simp only [qN,Function.Periodic.qParam,Complex.ofReal_one,div_one,←Complex.exp_nat_mul]
  congr 1
  push_cast; ring
lemma eval_wide {s : PowerSeries ℂ} {v : ℂ} (z : ℍ)
    (h : EvalAt (Function.Periodic.qParam 1 (z:ℂ)) s v) : EvalAt (qN z) (wide s) v := by
  have hh : EvalAt (1*(qN z)^289) s v := by simpa only [one_mul,←wide_param] using h
  simpa only [twistMap,RingHom.comp_apply,rescale_one,RingHom.id_apply] using
    EvalAt.twist 289 (by decide) hh

lemma eval_thetaA (z : ℍ) : EvalAt (Function.Periodic.qParam 1 (z:ℂ)) zAC (A_fun z) := by
  simpa only [EvalAt,zAC,liftSeries,coeff_map,zA,coeff_mk,Int.coe_castRingHom,smul_eq_mul] using A_fun_hasSum z
lemma eval_thetaB (z : ℍ) : EvalAt (Function.Periodic.qParam 1 (z:ℂ)) zBC (B_fun z) := by
  simpa only [EvalAt,zBC,liftSeries,coeff_map,zB,coeff_mk,Int.coe_castRingHom,smul_eq_mul] using B_fun_hasSum z
def alphaPS (i : I) := C ((cosSign i:ℂ)/(denRoot i:ℂ))*orbitMap i zAC
def betaPS (i : I) := (C ((denRoot i:ℂ)⁻¹)*orbitMap i zBC)^4
lemma alpha_rep (z : ℍ) (i : I) : EvalAt (qN z) (alphaPS i) (alpha i z) := by
  have hh := eval_thetaA (matAct (matP i) (det_P _) z)
  rw [qParam_orbit] at hh
  exact (EvalAt.const _ _).mul (EvalAt.twist _ _ hh)
lemma beta_rep (z : ℍ) (i : I) : EvalAt (qN z) (betaPS i) (beta i z) := by
  have hh := eval_thetaB (matAct (matP i) (det_P _) z)
  rw [qParam_orbit] at hh
  unfold beta betaPS
  rw [div_eq_inv_mul]
  exact ((EvalAt.const _ _).mul (EvalAt.twist _ _ hh)).pow 4

def normPS := ∏ i, betaPS i
def numPS := wide zAC * ∑ i, alphaPS i ^3 * ∏ j ∈ univ.erase i,betaPS j

lemma norm_rep (z : ℍ) : EvalAt (qN z) normPS (normForm z) :=
  EvalAt.prod univ betaPS (fun i => beta i z) (fun i _ => beta_rep z i)
lemma num_rep (z : ℍ) : EvalAt (qN z) numPS (numForm z) :=
  (eval_wide z (eval_thetaA z)).mul (EvalAt.sum univ _ _ fun i _ =>
    ((alpha_rep z i).pow 3).mul (EvalAt.prod (univ.erase i) betaPS _ fun j _ => beta_rep z j))

lemma wide_inj : Function.Injective wide := by
  intro f g h
  ext n
  have hh := congrArg (coeff (289*n)) h
  simpa only [wide,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,coeff_expand,if_pos (dvd_mul_right 289 n),
    Nat.mul_div_cancel_left _ (by decide : 0<289)] using hh
lemma identify {k : ℤ} (f : ModularForm Γ₀4 k) (s : PowerSeries ℂ)
    (h : ∀ z, EvalAt (qN z) s (f z)) : s = wide (qExpansion 1 f) := by
  have hp : (289:ℝ) ∈ Γ₀4.strictPeriods := by
    simpa using Γ₀4.strictPeriods.nsmul_mem one_mem_strictPeriods_Gamma04 289
  have hw (z : ℍ) : EvalAt (qN z) (wide (qExpansion 1 f)) (f z) :=
    eval_wide z (by simpa only [EvalAt,smul_eq_mul] using
      ModularForm.hasSum_qExpansion (f:=f) one_pos one_mem_strictPeriods_Gamma04 z)
  have hu (v : PowerSeries ℂ) (hv : ∀ z, EvalAt (qN z) v (f z)) (n : ℕ) :
      coeff n v = coeff n (qExpansion 289 f) :=
    ModularFormClass.qExpansion_coeff_unique (by norm_num : (0:ℝ)<289) hp
      (fun z => by simpa only [EvalAt,qN,smul_eq_mul] using hv z) n
  ext n; exact (hu _ h n).trans (hu _ hw n).symm

lemma alpha_cube (i : I) : alphaPS i^3 = betaPS i * blend i (liftSeries ℂ zF) := by
  have spec := congrArg (fun f => orbitMap i (liftSeries ℂ f)) zF_spec
  simp only [map_mul,map_pow] at spec
  have hc : ((cosSign i:ℂ)/(denRoot i:ℂ))^3 = ((denRoot i:ℂ)⁻¹)^4*((cosSign i:ℂ)*(denRoot i:ℂ)) := by
    have h0 := Complex.ofReal_ne_zero.mpr (denRoot_pos i).ne'
    rcases signs i with h|h <;> rw [h] <;> push_cast <;> field_simp
  simp only [alphaPS,betaPS,blend,mul_pow,←map_pow]
  rw [hc,map_mul]
  simp only [map_pow]
  rw [←spec]
  ring

lemma numerator_series : numPS = normPS * wide (zAC * liftSeries ℂ zHecke) := by
  unfold numPS
  simp_rw [alpha_cube]
  have he (i : I) : (betaPS i*blend i (liftSeries ℂ zF))*(∏ j ∈ univ.erase i,betaPS j) =
      normPS*blend i (liftSeries ℂ zF) := by
    rw [mul_right_comm,Finset.mul_prod_erase _ _ (mem_univ i)]; rfl
  rw [Finset.sum_congr rfl (fun i _ => he i),←mul_sum,map_mul]
  change wide zAC*(normPS*formalTrace (liftSeries ℂ zF)) = _
  rw [trace_series]
  change wide zAC*(normPS*wide (liftSeries ℂ zHecke)) = _
  ring

lemma norm_zero_unit : constantCoeff normPS ≠ 0 := by
  change constantCoeff (∏ i, betaPS i) ≠ 0
  rw [map_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  have hB : constantCoeff zBC=1 := by rw [←coeff_zero_eq_constantCoeff_apply,zBC,liftSeries,coeff_map,coeff_zero_eq_constantCoeff_apply,const_zB,map_one]
  have hr : constantCoeff (rescale (rot i) zBC) = 1 := by rw [←coeff_zero_eq_constantCoeff_apply,coeff_rescale,pow_zero,one_mul,coeff_zero_eq_constantCoeff_apply,hB]
  simp [betaPS,orbitMap,twistMap,constantCoeff_expand,hr,(denRoot_pos i).ne']

theorem qexp_hecke : qExpansion 1 numForm = qExpansion 1 normForm * (zAC * liftSeries ℂ zHecke) := by
  apply wide_inj
  rw [map_mul,←identify numForm numPS num_rep,←identify normForm normPS norm_rep,numerator_series]
lemma qexp_norm_ne : qExpansion 1 normForm ≠ 0 := by
  intro h
  have hz := identify normForm normPS norm_rep
  rw [h,map_zero] at hz
  simpa [hz] using norm_zero_unit

end
end WeiHecke289
end

section
namespace WeiLevelFour
open Complex UpperHalfPlane Filter Topology Asymptotics Matrix Matrix.SpecialLinearGroup ModularForm
open scoped Real MatrixGroups CongruenceSubgroup Manifold
noncomputable section
lemma weight1802_decay {f : ModularForm Γ₀4 1802}
    (h0 : ∀ n ≤ 901, (qExpansion 1 f).coeff n = 0) :
    (f : ℍ → ℂ) =O[atImInfty] fun τ : ℍ => Real.exp (-2 * π * 902 * τ.im) := by
  have hf := ModularForm.hasSum_qExpansion (f := f) one_pos one_mem_strictPeriods_Gamma04
  have hts : ∀ τ : ℍ, f τ = Function.Periodic.qParam 1 τ ^ 902 *
      ∑' m : ℕ, (qExpansion 1 f).coeff (m + 902) * Function.Periodic.qParam 1 τ ^ m := by
    intro τ
    have hsum := (hasSum_nat_add_iff' 902).mpr (hf τ)
    have hz : ∑ i ∈ Finset.range 902, (qExpansion 1 f).coeff i * Function.Periodic.qParam 1 τ ^ i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [h0 i (by rw [Finset.mem_range] at hi; omega), zero_mul]
    rw [hz, sub_zero] at hsum
    rw [← hsum.tsum_eq]
    have hs5 : Summable (fun m : ℕ => (qExpansion 1 f).coeff (m + 902) * Function.Periodic.qParam 1 τ ^ m) := by
      have hq : ‖Function.Periodic.qParam 1 τ‖ < 1 := Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos
      have hsum_cf := (UpperHalfPlane.hasSum_qExpansion_of_norm_lt one_pos
        (SlashInvariantFormClass.periodic_comp_ofComplex f one_mem_strictPeriods_Gamma04)
        f.holo' (ModularFormClass.bdd_at_infty f) hq).summable
      rw [← summable_nat_add_iff 902] at hsum_cf
      have hq1 : Function.Periodic.qParam 1 τ ≠ 0 := by
        simp [Function.Periodic.qParam, Complex.exp_ne_zero]
      have hs' := hsum_cf.mul_left ((Function.Periodic.qParam 1 τ ^ 902)⁻¹)
      refine hs'.congr fun m => ?_
      simp only [smul_eq_mul, pow_add]
      field_simp [hq1]
    rw [← hs5.tsum_mul_left]
    refine tsum_congr fun m => ?_
    rw [pow_add]
    ring
  have hqhalf : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hsum_half : Summable (fun m : ℕ => ‖(qExpansion 1 f).coeff (m + 902)‖ * (1 / 2 : ℝ) ^ m) := by
    have hs := (UpperHalfPlane.hasSum_qExpansion_of_norm_lt one_pos
      (SlashInvariantFormClass.periodic_comp_ofComplex f one_mem_strictPeriods_Gamma04)
      f.holo' (ModularFormClass.bdd_at_infty f) hqhalf).summable.norm
    rw [← summable_nat_add_iff 902] at hs
    have hs2 := hs.mul_left ((2 : ℝ) ^ 902)
    refine hs2.congr fun m => ?_
    simp only [smul_eq_mul, norm_mul, norm_pow, norm_div, norm_one, Complex.norm_two]
    rw [pow_add]
    have hc : (2:ℝ)^902*(1/2:ℝ)^902=1 := by rw [←mul_pow]; norm_num
    linear_combination (‖(qExpansion 1 f).coeff (m+902)‖*(1/2:ℝ)^m)*hc
  set C := ∑' m : ℕ, ‖(qExpansion 1 f).coeff (m + 902)‖ * (1 / 2 : ℝ) ^ m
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
  have hrw : ((902 : ℕ) : ℝ) * (-2 * π * τ.im) = -2 * π * 902 * τ.im := by norm_num; ring
  rw [hrw, mul_comm C]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have hsub : ∀ m : ℕ, ‖(qExpansion 1 f).coeff (m + 902) * Function.Periodic.qParam 1 τ ^ m‖ ≤
      ‖(qExpansion 1 f).coeff (m + 902)‖ * (1 / 2 : ℝ) ^ m := by
    intro m
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hq_le m) (norm_nonneg _)
  have hs1 : Summable (fun m : ℕ => (qExpansion 1 f).coeff (m + 902) * Function.Periodic.qParam 1 τ ^ m) := by
    have hq : ‖Function.Periodic.qParam 1 τ‖ < 1 := Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos
    have hsum_cf := (UpperHalfPlane.hasSum_qExpansion_of_norm_lt one_pos
      (SlashInvariantFormClass.periodic_comp_ofComplex f one_mem_strictPeriods_Gamma04)
      f.holo' (ModularFormClass.bdd_at_infty f) hq).summable
    rw [← summable_nat_add_iff 902] at hsum_cf
    have hq1 : Function.Periodic.qParam 1 τ ≠ 0 := by
      simp [Function.Periodic.qParam, Complex.exp_ne_zero]
    have hs' := hsum_cf.mul_left ((Function.Periodic.qParam 1 τ ^ 902)⁻¹)
    refine hs'.congr fun m => ?_
    simp only [smul_eq_mul, pow_add]
    field_simp [hq1]
  have hs1n := hs1.norm
  exact (norm_tsum_le_tsum_norm hs1n).trans (hs1n.tsum_mono hsum_half hsub)

lemma weight1802_sturm (f : ModularForm Γ₀4 1802)
    (h0 : ∀ n ≤ 901, (qExpansion 1 f).coeff n = 0) : f = 0 := by
  rw [← DFunLike.coe_injective.eq_iff, FunLike.coe_zero, ← ModularForm.norm_eq_zero_iff (ℋ := 𝒮ℒ)]
  let d := Nat.card (𝒮ℒ ⧸ Γ₀4.subgroupOf 𝒮ℒ)
  let N : ModularForm 𝒮ℒ (1802 * d) := ModularForm.norm 𝒮ℒ f
  change N = 0
  have hd : d ≤ 6 := card_quot_Gamma04_le
  have hwt : (1802 * d : ℤ).toNat / 12 ≤ 901 := by
    have : 1802 * d ≤ 10812 := by omega
    rw [show (1802 * (d : ℤ) : ℤ) = ↑(1802 * d) from rfl, Int.toNat_natCast]
    omega
  have hcoeff0 : ∀ n ≤ 901, (qExpansion 1 N).coeff n = 0 := by
    have hdec : (N : ℍ → ℂ) =O[atImInfty] fun τ : ℍ => Real.exp (-2 * π * 902 * τ.im) := by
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
          fun τ : ℍ => Real.exp (-2 * π * 902 * τ.im) := by
        have hq1 : (fun τ => SlashInvariantForm.quotientFunc f (⟦1⟧ : Q) τ) = (f : ℍ → ℂ) := by
          ext τ
          change ((f : ℍ → ℂ) ∣[(1802 : ℤ)] (1 : GL (Fin 2) ℝ)⁻¹) τ = f τ
          simp
        rw [hq1]
        exact weight1802_decay h0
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
        ‖(qExpansion 1 N).coeff n‖ ≤ C * Real.exp (-2 * π * (902 - n : ℝ) * t) := by
      intro t ht
      have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right T0 1) ht)
      have hint := ModularFormClass.qExpansion_coeff_eq_intervalIntegral (f := N)
        one_pos one_mem_strictPeriods_SL n ht0
      rw [hint, show (1 : ℂ) / ↑(1 : ℝ) = 1 by norm_num, one_mul]
      have hle : ∀ u ∈ Set.Icc (0 : ℝ) 1,
          ‖1 / Function.Periodic.qParam 1 ((u : ℂ) + t * Complex.I) ^ n *
            N ⟨u + t * Complex.I, by simpa using ht0⟩‖ ≤
            C * Real.exp (-2 * π * (902 - n : ℝ) * t) := by
        intro u _
        have hnorm_q : ‖Function.Periodic.qParam 1 ((u : ℂ) + t * Complex.I)‖ = Real.exp (-2 * π * t) := by
          rw [Function.Periodic.qParam, Complex.norm_exp]
          have hre : (2 * ↑π * Complex.I * ((u : ℂ) + t * Complex.I) / ↑(1 : ℝ)).re = -2 * π * t := by
            simp [Complex.add_re]
          rw [hre]
        have hN_le := hT0 t (le_trans (le_max_left T0 1) ht) ⟨u + t * Complex.I, by simpa using ht0⟩
          (by simp)
        rw [Real.norm_of_nonneg (Real.exp_pos _).le] at hN_le
        have hN_le' : ‖N ⟨u + t * Complex.I, by simpa using ht0⟩‖ ≤ C * Real.exp (-2 * π * 902 * t) := by
          simpa using hN_le
        rw [norm_mul, norm_div, norm_one, norm_pow, hnorm_q, ← Real.exp_nat_mul]
        calc ((1 : ℝ) / Real.exp (↑n * (-2 * π * t))) * ‖N ⟨↑u + ↑t * Complex.I, _⟩‖
            ≤ Real.exp (2 * π * n * t) * (C * Real.exp (-2 * π * 902 * t)) := by
              refine mul_le_mul ?_ hN_le' (norm_nonneg _) (Real.exp_pos _).le
              simp only [one_div, ← Real.exp_neg]
              apply le_of_eq; congr 1; ring
          _ = C * Real.exp (-2 * π * (902 - n : ℝ) * t) := by
              rw [mul_left_comm, ← Real.exp_add]
              congr 2; ring
      have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (C := C * Real.exp (-2 * π * (902 - n : ℝ) * t)) fun u hu => by
          rw [Set.uIoc_of_le zero_le_one] at hu
          exact hle u ⟨hu.1.le, hu.2⟩
      simpa using hnorm_int
    have htend : Tendsto (fun t : ℝ => C * Real.exp (-2 * π * (902 - n : ℝ) * t)) atTop (𝓝 0) := by
      have hpos : 0 < 2 * π * (902 - n : ℝ) := by
        have h5n : (0 : ℝ) < 902 - n := by exact_mod_cast (show 0 < (902 : ℤ) - n by omega)
        positivity
      have hlim : Tendsto (fun t : ℝ => Real.exp (-(2 * π * (902 - n : ℝ) * t))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atBot_iff.mpr (tendsto_id.const_mul_atTop hpos))
      rw [show (fun t : ℝ => C * Real.exp (-2 * π * (902 - n : ℝ) * t)) =
          fun t => C * Real.exp (-(2 * π * (902 - n : ℝ) * t)) by ext t; ring_nf]
      simpa using hlim.const_mul C
    have hnorm0 : ‖(qExpansion 1 N).coeff n‖ ≤ 0 := by
      refine ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨max T0 1, fun t ht => hbd t ht⟩)
    exact norm_le_zero_iff.mp hnorm0
  refine ModularForm.sturm_bound_levelOne ?_
  have hlt : ((↑((1802 * d : ℤ).toNat / 12) : ℕ∞)) < 902 := by
    exact_mod_cast (by omega : (1802 * d : ℤ).toNat / 12 < 902)
  refine lt_of_lt_of_le hlt ?_
  exact PowerSeries.nat_le_order _ 902 fun i hi => hcoeff0 i (by omega)

end
end WeiLevelFour
end

section
namespace WeiLevelFour
open PowerSeries Complex UpperHalfPlane ModularForm
noncomputable section

private instance : Γ₀4.HasDetOne := by unfold Γ₀4; infer_instance

def jet1802 : ModularForm Γ₀4 1802 →ₗ[ℂ] (Fin 902 → ℂ) where
  toFun f i := coeff i.val (qExpansion 1 f)
  map_add' f g := by
    ext i
    change coeff i.val (qExpansion 1 ((f:ℍ → ℂ)+(g:ℍ → ℂ))) = _
    simp only [ModularForm.qExpansion_add one_pos one_mem_strictPeriods_Gamma04,map_add,Pi.add_apply]
  map_smul' c f := by
    ext i
    simp [ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_Gamma04,smul_eq_mul]
lemma jet1802_injective : Function.Injective jet1802 := by
  rw [←LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro f hf
  apply weight1802_sturm
  intro n hn
  exact congrFun hf ⟨n,by omega⟩

theorem weight1802_dependent (f : Fin 903 → ModularForm Γ₀4 1802) : ¬ LinearIndependent ℂ f := by
  intro hi
  have h := (hi.map' jet1802 (LinearMap.ker_eq_bot.mpr jet1802_injective)).fintype_card_le_finrank
  simpa using h
end
end WeiLevelFour
end

section
namespace WeiHecke289
open PowerSeries Finset Complex UpperHalfPlane WeiLevelFour WeiMod19 ModularForm
open scoped Real MatrixGroups CongruenceSubgroup Manifold
noncomputable section
private instance : Γ₀4.HasDetOne := by unfold Γ₀4; infer_instance

abbrev bq := zBC^4
abbrev uq := liftSeries ℂ zU
abbrev nq := qExpansion 1 normForm
abbrev mq := qExpansion 1 numForm
abbrev xq := liftSeries ℂ zDifference
def qLinear (k : ℤ) : ModularForm Γ₀4 k →ₗ[ℂ] PowerSeries ℂ where
  toFun f := qExpansion 1 f
  map_add' f g := ModularForm.qExpansion_add one_pos one_mem_strictPeriods_Gamma04 f g
  map_smul' c f := ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_Gamma04 c f
def space : Submodule ℂ (PowerSeries ℂ) := LinearMap.range (qLinear 1802)
lemma expandA4 : qExpansion 1 A4_mf = zAC^4 := by
  ext n
  symm
  exact ModularFormClass.qExpansion_coeff_unique (f:=A4_mf) one_pos one_mem_strictPeriods_Gamma04
    (fun z => by change HasSum (fun m => coeff m (zAC^4) • (Function.Periodic.qParam 1 (z:ℂ))^m) (A_fun z^4); simpa only [smul_eq_mul,EvalAt] using (eval_thetaA z).pow 4) n
lemma expandB4 : qExpansion 1 B4_mf = bq := by
  ext n
  symm
  exact ModularFormClass.qExpansion_coeff_unique (f:=B4_mf) one_pos one_mem_strictPeriods_Gamma04
    (fun z => by change HasSum (fun m => coeff m (zBC^4) • (Function.Periodic.qParam 1 (z:ℂ))^m) (B_fun z^4); simpa only [smul_eq_mul,EvalAt] using (eval_thetaB z).pow 4) n
lemma uq_ratio : uq*bq=zAC^4-bq := by
  have h := congrArg (liftSeries ℂ) zU_spec
  simp only [map_mul,map_pow,map_add,map_one] at h
  linear_combination h
lemma mono_space (f : ModularForm Γ₀4 612) (j : ℕ) (hj : j ≤ 595) :
    qExpansion 1 f * bq^595 * uq^j ∈ space := by
  let g := ((A4_mf-B4_mf).pow j).mul (B4_mf.pow (595-j))
  let F : ModularForm Γ₀4 1802 := ModularForm.mcast (by omega) (f.mul g) rfl
  refine ⟨F,?_⟩
  change qExpansion 1 F = _
  simp only [F,g,ModularForm.qExpansion_mcast,ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_Gamma04,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_Gamma04,FunLike.coe_sub,
    ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_Gamma04,expandA4,expandB4,←uq_ratio,mul_pow]
  have hh : bq^j*bq^(595-j)=bq^595 := by rw [←pow_add]; congr 1; omega
  linear_combination qExpansion 1 f * uq^j*hh

lemma numerator_diff : nq*xq = mq - (14*4913)*(nq*(uq+1)) - 4913*(nq*packetPoly uq) := by
  have hA : zAC * liftSeries ℂ zF = uq+1 := by
    have h : zA*zF=zU+1 := by unfold zF zU; ring
    simpa only [map_add,map_one,map_mul] using congrArg (liftSeries ℂ) h
  have he := qexp_hecke
  unfold xq zDifference zResidual
  simp only [map_sub,map_mul,map_ofNat,map_packetPoly]
  linear_combination -he - (14*4913*nq)*hA
lemma const_mem {t : PowerSeries ℂ} (ht : t∈space) (n : ℕ) : (n:PowerSeries ℂ)*t∈space := by
  simpa only [Algebra.smul_def,map_natCast] using space.smul_mem (n:ℂ) ht

lemma second_space (j : ℕ) (hj : j ≤ 306) : nq*bq^595*(xq*uq^j) ∈ space := by
  have hnum := mono_space numForm j (by omega)
  have hleft := mono_space normForm j (by omega)
  have hsucc := mono_space normForm (j+1) (by omega)
  have hp : (∑ i ∈ range 290,(candidate i:PowerSeries ℂ)*(nq*bq^595*uq^(j+i))) ∈ space :=
    space.sum_mem fun i hi => const_mem (mono_space normForm (j+i) (by have := mem_range.mp hi;omega)) _
  have h := space.sub_mem (space.sub_mem hnum (const_mem (space.add_mem hsucc hleft) (14*4913)))
    (const_mem hp 4913)
  convert h using 1
  have hp' : (∑ i ∈ range 290, (candidate i:PowerSeries ℂ)*(nq*bq^595*uq^(j+i))) =
      (nq*bq^595*uq^j)*packetPoly uq := by
    unfold packetPoly
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    rw [pow_add]; ring
  rw [hp',pow_succ]
  push_cast
  change nq*bq^595*(xq*uq^j) = mq*bq^595*uq^j- _ - _
  linear_combination bq^595*uq^j*numerator_diff

def qMultiply (v : PowerSeries ℂ) : PowerSeries ℂ →ₗ[ℂ] PowerSeries ℂ :=
  Algebra.lmul ℂ (PowerSeries ℂ) v

theorem rational_dependence : ¬ LinearIndependent ℂ (fun i : Fin (595+306+2) =>
    liftSeries ℂ (padeColumn zU zDifference 595 i.val)) := by
  intro hi
  let ys (i : Fin 903) := liftSeries ℂ (padeColumn zU zDifference 595 i.val)
  let v := nq*bq^595
  have hv : v ≠ 0 := by
    apply mul_ne_zero qexp_norm_ne
    apply pow_ne_zero
    apply pow_ne_zero
    intro hh
    have hc := congrArg (coeff 0) hh
    apply one_ne_zero (α:=ℂ)
    simpa only [zBC,liftSeries,coeff_map,coeff_zero_eq_constantCoeff_apply,const_zB,map_one,map_zero] using hc
  have hm (i : Fin 903) : v*ys i ∈ space := by
    unfold v ys padeColumn
    split_ifs with h
    · rw [map_pow]; exact mono_space normForm _ h
    · rw [map_mul,map_pow]; exact second_space _ (by have := i.isLt;omega)
  choose fs hfs using hm
  have hinj : Function.Injective (qMultiply v) := fun _ _ he => mul_left_cancel₀ hv he
  have hli : LinearIndependent ℂ (fun i : Fin 903 => v*ys i) :=
    hi.map' (qMultiply v) (LinearMap.ker_eq_bot.mpr hinj)
  have hl : LinearIndependent ℂ (fun i => qLinear 1802 (fs i)) := by
    simpa only [hfs] using hli
  exact weight1802_dependent fs (hl.of_comp (qLinear 1802))
theorem hecke_of_first596 (h : ∀ n ≤ 595, coeff n (liftSeries K zDifference)=0) :
    liftSeries K zDifference=0 :=
  finite_rational_test zU zDifference 595 306 zU_order h rational_dependence

end
end WeiHecke289
end

section
namespace WeiMod19
open PowerSeries Finset
noncomputable section
abbrev tabResidual := polyToS (dataPoly 5 16 rTab19)
lemma arDifference : liftSeries K zDifference=A*residual19-4913*packetPoly u19 := by
  simp only [zDifference,map_sub,map_mul,map_ofNat,map_packetPoly,lift_zA]
theorem solve_from_tables
    (hr : ∀ (n : ℕ), n ≤ 595 → coeff n residual19=(limb 5 rTab19 n:K))
    (hp : EqThrough 65535 (A*tabResidual) (4913*packetPoly u19))
    (hs : ∀ (n : ℕ), n ≤ 39955 → n%8=3 → jacobiSym (n:ℤ) 19=1 → limb 5 rTab19 n=0) :
    OMA.R_arxiv_2603_08510_R1.H2 := by
  have htab : Rep (2^16) rTab19 tabResidual := rep_data _ _ (by decide)
  have hr0 : EqThrough 595 residual19 tabResidual := fun n hn => (hr n hn).trans
    (htab n (by omega)).symm
  have hA := (EqThrough.refl' 595 A).mul hr0
  have he : liftSeries K zDifference=0 := by
    apply WeiHecke289.hecke_of_first596
    intro n hn; rw [arDifference,map_sub,hA n hn,hp n (by omega),sub_self]
  have heq : A*residual19=4913*packetPoly u19 := sub_eq_zero.mp (arDifference.symm.trans he)
  have hl : EqThrough 65535 (residual19*A) (tabResidual*A) := by
    rw [mul_comm residual19,mul_comm tabResidual,heq]; exact hp.symm'
  have hres := hl.cancel_right (PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [const_A]))
  apply H2_of_finite he
  intro n hn h8 hc
  rw [hres n (by omega),htab n (by omega),hs n hn h8 hc,Nat.cast_zero]
end
end WeiMod19
end

section
namespace WeiMod19
open PowerSeries
noncomputable section
lemma packet_comparison (hu : EqThrough 65535 (polyToS (dataPoly 5 16 uTab19)) u19) :
    EqThrough 65535 (A*tabResidual) (4913*packetPoly u19) := by
  have wr : WordRep 16 rWord tabResidual := word_data 16 rTab19
  have wu : WordRep 16 uWord u19 := ⟨_,data_mass ..,data_eval ..,hu⟩
  have ha : WordRep 16 aWord A := word_A
  have hleft := word_ma (by decide : 16≤18) ha wr (word_zero 16)
  have hright := word_ma (by decide : 16≤18) (word_nat 16 4913 (by decide))
    (packet_word (by decide) wu) (word_zero 16)
  simp only [add_zero,Nat.cast_ofNat] at hleft hright
  rw [numeric_packet] at hleft
  exact word_agree (by decide) hleft hright
end
end WeiMod19
end

section
namespace WeiMod19
noncomputable section
def wideU := recode 5 192 16 uTab19
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 10000 in
theorem numeric_U_equation :
    reduceWords 192 90 16 ((2^90+18)/19) ((wideU+1)*(thetaTree 192 true 8 0)^4) =
    reduceWords 192 90 16 ((2^90+18)/19) ((thetaTree 192 false 8 0)^4) := by decide +kernel
end
end WeiMod19
end

section
namespace WeiMod19
open PowerSeries
noncomputable section
abbrev tabU := polyToS (dataPoly 5 16 uTab19)
lemma theta_mass8 (s : Bool) : (thetaPoly 1 (2^8-1) s).eval 1 ≤ 10000 := by
  change (thetaPoly 1 (2^8-1) s).eval (2^0) ≤ 10000
  rw [←fast_theta]; cases s <;> decide +kernel
lemma mass_U_bound {x y : ℕ} (hx : x≤18*2^16) (hy : y≤10000) : (x+1)*y^4 ≤ 2^80 :=
  (Nat.mul_le_mul (Nat.add_le_add_right hx 1) (Nat.pow_le_pow_left hy 4)).trans (by decide)
lemma model_U_generic (p a b : Polynomial ℕ) (hp : p.eval 1≤18*2^16)
    (ha : a.eval 1≤10000) (hb : b.eval 1≤10000)
    (h : wordRem 192 90 16 ((p.eval (2^192)+1)*(b.eval (2^192))^4) =
         wordRem 192 90 16 ((a.eval (2^192))^4)) :
    EqThrough 65535 ((polyToS p+1)*(polyToS b)^4) ((polyToS a)^4) := by
  have hM : ((p+1)*b^4).eval 1≤2^80 := by
    simpa only [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_one] using mass_U_bound hp hb
  have hM' : (a^4).eval 1≤2^80 := by
    rw [Polynomial.eval_pow];exact (Nat.pow_le_pow_left ha 4).trans (by decide)
  have hv : wordRem 192 90 16 (((p+1)*b^4).eval (2^192)) =
      wordRem 192 90 16 ((a^4).eval (2^192)) := by
    simpa only [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_one] using h
  have hm := words_compare (p:=(p+1)*b^4) (q:=a^4) (w:=192) (t:=90) (M:=2^80) (k:=16)
    (by decide) (by decide) (by decide) (by decide) hM hM' (by decide) hv
  simpa only [show (2:ℕ)^16-1=65535 by decide,map_mul,map_pow,map_add,map_one] using hm
lemma u_alignment {x y z u b a : ℕ} (hx : x=u) (hy : y=b) (hz : z=a)
    (hh : wordRem 192 90 16 ((u+1)*b^4)=wordRem 192 90 16 (a^4)) :
    wordRem 192 90 16 ((x+1)*y^4)=wordRem 192 90 16 (z^4) := by rwa [hx,hy,hz]
lemma U_numeric_alias : wordRem 192 90 16 (((dataPoly 5 16 uTab19).eval (2^192)+1)*((bApproxP 8).eval (2^192))^4) =
    wordRem 192 90 16 (((aApproxP 8).eval (2^192))^4) :=
  u_alignment (show (dataPoly 5 16 uTab19).eval (2^192)=wideU from data_eval 5 192 16 uTab19)
    (fast_theta 192 8 true).symm (fast_theta 192 8 false).symm numeric_U_equation
lemma U_model_agree (t a b : S) (ha : EqThrough 65535 A a) (hb : EqThrough 65535 B b)
    (he : EqThrough 65535 ((t+1)*b^4) (a^4)) : EqThrough 65535 t (liftSeries K zU) := by
  have hc := (((EqThrough.refl' 65535 (t+1)).mul (hb.pow 4)).trans' he).trans' (ha.pow 4).symm'
  rw [←lift_zU_spec] at hc
  have ht := hc.cancel_right (isUnit_B.pow 4)
  intro n hn; specialize ht n hn
  simpa only [map_add,add_left_inj] using ht
lemma tabU_agrees : EqThrough 65535 tabU (liftSeries K zU) :=
  U_model_agree _ _ _ (theta_approx (k:=8) (N:=65535) (by decide)).1
    (theta_approx (k:=8) (N:=65535) (by decide)).2
    (model_U_generic _ _ _ (data_mass 5 16 uTab19) (theta_mass8 false) (theta_mass8 true) U_numeric_alias)
end
end WeiMod19
end

section
namespace WeiMod19
noncomputable section
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def fModulus : ℕ := let z := 2^(90*2^17); z*z
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def fLeft90 := mulm fModulus (recode 5 90 18 fTab19)
  (squ fModulus (squ fModulus (thetaTree 90 true 9 0)))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def fRight90 := power3 fModulus (thetaTree 90 false 9 0)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 5000 in
set_option maxHeartbeats 50000000 in
theorem certified_F_words : recode 90 5 18 fLeft90 = recode 90 5 18 fRight90 := by decide +kernel

end
end WeiMod19
end

section
namespace WeiMod19
open Finset PowerSeries
noncomputable section
def cutTwice (w k : ℕ) := let z:=2^(w*2^k); z*z
lemma cutTwice_limb (w k r i : ℕ) (hi : i<2^(k+1)) :
    limb w (r%cutTwice w k) i=limb w r i := by
  have h : cutTwice w k=2^(w*2^(k+1)) := by unfold cutTwice;rw [←pow_add];congr 1;rw [pow_succ];ring
  rw [h];exact limb_cut w _ _ _ hi
def frontCheck (p b : ℕ) := mulm (cutTwice 90 17) p (squ (cutTwice 90 17) (squ (cutTwice 90 17) b))
def backCheck (a : ℕ) := power3 (cutTwice 90 17) a
lemma mul4_compare (M x b : ℕ) : mulm M x (squ M (squ M b))=x*b^4%M := by
  simp only [mulm,squ,Nat.mul_mod_mod,Nat.mod_mul_mod];congr 1;ring
lemma front_span (p b : Polynomial ℕ) (n : ℕ) (hn : n<2^18) :
    limb 90 (frontCheck (p.eval (2^90)) (b.eval (2^90))) n=limb 90 ((p*b^4).eval (2^90)) n := by
  rw [frontCheck,mul4_compare,Polynomial.eval_mul,Polynomial.eval_pow]
  exact cutTwice_limb 90 17 _ n hn
lemma back_span (a : Polynomial ℕ) (n : ℕ) (hn : n<2^18) :
    limb 90 (backCheck (a.eval (2^90))) n=limb 90 ((a^3).eval (2^90)) n := by
  rw [backCheck,power3_spec,Polynomial.eval_pow];exact cutTwice_limb 90 17 _ n hn
lemma F_generic (p a b : Polynomial ℕ) (hp : p.eval 1≤18*2^18) (ha : a.eval 1≤10000) (hb : b.eval 1≤10000)
    (hc : recode 90 5 18 (frontCheck (p.eval (2^90)) (b.eval (2^90)))=recode 90 5 18 (backCheck (a.eval (2^90)))) :
    EqThrough 262143 (polyToS p*(polyToS b)^4) ((polyToS a)^3) := by
  have hl : (p*b^4).eval 1 < 2^90 := by
    rw [Polynomial.eval_mul,Polynomial.eval_pow]
    exact lt_of_le_of_lt (Nat.mul_le_mul hp (Nat.pow_le_pow_left hb 4)) (by decide)
  have hr : (a^3).eval 1 < 2^90 := by
    rw [Polynomial.eval_pow]; exact lt_of_le_of_lt (Nat.pow_le_pow_left ha 3) (by decide)
  have h1 := eval_rep_low (k:=18) hl (front_span p b)
  have h2 := eval_rep_low (k:=18) hr (back_span a)
  rw [hc] at h1
  have hs := eqrep (N:=262143) h1 h2
  simpa only [map_mul,map_pow] using hs
lemma F_alignment {x y z px byy az : ℕ} (hx : x=px) (hy : y=byy) (hz : z=az)
    (h : recode 90 5 18 (frontCheck px byy)=recode 90 5 18 (backCheck az)) :
    recode 90 5 18 (frontCheck x y)=recode 90 5 18 (backCheck z) := by rwa [hx,hy,hz]
lemma theta_mass9 (s : Bool) : (thetaPoly 1 (2^9-1) s).eval 1 ≤ 10000 := by
  change (thetaPoly 1 (2^9-1) s).eval (2^0) ≤ 10000
  rw [←fast_theta];cases s <;> decide +kernel
lemma model_F_equation :
    EqThrough 262143 (polyToS (dataPoly 5 18 fTab19)*(polyToS (bApproxP 9))^4) ((polyToS (aApproxP 9))^3) :=
  F_generic _ _ _ (data_mass 5 18 fTab19) (theta_mass9 false) (theta_mass9 true)
    (F_alignment (data_eval 5 90 18 fTab19) (fast_theta 90 9 true).symm (fast_theta 90 9 false).symm certified_F_words)
end
end WeiMod19
end

section
namespace WeiMod19
open PowerSeries
noncomputable section
lemma f_table_agrees : Rep (2^18) fTab19 (U 4 overG) := by
  obtain ⟨ha,hb⟩ := theta_approx (k:=9) (N:=262143) (by decide)
  have he := model_F_equation
  let f := polyToS (dataPoly 5 18 fTab19)
  have hc := (((EqThrough.refl' 262143 f).mul (hb.pow 4)).trans' he).trans' (ha.pow 3).symm'
  rw [←dissection_four] at hc
  exact data_as_series (by decide) (hc.cancel_right (isUnit_B.pow 4))
end
end WeiMod19
end

section
namespace WeiMod19
open PowerSeries Finset
noncomputable section
def row19OK (n : ℕ) : Bool := decide (
    (limb 5 rTab19 n:K) + 14*4913*(limb 5 fTab19 n:K) =
    4913*(limb 5 fTab19 (289*n):K)+17*(jacobiSym (n:ℤ) 17:K)*(limb 5 fTab19 n:K) +
      (if 289∣n then (limb 5 fTab19 (n/289):K) else 0))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
lemma certified_hecke_rows : (List.range 596).all row19OK = true := by decide +kernel
lemma rows_agree (hF : Rep (2^18) fTab19 (U 4 overG)) (n : ℕ) (hn : n≤595) :
    coeff n (liftSeries K zResidual) = (limb 5 rTab19 n:K) := by
  have hh := List.all_eq_true.mp certified_hecke_rows n (List.mem_range.mpr (by omega))
  have he := of_decide_eq_true hh
  change (limb 5 rTab19 n:K) + 14*4913*(limb 5 fTab19 n:K) = _ at he
  have hf : coeff n (U 4 overG) = _ := hF n (by omega)
  rw [residual_coeff,heckeResidual,hf,hF (289*n) (by omega),hF (n/289) (by omega)]
  have e1 : (4913:K)*5=17 := by decide
  have e2 : (4913:K)*17^15=1 := by decide
  by_cases hd : 289∣n
  · rw [if_pos hd] at he ⊢
    linear_combination -he + (jacobiSym (n:ℤ) 17:K)*(limb 5 fTab19 n:K)*e1+(limb 5 fTab19 (n/289):K)*e2
  · rw [if_neg hd] at he ⊢
    linear_combination -he + (jacobiSym (n:ℤ) 17:K)*(limb 5 fTab19 n:K)*e1
end
end WeiMod19
end

section
namespace WeiMod19
open Finset
def patternF (i : ℕ) := if i%8=3 ∧ jacobiSym (i:ℤ) 19=1 then 31 else 0
def patternBase := packVec 5 152 patternF
def patternBits := fillBits (5*152) patternBase 9
lemma limb_group (w g x b i : ℕ) (hi : i<g) :
    limb w (limb (w*g) x b) i=limb w x (g*b+i) := by
  change limb w ((x >>> ((w*g)*b)) % 2^(w*g)) i = _
  rw [limb_cut _ _ _ _ hi,Nat.mul_assoc,limb_shr]
lemma pattern_digit (n : ℕ) (hn : n < 152*2^9) (h8 : n%8=3) (hc : jacobiSym (n:ℤ) 19=1) :
    limb 5 patternBits n=31 := by
  let b:=n/152;let i:=n%152
  have hi : i<152 := Nat.mod_lt _ (by decide)
  have hb : b<2^9 := by dsimp [b]; omega
  have hh : n=152*b+i := by dsimp [b,i];omega
  have hs (j : ℕ) (_ : j<152) : patternF j < 2^5 := by unfold patternF;split_ifs <;> decide
  have hm : patternBase < 2^(5*152) := pack_lt _ _ _ hs
  rw [hh,←limb_group _ _ _ _ _ hi,patternBits,fill_eq,limb_pack _ _ _ (fun _ _=>hm) _ hb,
    patternBase,limb_pack _ _ _ hs _ hi]
  have hj : jacobiSym (i:ℤ) 19=1 := by
    calc _ = jacobiSym ((i:ℤ)%19) 19 := jacobiSym.mod_left _ _
         _ = jacobiSym ((n:ℤ)%19) 19 := by congr 1;omega
         _ = _ := (jacobiSym.mod_left _ _).symm.trans hc
  exact if_pos ⟨by omega,hj⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
lemma table_pattern_zero : rTab19 &&& patternBits = 0 := by decide +kernel
theorem table_zero_rows (n : ℕ) (hn : n ≤ 39955) (h8 : n%8=3) (hc : jacobiSym (n:ℤ) 19=1) :
    limb 5 rTab19 n=0 := by
  have hh := congrArg (fun z=>limb 5 z n) table_pattern_zero
  change limb 5 (rTab19 &&& patternBits) n=limb 5 0 n at hh
  rw [limb_and,pattern_digit n (by omega) h8 hc,show (31:ℕ)=2^5-1 by decide,
    Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (show limb 5 rTab19 n<2^5 from Nat.mod_lt _ (by decide))] at hh
  simpa [limb] using hh
end WeiMod19
end

section
namespace WeiMod19
theorem original_mod19 : OMA.R_arxiv_2603_08510_R1.H2 :=
  solve_from_tables (rows_agree f_table_agrees) (packet_comparison tabU_agrees) table_zero_rows
end WeiMod19
end

theorem OMA.solution : OMA.R_arxiv_2603_08510_R1.H2 := WeiMod19.original_mod19
