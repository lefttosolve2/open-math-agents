import OMAReductions.R_arxiv_2603_08510_R1

-- Step arxiv-2603.08510.R1.H3: hypothesis H3 of reduction arxiv-2603.08510.R1

open Finset PowerSeries
open scoped PowerSeries.WithPiTopology

namespace WeiMod17

private abbrev K := ZMod 17
private abbrev S := PowerSeries K

private instance : Fact (Nat.Prime 17) := ⟨by decide⟩

private instance : IsTopologicalRing K where
  continuous_add := continuous_of_discreteTopology
  continuous_mul := continuous_of_discreteTopology
  continuous_neg := continuous_of_discreteTopology

noncomputable section

private abbrev V (d : ℕ) (f : S) (hd : d ≠ 0 := by decide) : S := expand d hd f
private abbrev q : S := PowerSeries.X

private lemma V_pow (d : ℕ) (hd : d ≠ 0) (f : S) (n : ℕ) :
    V d (f ^ n) hd = V d f hd ^ n := map_pow (expand d hd) f n
private lemma V_add (d : ℕ) (hd : d ≠ 0) (f g : S) :
    V d (f + g) hd = V d f hd + V d g hd := map_add (expand d hd) f g
private lemma V_prod (d : ℕ) (hd : d ≠ 0) (f g : S) :
    V d (f * g) hd = V d f hd * V d g hd := map_mul (expand d hd) f g
private lemma V_sub (d : ℕ) (hd : d ≠ 0) (f g : S) :
    V d (f - g) hd = V d f hd - V d g hd := map_sub (expand d hd) f g
private lemma V_neg (d : ℕ) (hd : d ≠ 0) (f : S) :
    V d (-f) hd = -V d f hd := map_neg (expand d hd) f
private lemma V_one (d : ℕ) (hd : d ≠ 0) :
    V d (1 : S) hd = 1 := map_one (expand d hd)
private lemma V_nat (d : ℕ) (hd : d ≠ 0) (n : ℕ) :
    V d (n : S) hd = (n : S) := map_natCast (expand d hd) n
private lemma V_two (d : ℕ) (hd : d ≠ 0) :
    V d (2 : S) hd = 2 := map_ofNat (expand d hd) 2
private lemma V_const (d : ℕ) (hd : d ≠ 0) (f : S) :
    (V d f hd).constantCoeff = f.constantCoeff := constantCoeff_expand d hd f

private lemma c17 : (17 : S) = 0 := by
  rw [show (17 : S) = C (17 : K) by exact (map_ofNat (C (R := K)) 17).symm]
  exact (congrArg (C (R := K)) (show (17 : K) = 0 by decide)).trans (map_zero C)

private lemma coeff_v (d : ℕ) (hd : d ≠ 0) (f : S) (n : ℕ) :
    coeff n (V d f hd) = if d ∣ n then coeff (n / d) f else 0 :=
  PowerSeries.coeff_expand d hd f

private def U (d : ℕ) (f : S) : S := PowerSeries.mk (fun n => coeff (d * n) f)

private lemma coeff_U (d : ℕ) (f : S) (n : ℕ) : coeff n (U d f) = coeff (d * n) f :=
  coeff_mk _ _

private lemma U_V (d : ℕ) (hd : d ≠ 0) (f : S) : U d (V d f hd) = f := by
  ext n
  simp [coeff_U]

private lemma U_U (d e : ℕ) (f : S) : U d (U e f) = U (e * d) f := by
  ext n
  simp [coeff_U, Nat.mul_assoc]

private lemma U_mul_V (d : ℕ) (hd : d ≠ 0) (f g : S) :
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

private def flip : S →+* S where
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

private lemma coeff_flip (n : ℕ) (f : S) : coeff n (flip f) = (-1 : K) ^ n * coeff n f := by
  change coeff n (PowerSeries.mk (fun i => (-1 : K) ^ i * coeff i f)) = _
  rw [coeff_mk]

private lemma flip_flip (f : S) : flip (flip f) = f := by
  ext n
  simp only [coeff_flip, ← mul_assoc, ← mul_pow]
  simp

private lemma two_even (f : S) : 2 * V 2 (U 2 f) = f + flip f := by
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

private lemma V_mul (d e : ℕ) (hd : d ≠ 0) (he : e ≠ 0) (f : S) :
    V d (V e f he) hd = V (d * e) f (Nat.mul_ne_zero hd he) :=
  (PowerSeries.expand_mul d hd e he f).symm

private lemma frob (f : S) : f ^ 17 = V 17 f := by
  have h := MvPowerSeries.map_frobenius_expand (R := K) (σ := Unit) 17 (by decide) (f := f)
  have hid : frobenius K 17 = RingHom.id K := by
    ext x
    change x ^ 17 = x
    exact ZMod.pow_card x
  rw [hid, MvPowerSeries.map_id] at h
  exact h.symm

open PowerSeries.WithPiTopology

private lemma cont_U (d : ℕ) : Continuous (U d) := by
  exact continuous_pi fun i => by
    change Continuous (fun f : S => coeff (d * i ()) f)
    exact continuous_coeff K _

private lemma cont_V (d : ℕ) (hd : d ≠ 0) : Continuous (V d · hd) := by
  refine continuous_pi fun i => ?_
  obtain ⟨n, rfl⟩ : ∃ n, Finsupp.single () n = i := ⟨i (), (Finsupp.unique_single i).symm⟩
  change Continuous (fun f : S => coeff n (V d f hd))
  by_cases h : d ∣ n
  · simp only [coeff_v, if_pos h]
    exact continuous_coeff K _
  · simp only [coeff_v, if_neg h]
    exact continuous_const

private lemma cont_flip : Continuous (flip : S → S) := by
  refine continuous_pi fun i => ?_
  obtain ⟨n, rfl⟩ : ∃ n, Finsupp.single () n = i := ⟨i (), (Finsupp.unique_single i).symm⟩
  change Continuous (fun f : S => coeff n (flip f))
  simp only [coeff_flip]
  exact (continuous_of_discreteTopology (f := fun a : K => (-1 : K) ^ n * a)).comp
    (continuous_coeff K n)

private def UAdd (d : ℕ) : S →+ S where
  toFun := U d
  map_zero' := by ext n; simp [coeff_U]
  map_add' a b := by ext n; simp [coeff_U]

private lemma U_tsum {ι : Type*} {f : ι → S} (hf : Summable f) (d : ℕ) :
    U d (∑' a, f a) = ∑' a, U d (f a) :=
  hf.map_tsum (UAdd d) (cont_U d)

private def mono (n : ℕ) (w : K := 1) : S := PowerSeries.monomial n w

private lemma coeff_mono (n m : ℕ) (w : K) :
    coeff n (mono m w) = if n = m then w else 0 := by
  simp [mono, coeff_monomial]

private lemma mono_mul (n m : ℕ) (w z : K) : mono n w * mono m z = mono (n + m) (w * z) := by
  simp only [mono, monomial_eq_C_mul_X_pow, map_mul, pow_add]
  ring

private lemma U_mono (d n : ℕ) (hd : d ≠ 0) (w : K) :
    U d (mono n w) = if d ∣ n then mono (n / d) w else 0 := by
  ext j
  simp only [coeff_U, coeff_mono]
  by_cases h : d ∣ n
  · obtain ⟨a, rfl⟩ := h
    rw [if_pos (dvd_mul_right d a), Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd), coeff_mono]
    simp [hd]
  · rw [if_neg h, map_zero, if_neg]
    exact fun he => h ⟨j, he.symm⟩

private lemma flip_mono (n : ℕ) (w : K) : flip (mono n w) = mono n ((-1) ^ n * w) := by
  ext j
  by_cases h : j = n <;> simp [h, coeff_flip, coeff_mono]

private lemma summable_mono {ι : Type*} (n : ι → ℕ) (w : ι → K)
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

private def sq (j : ℤ) : ℕ := j.natAbs ^ 2

private lemma cast_sq (j : ℤ) : (sq j : ℤ) = j ^ 2 := by simp [sq]

private lemma sq_mod2 (j : ℤ) : (sq j : ℤ) % 2 = j % 2 := by
  rw [cast_sq, pow_two, Int.mul_emod]
  have : j % 2 = 0 ∨ j % 2 = 1 := by omega
  rcases this with h | h <;> simp [h]

private lemma abs_le_sq (j : ℤ) : j.natAbs ≤ sq j := by
  unfold sq
  cases Nat.eq_zero_or_pos j.natAbs with
  | inl h => simp [h]
  | inr h => nlinarith

private lemma finite_sq_le (n : ℕ) : Set.Finite {j : ℤ | sq j ≤ n} := by
  refine (Set.finite_Icc (-(n : ℤ)) (n : ℤ)).subset ?_
  intro j hj
  have h := (abs_le_sq j).trans hj
  change -(n : ℤ) ≤ j ∧ j ≤ (n : ℤ)
  omega

private def A : S := ∑' j : ℤ, mono (sq j)
private def B : S := flip A

private lemma summable_A : Summable (fun j : ℤ => mono (sq j)) :=
  summable_mono sq (fun _ => 1) finite_sq_le

private lemma B_sum : B = ∑' j : ℤ, mono (sq j) ((-1) ^ sq j) := by
  rw [B, A, summable_A.map_tsum flip cont_flip]
  simp_rw [flip_mono, mul_one]

private lemma summable_B : Summable (fun j : ℤ => mono (sq j) ((-1) ^ sq j)) :=
  summable_mono sq (fun _ => _) finite_sq_le

private lemma coeff_theta (n : ℕ) (w : ℤ → K) :
    coeff n (∑' j : ℤ, mono (sq j) (w j)) = ∑' j : ℤ, if n = sq j then w j else 0 := by
  rw [(summable_mono sq w finite_sq_le).map_tsum _ (continuous_coeff K n)]
  simp_rw [coeff_mono]

private lemma coeff_A_zero : coeff 0 A = 1 := by
  rw [A, coeff_theta, tsum_eq_single 0]
  · simp [sq]
  · intro j hj
    have hh : sq j ≠ 0 := by simpa [sq] using hj
    simp [hh.symm]

private lemma const_A : A.constantCoeff = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_A_zero]

private lemma const_B : B.constantCoeff = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, B, coeff_flip, coeff_A_zero]
  simp

private lemma isUnit_B : IsUnit B := isUnit_iff_constantCoeff.mpr (by simp [const_B])

private lemma negpow_mod2 (n : ℕ) : (-1 : K) ^ n = (-1 : K) ^ (n % 2) := by
  conv_lhs => rw [show n = 2 * (n / 2) + n % 2 by omega, pow_add, pow_mul]
  simp

private lemma sign_congr {n m : ℕ} (h : n % 2 = m % 2) : (-1 : K) ^ n = (-1 : K) ^ m := by
  rw [negpow_mod2 n, negpow_mod2 m, h]

private def evenInt : ℤ ≃ {j : ℤ // (2 : ℤ) ∣ j} where
  toFun k := ⟨2 * k, dvd_mul_right 2 k⟩
  invFun j := j.val / 2
  left_inv k := by simp
  right_inv j := by
    apply Subtype.ext
    exact Int.mul_ediv_cancel' j.property

private def evenPairWeight (p : ℤ × ℤ) : ℕ := sq p.1 + sq p.2

private lemma finite_pair_le (n : ℕ) : Set.Finite {p : ℤ × ℤ | evenPairWeight p ≤ n} := by
  refine ((finite_sq_le n).prod (finite_sq_le n)).subset ?_
  intro p hp
  change sq p.1 ≤ n ∧ sq p.2 ≤ n
  change sq p.1 + sq p.2 ≤ n at hp
  omega

private lemma pair_summable (w : ℤ × ℤ → K) :
    Summable (fun p => mono (evenPairWeight p) (w p)) :=
  summable_mono evenPairWeight w finite_pair_le

private lemma U_monos_even {α : Type*} (w : α → ℕ) (s : α → K)
    (hs : Summable (fun j => mono (w j) (s j))) :
    U 2 (∑' j, mono (w j) (s j)) =
      ∑' j : {j // 2 ∣ w j}, mono (w j.val / 2) (s j.val) := by
  rw [U_tsum hs]
  simp_rw [U_mono 2 _ (by decide)]
  trans (∑' j, Set.indicator {j | 2 ∣ w j} (fun j => mono (w j / 2) (s j)) j)
  · refine tsum_congr fun j => ?_
    by_cases h : 2 ∣ w j <;> simp [Set.indicator, h]
  · exact (_root_.tsum_subtype {j | 2 ∣ w j} (fun j => mono (w j / 2) (s j))).symm

private lemma square_even_iff (j : ℤ) : 2 ∣ sq j ↔ (2 : ℤ) ∣ j := by
  rw [Nat.dvd_iff_mod_eq_zero, Int.dvd_iff_emod_eq_zero]
  have h := sq_mod2 j
  omega

private lemma U_A : U 2 A = V 2 A := by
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

private def rot : (ℤ × ℤ) ≃ {p : ℤ × ℤ // 2 ∣ evenPairWeight p} where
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

private lemma rot_weight (p : ℤ × ℤ) : evenPairWeight (rot p).val / 2 = evenPairWeight p := by
  have hn : (evenPairWeight (rot p).val : ℤ) = 2 * (evenPairWeight p : ℤ) := by
    change ((sq (p.1 + p.2) + sq (p.1 - p.2) : ℕ) : ℤ) = _
    simp only [evenPairWeight, Nat.cast_add, cast_sq]
    ring
  omega

private lemma A_mul_A : A * A = ∑' p : ℤ × ℤ, mono (evenPairWeight p) := by
  unfold A
  rw [Summable.tsum_mul_tsum summable_A summable_A]
  · simp [mono_mul, evenPairWeight]
  · simpa [mono_mul, evenPairWeight] using pair_summable (fun _ => 1)

private lemma A_mul_B : A * B = ∑' p : ℤ × ℤ, mono (evenPairWeight p) ((-1) ^ sq p.2) := by
  rw [B_sum]
  unfold A
  rw [Summable.tsum_mul_tsum summable_A summable_B]
  · simp [mono_mul, evenPairWeight]
  · simpa [mono_mul, evenPairWeight] using pair_summable (fun p => (-1) ^ sq p.2)

private lemma B_mul_B : B * B = ∑' p : ℤ × ℤ, mono (evenPairWeight p) ((-1) ^ evenPairWeight p) := by
  rw [B_sum, Summable.tsum_mul_tsum summable_B summable_B]
  · simp [mono_mul, evenPairWeight, pow_add]
  · simpa [mono_mul, evenPairWeight, pow_add] using pair_summable (fun p => (-1) ^ evenPairWeight p)

private lemma U_AA : U 2 (A * A) = A * A := by
  rw [A_mul_A, U_monos_even _ _ (pair_summable (fun _ => 1)), ← rot.tsum_eq]
  simp only [rot_weight]

private lemma U_AB : U 2 (A * B) = B * B := by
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

private lemma two_cancel {a b : S} (h : 2 * a = 2 * b) : a = b := by
  have hh : (2 : S) ≠ 0 := by
    intro hz
    have := congrArg (constantCoeff (R := K)) hz
    simp only [map_ofNat, map_zero] at this
    exact (by decide : (2 : K) ≠ 0) this
  exact mul_left_cancel₀ hh h

private lemma theta_add : A + B = 2 * V 4 A := by
  calc
    A + B = 2 * V 2 (U 2 A) := (two_even A).symm
    _ = 2 * V 4 A := by rw [U_A, V_mul]

private lemma dup_add : A ^ 2 + B ^ 2 = 2 * (V 2 A) ^ 2 := by
  have h := (two_even (A * A)).symm
  simpa [B, pow_two, U_AA] using h

private lemma dup_mul : A * B = (V 2 B) ^ 2 := by
  have h := two_even (A * B)
  rw [map_mul, show flip A = B from rfl, show flip B = A from flip_flip A,
    mul_comm B A, ← two_mul, U_AB, ← pow_two] at h
  simp only [V, map_pow] at h
  exact two_cancel h.symm

private lemma odd_sq2 : (A - V 4 A) ^ 2 = 2 * V 2 (V 4 A) * (V 2 A - V 2 (V 4 A)) := by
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

private lemma fix_expand2 (f : S) (h : f = V 2 f) : f = C f.constantCoeff := by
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

private abbrev OddPair := Finset ℕ × Finset ℕ

private def popOdd (s : Finset ℕ) : Finset ℕ :=
  s.preimage Nat.succ Nat.succ_injective.injOn

private def pushOdd (addZero : Bool) (s : Finset ℕ) : Finset ℕ :=
  if addZero then insert 0 (s.map ⟨Nat.succ, Nat.succ_injective⟩)
  else s.map ⟨Nat.succ, Nat.succ_injective⟩

private lemma mem_popOdd (s : Finset ℕ) (x : ℕ) :
    x ∈ popOdd s ↔ x + 1 ∈ s := by
  simp [popOdd, Nat.succ_eq_add_one]

private lemma mem_pushOdd_zero (b : Bool) (s : Finset ℕ) :
    0 ∈ pushOdd b s ↔ b = true := by
  cases b <;> simp [pushOdd, Finset.mem_map]

private lemma mem_pushOdd_succ (b : Bool) (s : Finset ℕ) (x : ℕ) :
    x + 1 ∈ pushOdd b s ↔ x ∈ s := by
  cases b <;> simp [pushOdd]

private lemma pop_pushOdd (b : Bool) (s : Finset ℕ) : popOdd (pushOdd b s) = s := by
  ext x
  simp [mem_popOdd, mem_pushOdd_succ]

private lemma push_popOdd (s : Finset ℕ) : pushOdd (decide (0 ∈ s)) (popOdd s) = s := by
  ext x
  cases x <;> simp [mem_pushOdd_zero, mem_pushOdd_succ, mem_popOdd]

private def oddShift : OddPair ≃ OddPair where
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

private def oddWeight (s : Finset ℕ) : ℕ := ∑ i ∈ s, (2 * i + 1)
private def energy (p : OddPair) : ℕ := oddWeight p.1 + oddWeight p.2
private def charge (p : OddPair) : ℤ := (p.1.card : ℤ) - p.2.card

private lemma card_pushOdd (b : Bool) (s : Finset ℕ) :
    (pushOdd b s).card = s.card + (if b then 1 else 0) := by
  cases b <;> simp [pushOdd, Finset.card_insert_of_notMem, Finset.mem_map]

private lemma weight_pushOdd (b : Bool) (s : Finset ℕ) :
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

private lemma shift_charge (p : OddPair) : charge (oddShift p) = charge p + 1 := by
  rcases p with ⟨u, v⟩
  have h := congrArg Finset.card (push_popOdd v)
  rw [card_pushOdd] at h
  change ((pushOdd (decide (0 ∉ v)) u).card : ℤ) - (popOdd v).card =
    (u.card : ℤ) - v.card + 1
  rw [card_pushOdd]
  by_cases hz : 0 ∈ v <;> simp [hz] at h ⊢ <;> omega

private lemma shift_energy (p : OddPair) :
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

private lemma finite_oddWeight_le (n : ℕ) : Set.Finite {s : Finset ℕ | oddWeight s ≤ n} := by
  refine ((range (n + 1)).powerset.finite_toSet).subset ?_
  intro s hs
  rw [Finset.mem_coe, Finset.mem_powerset]
  intro i hi
  have hz : 2 * i + 1 ≤ oddWeight s :=
    Finset.single_le_sum (f := fun j : ℕ => 2 * j + 1) (fun j _ => Nat.zero_le _) hi
  simp only [Set.mem_ofPred_eq] at hs
  rw [mem_range]
  omega

private lemma finite_energy_le (n : ℕ) : Set.Finite {p : OddPair | energy p ≤ n} := by
  refine ((finite_oddWeight_le n).prod (finite_oddWeight_le n)).subset ?_
  intro p hp
  change oddWeight p.1 ≤ n ∧ oddWeight p.2 ≤ n
  change oddWeight p.1 + oddWeight p.2 ≤ n at hp
  omega

private lemma mono_one (n : ℕ) : mono n = q ^ n := by
  simp [mono, monomial_eq_C_mul_X_pow]

private lemma energy_summable : Summable (fun p : OddPair => q ^ energy p) := by
  simpa only [mono_one] using summable_mono energy (fun _ => 1) finite_energy_le

private def chargeSeries (j : ℤ) : S := ∑' p : {p : OddPair // charge p = j}, q ^ energy p.val

private lemma charge_summable (j : ℤ) :
    Summable (fun p : {p : OddPair // charge p = j} => q ^ energy p.val) := by
  simp_rw [← mono_one]
  apply summable_mono
  intro n
  exact (finite_energy_le n).preimage Subtype.val_injective.injOn

private lemma charge_rec (n : ℕ) : chargeSeries (↑(n + 1)) = q ^ (2 * n + 1) * chargeSeries n := by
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

private lemma charge_neg (j : ℤ) : chargeSeries (-j) = chargeSeries j := by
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

private lemma charge_closed (j : ℤ) : chargeSeries j = q ^ sq j * chargeSeries 0 := by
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

private lemma even_energy_at_zero (p : {p : OddPair // charge p = 0}) : 2 ∣ energy p.val := by
  have h (s : Finset ℕ) : oddWeight s = 2 * (∑ i ∈ s, i) + s.card := by
    simp [oddWeight, Finset.sum_add_distrib, Finset.mul_sum]
  have hp := p.prop
  unfold charge at hp
  obtain ⟨p, hp⟩ := p
  rw [energy, h, h, Nat.dvd_iff_mod_eq_zero]
  omega

private lemma charge_zero_even : flip (chargeSeries 0) = chargeSeries 0 := by
  rw [chargeSeries, (charge_summable 0).map_tsum flip cont_flip]
  refine tsum_congr fun p => ?_
  have hp := even_energy_at_zero p
  obtain ⟨m, hm⟩ := hp
  rw [← mono_one, flip_mono, hm, pow_mul]
  norm_num

private lemma energy_eq_zero (p : OddPair) : energy p = 0 ↔ p = (∅, ∅) := by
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

private lemma charge_zero_const : (chargeSeries 0).constantCoeff = 1 := by
  let p : {p : OddPair // charge p = 0} := ⟨(∅, ∅), by simp [charge]⟩
  rw [← coeff_zero_eq_constantCoeff_apply, chargeSeries,
    (charge_summable 0).map_tsum _ (continuous_coeff K 0)]
  rw [tsum_eq_single p]
  · simp [p, energy, oddWeight]
  · intro j hj
    have h : energy j.val ≠ 0 := fun h => hj (Subtype.ext ((energy_eq_zero _).mp h))
    simp [coeff_X_pow, h.symm]

private lemma sum_energy : (∑' p : OddPair, q ^ energy p) = A * chargeSeries 0 := by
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

private def pfactor (a : K) (d e i : ℕ) : S := 1 + mono (d * i + e) a
private def pprod (a : K) (d e : ℕ) : S := ∏' i : ℕ, pfactor a d e i

private lemma prod_terms_summable (a : K) (d e : ℕ) (hd : 0 < d) :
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

private lemma pprod_has (a : K) (d e : ℕ) (hd : 0 < d) :
    HasProd (pfactor a d e) (pprod a d e) :=
  (multipliable_one_add_of_summable_prod (prod_terms_summable a d e hd)).hasProd

private lemma pprod_const (a : K) (d e : ℕ) (hd : 0 < d) (he : 0 < e) :
    (pprod a d e).constantCoeff = 1 := by
  unfold pprod
  rw [(pprod_has a d e hd).multipliable.map_tprod (constantCoeff (R := K))
    (continuous_constantCoeff K)]
  have hh (i : ℕ) : (pfactor a d e i).constantCoeff = 1 := by
    have hp : 0 ≠ d * i + e := by omega
    rw [pfactor, map_add, map_one, ← coeff_zero_eq_constantCoeff_apply, coeff_mono, if_neg hp, add_zero]
  simp [hh]

private lemma pprod_V (a : K) (d e k : ℕ) (hd : 0 < d) (hk : k ≠ 0) :
    V k (pprod a d e) hk = pprod a (k * d) (k * e) := by
  unfold pprod V
  rw [(pprod_has a d e hd).multipliable.map_tprod (expand k hk) (cont_V k hk)]
  refine tprod_congr fun i => ?_
  simp [pfactor, mono, Nat.mul_add, Nat.mul_assoc]

private lemma flip_V2 (f : S) : flip (V 2 f) = V 2 f := by
  ext n
  simp only [coeff_flip, coeff_v]
  by_cases h : 2 ∣ n
  · obtain ⟨j, rfl⟩ := h
    simp [pow_mul]
  · simp [h]

private lemma odd_prod_flip : flip (pprod 1 2 1) = pprod (-1) 2 1 := by
  unfold pprod
  rw [(pprod_has 1 2 1 (by decide)).multipliable.map_tprod flip cont_flip]
  refine tprod_congr fun i => ?_
  simp [pfactor, flip_mono, pow_add, pow_mul]

private lemma pprod_pm (d e : ℕ) (hd : 0 < d) :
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

private lemma pprod_split :
    pprod (-1) 1 1 = pprod (-1) 2 1 * V 2 (pprod (-1) 1 1) := by
  rw [pprod_V (-1) 1 1 2 (by decide) (by decide)]
  apply HasProd.tprod_eq
  have h₁ : HasProd (fun k : ℕ => pfactor (-1) 1 1 (2 * k)) (pprod (-1) 2 1) :=
    (pprod_has (-1) 2 1 (by decide)).congr_fun (fun i => by simp [pfactor])
  have h₂ : HasProd (fun k : ℕ => pfactor (-1) 1 1 (2 * k + 1)) (pprod (-1) (2 * 1) (2 * 1)) :=
    (pprod_has (-1) 2 2 (by decide)).congr_fun (fun i => by simp [pfactor, Nat.add_assoc])
  exact h₁.even_mul_odd h₂

private lemma odd_plus_sq :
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

private abbrev evProd : S := V 2 (pprod (-1) 1 1)
private def plusProd : S := evProd * pprod 1 2 1 ^ 2
private def minusProd : S := evProd * pprod (-1) 2 1 ^ 2

private lemma prod_dup : plusProd * minusProd = (V 2 minusProd) ^ 2 := by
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

private lemma gauss_mod : minusProd = B := by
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

private def overG : S := Nat.Partition.genFun (fun _ _ => (2 : K))

private lemma coeff_overG (n : ℕ) :
    coeff n overG = (OMA.S_arxiv_2603_08510.overpartitionCount n : K) := by
  simp [overG, OMA.S_arxiv_2603_08510.overpartitionCount, Finsupp.prod,
    Multiset.toFinsupp_support]

private def localOver (i : ℕ) : S := 1 + ∑' j : ℕ, (2 : K) • q ^ ((i + 1) * (j + 1))

private lemma localOver_mul (i : ℕ) : localOver i * pfactor (-1) 1 1 i = pfactor 1 1 1 i := by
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

private lemma overG_mul_B : overG * B = 1 := by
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

private lemma B_mul_U17_overG : B * U 17 overG = U 17 (B ^ 16) := by
  have h1 : overG * B ^ 17 = B ^ 16 := by
    calc overG * B ^ 17 = (overG * B) * B ^ 16 := by ring
      _ = B ^ 16 := by rw [overG_mul_B, one_mul]
  rw [frob B] at h1
  have h2 := congrArg (U 17) h1
  rw [U_mul_V 17 (by decide) overG B, mul_comm] at h2
  exact h2

/-! ### Algebraic mod-8 vanishing of `A^4 * B^7 * (A^4 - B^4)` -/

private def SupportedMod (m r : ℕ) (f : S) : Prop :=
  ∀ n : ℕ, n % m ≠ r → coeff n f = 0

private lemma supportedMod_zero (m r : ℕ) : SupportedMod m r (0 : S) := by
  intro n _; simp

private lemma supportedMod_one (m : ℕ) (_hm : 0 < m) : SupportedMod m 0 (1 : S) := by
  intro n hn
  have hn0 : n ≠ 0 := by intro h; subst h; exact hn (by simp)
  simp [coeff_one, hn0]

private lemma supportedMod_add {m r : ℕ} {f g : S}
    (hf : SupportedMod m r f) (hg : SupportedMod m r g) : SupportedMod m r (f + g) := by
  intro n hn; simp [hf n hn, hg n hn]

private lemma supportedMod_sub {m r : ℕ} {f g : S}
    (hf : SupportedMod m r f) (hg : SupportedMod m r g) : SupportedMod m r (f - g) := by
  intro n hn; simp [hf n hn, hg n hn]

private lemma supportedMod_smul {m r : ℕ} {f : S} (c : K)
    (hf : SupportedMod m r f) : SupportedMod m r (C c * f) := by
  intro n hn; simp [coeff_C_mul, hf n hn]

private lemma supportedMod_mul {m r1 r2 : ℕ} (_hm : 0 < m) {f g : S}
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

private lemma supportedMod_of_dvd {m1 m2 r : ℕ} (hd : m1 ∣ m2) {f : S}
    (hf : SupportedMod m2 r f) : SupportedMod m1 (r % m1) f := by
  intro n hn
  apply hf n
  intro h
  apply hn
  obtain ⟨k, rfl⟩ := hd
  rw [← h, Nat.mod_mul_right_mod]

private lemma supportedMod_pow_zero {m : ℕ} (hm : 0 < m) {f : S}
    (hf : SupportedMod m 0 f) (k : ℕ) : SupportedMod m 0 (f ^ k) := by
  induction k with
  | zero => exact supportedMod_one m hm
  | succ k ih =>
    rw [pow_succ]
    simpa using supportedMod_mul hm ih hf

private lemma supportedMod_V4_A : SupportedMod 4 0 (V 4 A) := by
  intro n hn
  rw [coeff_v]
  split_ifs with h
  · exfalso; apply hn; omega
  · rfl

private lemma supportedMod_V16_A : SupportedMod 8 0 (V 16 A) := by
  intro n hn
  rw [coeff_v]
  split_ifs with h
  · exfalso; apply hn; omega
  · rfl

private lemma sq_odd_mod8 (j : ℤ) (hj : ¬ (2 : ℤ) ∣ j) : sq j % 8 = 1 := by
  have h1 : (j ^ 2) % 8 = 1 := by
    have : j % 8 = 1 ∨ j % 8 = 3 ∨ j % 8 = 5 ∨ j % 8 = 7 := by omega
    rcases this with h | h | h | h <;> { rw [pow_two, Int.mul_emod, h]; norm_num }
  have h2 := cast_sq j
  omega

private lemma coeff_V4_A (n : ℕ) :
    coeff n (V 4 A) = if 4 ∣ n then ∑' j : ℤ, if n = 4 * sq j then (1 : K) else 0 else 0 := by
  rw [coeff_v]
  split_ifs with h
  · rw [A, coeff_theta]
    refine tsum_congr fun j => ?_
    by_cases he : n / 4 = sq j
    · rw [if_pos he, if_pos (by obtain ⟨k, rfl⟩ := h; simp_all)]
    · rw [if_neg he, if_neg (by intro he2; apply he; omega)]
  · rfl

private lemma tsum_even_of_zero {f : ℤ → K} (hodd : ∀ j : ℤ, ¬ (2 : ℤ) ∣ j → f j = 0) :
    (∑' j : ℤ, f j) = ∑' k : ℤ, f (2 * k) := by
  have h1 : (∑' j : ℤ, f j) = ∑' j : ℤ, Set.indicator {j : ℤ | (2 : ℤ) ∣ j} f j := by
    refine tsum_congr fun j => ?_
    by_cases h : (2 : ℤ) ∣ j <;> simp [Set.indicator, h, hodd]
  have h2 : (∑' j : ℤ, Set.indicator {j : ℤ | (2 : ℤ) ∣ j} f j) =
      ∑' j : {j : ℤ // (2 : ℤ) ∣ j}, f j.val :=
    (_root_.tsum_subtype {j : ℤ | (2 : ℤ) ∣ j} f).symm
  rw [h1, h2, ← evenInt.tsum_eq]
  rfl

private lemma supportedMod_y : SupportedMod 8 1 (A - V 4 A) := by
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

private lemma supportedMod_V4_y : SupportedMod 8 4 (V 4 (A - V 4 A)) := by
  intro n hn
  rw [coeff_v]
  split_ifs with h
  · obtain ⟨k, rfl⟩ := h
    rw [Nat.mul_div_cancel_left _ (by decide)]
    apply supportedMod_y
    intro hk; apply hn; omega
  · rfl

private lemma supportedMod_x4 : SupportedMod 8 4 (V 4 A - V 16 A) := by
  have h : V 4 (A - V 4 A) = V 4 A - V 16 A := by
    rw [V_sub, V_mul]
  rw [← h]
  exact supportedMod_V4_y

private lemma y_pow_four :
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

private lemma coeff_rem_mod8_eq_zero (n : ℕ) (hn : n % 8 = 3) :
    coeff n (A ^ 4 * B ^ 7 * (A ^ 4 - B ^ 4)) = 0 := by
  set x0 := V 16 A
  set x4 := V 4 A - V 16 A
  set x := V 4 A
  set y := A - V 4 A
  have hx04 : x = x0 + x4 := by simp [x, x0, x4]
  have hA : A = x + y := by simp [x, y]
  have hB : B = x - y := by
    have ht := theta_add
    linear_combination ht
  have hx_mod4 : SupportedMod 4 0 x := supportedMod_V4_A
  have hy_mod4 : SupportedMod 4 1 y := supportedMod_of_dvd (by decide) supportedMod_y
  have hy4_mod4 : SupportedMod 4 0 (y ^ 4) := by
    have h4 : y ^ 4 = y * y * (y * y) := by ring
    rw [h4]
    simpa using supportedMod_mul (by decide)
      (supportedMod_mul (by decide) hy_mod4 hy_mod4)
      (supportedMod_mul (by decide) hy_mod4 hy_mod4)
  have hx0_mod8 : SupportedMod 8 0 x0 := supportedMod_V16_A
  have hx4_mod8 : SupportedMod 8 4 x4 := supportedMod_x4
  have hy_mod8 : SupportedMod 8 1 y := supportedMod_y
  set Q0 : S := 64 * x ^ 7 * y ^ 4 * (x ^ 4 - y ^ 4)
  set Q1 : S := 8 * x ^ 2 * (x ^ 4 - y ^ 4) * (x ^ 8 - 6 * x ^ 4 * y ^ 4 - 3 * y ^ 8)
  set Q2 : S := -8 * x * (x ^ 4 - y ^ 4) * (3 * x ^ 8 + 6 * x ^ 4 * y ^ 4 - y ^ 8)
  have hQ0 : SupportedMod 4 0 Q0 := by
    have h1 := supportedMod_pow_zero (by decide) hx_mod4 7
    have h2 := supportedMod_sub (supportedMod_pow_zero (by decide) hx_mod4 4) hy4_mod4
    have h64 := supportedMod_smul (64 : K) (supportedMod_mul (by decide) h1 hy4_mod4)
    rw [show (C (64 : K) * (x ^ 7 * y ^ 4)) = 64 * x ^ 7 * y ^ 4 by
      rw [map_ofNat]; ring] at h64
    simpa [Q0] using supportedMod_mul (by decide) h64 h2
  have hQ1 : SupportedMod 4 0 Q1 := by
    have h1 := supportedMod_pow_zero (by decide) hx_mod4 2
    have h2 := supportedMod_sub (supportedMod_pow_zero (by decide) hx_mod4 4) hy4_mod4
    have hy8 : SupportedMod 4 0 (y ^ 8) := by
      rw [show y ^ 8 = (y ^ 4) ^ 2 by ring]
      exact supportedMod_pow_zero (by decide) hy4_mod4 2
    have h3 : SupportedMod 4 0 (x ^ 8 - 6 * x ^ 4 * y ^ 4 - 3 * y ^ 8) := by
      refine supportedMod_sub (supportedMod_sub (supportedMod_pow_zero (by decide) hx_mod4 8) ?_) ?_
      · have hm := supportedMod_smul (6 : K)
          (supportedMod_mul (by decide) (supportedMod_pow_zero (by decide) hx_mod4 4) hy4_mod4)
        rwa [map_ofNat, ← mul_assoc] at hm
      · have hm := supportedMod_smul (3 : K) hy8
        rwa [map_ofNat] at hm
    have h8 := supportedMod_smul (8 : K) (supportedMod_mul (by decide) h1 h2)
    rw [show C (8 : K) * (x ^ 2 * (x ^ 4 - y ^ 4)) = 8 * x ^ 2 * (x ^ 4 - y ^ 4) by
      rw [map_ofNat]; ring] at h8
    simpa [Q1] using supportedMod_mul (by decide) h8 h3
  have hQ2 : SupportedMod 4 0 Q2 := by
    have h2 := supportedMod_sub (supportedMod_pow_zero (by decide) hx_mod4 4) hy4_mod4
    have hy8 : SupportedMod 4 0 (y ^ 8) := by
      rw [show y ^ 8 = (y ^ 4) ^ 2 by ring]
      exact supportedMod_pow_zero (by decide) hy4_mod4 2
    have h3 : SupportedMod 4 0 (3 * x ^ 8 + 6 * x ^ 4 * y ^ 4 - y ^ 8) := by
      refine supportedMod_sub (supportedMod_add ?_ ?_) hy8
      · have hm := supportedMod_smul (3 : K) (supportedMod_pow_zero (by decide) hx_mod4 8)
        rwa [map_ofNat] at hm
      · have hm := supportedMod_smul (6 : K)
          (supportedMod_mul (by decide) (supportedMod_pow_zero (by decide) hx_mod4 4) hy4_mod4)
        rwa [map_ofNat, ← mul_assoc] at hm
    have hm8 := supportedMod_smul (-8 : K) (supportedMod_mul (by decide) hx_mod4 h2)
    rw [map_neg, map_ofNat] at hm8
    rw [show (-8 : S) * (x * (x ^ 4 - y ^ 4)) = -8 * x * (x ^ 4 - y ^ 4) by ring] at hm8
    simpa [Q2] using supportedMod_mul (by decide) hm8 h3
  have hyQ1 : SupportedMod 4 1 (y * Q1) := by
    simpa using supportedMod_mul (by decide) hy_mod4 hQ1
  have hy2Q2 : SupportedMod 4 2 (y ^ 2 * Q2) := by
    have hy2 := supportedMod_mul (by decide) hy_mod4 hy_mod4
    rw [← pow_two] at hy2
    simpa using supportedMod_mul (by decide) hy2 hQ2
  set E4 : S := x0 ^ 4 + 6 * x0 ^ 2 * x4 ^ 2 + x4 ^ 4
  set O4 : S := 4 * x0 * x4 * (x0 ^ 2 + x4 ^ 2)
  have hE4_mod8 : SupportedMod 8 0 E4 := by
    have h04 := supportedMod_pow_zero (by decide) hx0_mod8 4
    have h02 : SupportedMod 8 0 (x0 ^ 2) := supportedMod_pow_zero (by decide) hx0_mod8 2
    have h42 : SupportedMod 8 0 (x4 ^ 2) := by
      rw [pow_two]; simpa using supportedMod_mul (by decide) hx4_mod8 hx4_mod8
    have h44 : SupportedMod 8 0 (x4 ^ 4) := by
      rw [show x4 ^ 4 = (x4 ^ 2) ^ 2 by ring]
      exact supportedMod_pow_zero (by decide) h42 2
    have hmid := supportedMod_smul (6 : K) (supportedMod_mul (by decide) h02 h42)
    rw [map_ofNat, ← mul_assoc] at hmid
    exact supportedMod_add (supportedMod_add h04 hmid) h44
  have hO4_mod8 : SupportedMod 8 4 O4 := by
    have h02 : SupportedMod 8 0 (x0 ^ 2) := supportedMod_pow_zero (by decide) hx0_mod8 2
    have h42 : SupportedMod 8 0 (x4 ^ 2) := by
      rw [pow_two]; simpa using supportedMod_mul (by decide) hx4_mod8 hx4_mod8
    have h01 := supportedMod_mul (by decide) hx0_mod8 hx4_mod8
    have hm := supportedMod_smul (4 : K) (supportedMod_mul (by decide) h01 (supportedMod_add h02 h42))
    rw [map_ofNat] at hm
    simpa [O4, mul_assoc] using hm
  have hy4_eq : y ^ 4 = 2 * O4 := by
    have := y_pow_four
    change y ^ 4 = 8 * x0 * x4 * (x0 ^ 2 + x4 ^ 2) at this
    rw [this]; unfold O4; ring
  have hx4_eq : x ^ 4 = E4 + O4 := by
    rw [hx04]; unfold E4 O4; ring
  have hP3_eq : 64 * y ^ 7 * x ^ 4 * (x ^ 4 - y ^ 4) = 64 * y ^ 7 * (E4 ^ 2 - O4 ^ 2) := by
    rw [hx4_eq, hy4_eq]
    ring
  have hP3_mod8 : SupportedMod 8 7 (64 * y ^ 7 * (E4 ^ 2 - O4 ^ 2)) := by
    have hy7 : SupportedMod 8 7 (y ^ 7) := by
      have hy2 : SupportedMod 8 2 (y ^ 2) := by
        rw [pow_two]; simpa using supportedMod_mul (by decide) hy_mod8 hy_mod8
      have hy4 : SupportedMod 8 4 (y ^ 4) := by
        rw [show y ^ 4 = y ^ 2 * y ^ 2 by ring]
        simpa using supportedMod_mul (by decide) hy2 hy2
      have hy3 : SupportedMod 8 3 (y ^ 3) := by
        rw [show y ^ 3 = y ^ 2 * y by ring]
        simpa using supportedMod_mul (by decide) hy2 hy_mod8
      rw [show y ^ 7 = y ^ 4 * y ^ 3 by ring]
      simpa using supportedMod_mul (by decide) hy4 hy3
    have hEO : SupportedMod 8 0 (E4 ^ 2 - O4 ^ 2) := by
      have hE2 := supportedMod_pow_zero (by decide) hE4_mod8 2
      have hO2 : SupportedMod 8 0 (O4 ^ 2) := by
        rw [pow_two]; simpa using supportedMod_mul (by decide) hO4_mod8 hO4_mod8
      exact supportedMod_sub hE2 hO2
    have h64 := supportedMod_smul (64 : K) (supportedMod_mul (by decide) hy7 hEO)
    rw [map_ofNat] at h64
    simpa [mul_assoc] using h64
  have hdecomp : A ^ 4 * B ^ 7 * (A ^ 4 - B ^ 4) =
      Q0 + y * Q1 + y ^ 2 * Q2 + 64 * y ^ 7 * x ^ 4 * (x ^ 4 - y ^ 4) := by
    rw [hA, hB]
    unfold Q0 Q1 Q2
    ring
  rw [hdecomp, hP3_eq]
  simp only [map_add]
  rw [hQ0 n (by omega), hyQ1 n (by omega), hy2Q2 n (by omega), hP3_mod8 n (by omega)]
  ring

end

end WeiMod17

namespace ModularH3

open Complex UpperHalfPlane Filter Topology Asymptotics
open Matrix Matrix.SpecialLinearGroup ModularForm
open scoped Real MatrixGroups CongruenceSubgroup Manifold

noncomputable section

private def Γ₀4 : Subgroup (GL (Fin 2) ℝ) :=
  ((CongruenceSubgroup.Gamma0 4 : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ))

private instance : Γ₀4.IsArithmetic := by
  unfold Γ₀4
  infer_instance

private lemma Gamma04_le_SL : Γ₀4 ≤ 𝒮ℒ := by
  rintro g ⟨γ, _, rfl⟩
  exact ⟨γ, rfl⟩

private lemma one_mem_strictPeriods_Gamma04 : (1 : ℝ) ∈ Γ₀4.strictPeriods := by
  rw [Subgroup.mem_strictPeriods_iff]
  refine ⟨ModularGroup.T, ?_, ?_⟩
  · change ((ModularGroup.T 1 0 : ℤ) : ZMod 4) = 0
    decide
  · ext i j
    change ((ModularGroup.T i j : ℤ) : ℝ) = _
    fin_cases i <;> fin_cases j <;> simp [ModularGroup.T]

private def g04Rep (i : Fin 6) : SL(2, ℤ) :=
  match i with
  | 0 => 1
  | 1 => ModularGroup.S
  | 2 => ModularGroup.T * ModularGroup.S
  | 3 => ModularGroup.T ^ 2 * ModularGroup.S
  | 4 => ModularGroup.T ^ 3 * ModularGroup.S
  | 5 => ⟨!![1, 0; 2, 1], by decide⟩

private def g04RepInv (i : Fin 6) : SL(2, ℤ) :=
  match i with
  | 0 => 1
  | 1 => ⟨!![0, 1; -1, 0], by decide⟩
  | 2 => ⟨!![0, 1; -1, 1], by decide⟩
  | 3 => ⟨!![0, 1; -1, 2], by decide⟩
  | 4 => ⟨!![0, 1; -1, 3], by decide⟩
  | 5 => ⟨!![1, 0; -2, 1], by decide⟩

private lemma g04Rep_mul_inv (i : Fin 6) : g04Rep i * g04RepInv i = 1 := by
  fin_cases i <;> decide

private lemma mod4_coset_aux (a b c d : ZMod 4) (hdet : a * d - b * c = 1) :
    c = 0 ∨ (-a = 0) ∨ (-a + c = 0) ∨ (-a + 2 * c = 0) ∨ (-a + 3 * c = 0) ∨
      (-2 * a + c = 0) := by
  revert a b c d hdet
  decide

private lemma g04Rep_surjective (γ : SL(2, ℤ)) :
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

private lemma card_quot_Gamma04_le :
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

private lemma isBigO_qParam_pow_of_coeff_zero {f : ModularForm Γ₀4 8}
    (h0 : ∀ n ≤ 4, (qExpansion 1 f).coeff n = 0) :
    (f : ℍ → ℂ) =O[atImInfty] fun τ : ℍ => Real.exp (-2 * π * 5 * τ.im) := by
  have hf := ModularForm.hasSum_qExpansion (f := f) one_pos one_mem_strictPeriods_Gamma04
  have hts : ∀ τ : ℍ, f τ = Function.Periodic.qParam 1 τ ^ 5 *
      ∑' m : ℕ, (qExpansion 1 f).coeff (m + 5) * Function.Periodic.qParam 1 τ ^ m := by
    intro τ
    have hsum := (hasSum_nat_add_iff' 5).mpr (hf τ)
    have hz : ∑ i ∈ Finset.range 5, (qExpansion 1 f).coeff i * Function.Periodic.qParam 1 τ ^ i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [h0 i (by rw [Finset.mem_range] at hi; omega), zero_mul]
    rw [hz, sub_zero] at hsum
    rw [← hsum.tsum_eq]
    have hs5 : Summable (fun m : ℕ => (qExpansion 1 f).coeff (m + 5) * Function.Periodic.qParam 1 τ ^ m) := by
      have hq : ‖Function.Periodic.qParam 1 τ‖ < 1 := Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos
      have hsum_cf := (UpperHalfPlane.hasSum_qExpansion_of_norm_lt one_pos
        (SlashInvariantFormClass.periodic_comp_ofComplex f one_mem_strictPeriods_Gamma04)
        f.holo' (ModularFormClass.bdd_at_infty f) hq).summable
      rw [← summable_nat_add_iff 5] at hsum_cf
      have hq1 : Function.Periodic.qParam 1 τ ≠ 0 := by
        simp [Function.Periodic.qParam, Complex.exp_ne_zero]
      have hs' := hsum_cf.mul_left ((Function.Periodic.qParam 1 τ ^ 5)⁻¹)
      refine hs'.congr fun m => ?_
      simp only [smul_eq_mul, pow_add]
      field_simp [hq1]
    rw [← hs5.tsum_mul_left]
    refine tsum_congr fun m => ?_
    rw [pow_add]
    ring
  have hqhalf : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hsum_half : Summable (fun m : ℕ => ‖(qExpansion 1 f).coeff (m + 5)‖ * (1 / 2 : ℝ) ^ m) := by
    have hs := (UpperHalfPlane.hasSum_qExpansion_of_norm_lt one_pos
      (SlashInvariantFormClass.periodic_comp_ofComplex f one_mem_strictPeriods_Gamma04)
      f.holo' (ModularFormClass.bdd_at_infty f) hqhalf).summable.norm
    rw [← summable_nat_add_iff 5] at hs
    have hs2 := hs.mul_left ((2 : ℝ) ^ 5)
    refine hs2.congr fun m => ?_
    simp only [smul_eq_mul, norm_mul, norm_pow, norm_div, norm_one, Complex.norm_two]
    ring
  set C := ∑' m : ℕ, ‖(qExpansion 1 f).coeff (m + 5)‖ * (1 / 2 : ℝ) ^ m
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
  have hrw : ((5 : ℕ) : ℝ) * (-2 * π * τ.im) = -2 * π * 5 * τ.im := by norm_num; ring
  rw [hrw, mul_comm C]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have hsub : ∀ m : ℕ, ‖(qExpansion 1 f).coeff (m + 5) * Function.Periodic.qParam 1 τ ^ m‖ ≤
      ‖(qExpansion 1 f).coeff (m + 5)‖ * (1 / 2 : ℝ) ^ m := by
    intro m
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hq_le m) (norm_nonneg _)
  have hs1 : Summable (fun m : ℕ => (qExpansion 1 f).coeff (m + 5) * Function.Periodic.qParam 1 τ ^ m) := by
    have hq : ‖Function.Periodic.qParam 1 τ‖ < 1 := Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos
    have hsum_cf := (UpperHalfPlane.hasSum_qExpansion_of_norm_lt one_pos
      (SlashInvariantFormClass.periodic_comp_ofComplex f one_mem_strictPeriods_Gamma04)
      f.holo' (ModularFormClass.bdd_at_infty f) hq).summable
    rw [← summable_nat_add_iff 5] at hsum_cf
    have hq1 : Function.Periodic.qParam 1 τ ≠ 0 := by
      simp [Function.Periodic.qParam, Complex.exp_ne_zero]
    have hs' := hsum_cf.mul_left ((Function.Periodic.qParam 1 τ ^ 5)⁻¹)
    refine hs'.congr fun m => ?_
    simp only [smul_eq_mul, pow_add]
    field_simp [hq1]
  have hs1n := hs1.norm
  exact (norm_tsum_le_tsum_norm hs1n).trans (hs1n.tsum_mono hsum_half hsub)

private lemma sturm_bound_Gamma04 (f : ModularForm Γ₀4 8)
    (h0 : ∀ n ≤ 4, (qExpansion 1 f).coeff n = 0) : f = 0 := by
  rw [← DFunLike.coe_injective.eq_iff, FunLike.coe_zero, ← ModularForm.norm_eq_zero_iff (ℋ := 𝒮ℒ)]
  let d := Nat.card (𝒮ℒ ⧸ Γ₀4.subgroupOf 𝒮ℒ)
  let N : ModularForm 𝒮ℒ (8 * d) := ModularForm.norm 𝒮ℒ f
  change N = 0
  have hd : d ≤ 6 := card_quot_Gamma04_le
  have hwt : (8 * d : ℤ).toNat / 12 ≤ 4 := by
    have : 8 * d ≤ 48 := by omega
    rw [show (8 * (d : ℤ) : ℤ) = ↑(8 * d) from rfl, Int.toNat_natCast]
    omega
  have hcoeff0 : ∀ n ≤ 4, (qExpansion 1 N).coeff n = 0 := by
    have hdec : (N : ℍ → ℂ) =O[atImInfty] fun τ : ℍ => Real.exp (-2 * π * 5 * τ.im) := by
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
          fun τ : ℍ => Real.exp (-2 * π * 5 * τ.im) := by
        have hq1 : (fun τ => SlashInvariantForm.quotientFunc f (⟦1⟧ : Q) τ) = (f : ℍ → ℂ) := by
          ext τ
          change ((f : ℍ → ℂ) ∣[(8 : ℤ)] (1 : GL (Fin 2) ℝ)⁻¹) τ = f τ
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
        ‖(qExpansion 1 N).coeff n‖ ≤ C * Real.exp (-2 * π * (5 - n : ℝ) * t) := by
      intro t ht
      have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right T0 1) ht)
      have hint := ModularFormClass.qExpansion_coeff_eq_intervalIntegral (f := N)
        one_pos one_mem_strictPeriods_SL n ht0
      rw [hint, show (1 : ℂ) / ↑(1 : ℝ) = 1 by norm_num, one_mul]
      have hle : ∀ u ∈ Set.Icc (0 : ℝ) 1,
          ‖1 / Function.Periodic.qParam 1 ((u : ℂ) + t * Complex.I) ^ n *
            N ⟨u + t * Complex.I, by simpa using ht0⟩‖ ≤
            C * Real.exp (-2 * π * (5 - n : ℝ) * t) := by
        intro u _
        have hnorm_q : ‖Function.Periodic.qParam 1 ((u : ℂ) + t * Complex.I)‖ = Real.exp (-2 * π * t) := by
          rw [Function.Periodic.qParam, Complex.norm_exp]
          have hre : (2 * ↑π * Complex.I * ((u : ℂ) + t * Complex.I) / ↑(1 : ℝ)).re = -2 * π * t := by
            simp [Complex.add_re]
          rw [hre]
        have hN_le := hT0 t (le_trans (le_max_left T0 1) ht) ⟨u + t * Complex.I, by simpa using ht0⟩
          (by simp)
        rw [Real.norm_of_nonneg (Real.exp_pos _).le] at hN_le
        have hN_le' : ‖N ⟨u + t * Complex.I, by simpa using ht0⟩‖ ≤ C * Real.exp (-2 * π * 5 * t) := by
          simpa using hN_le
        rw [norm_mul, norm_div, norm_one, norm_pow, hnorm_q, ← Real.exp_nat_mul]
        calc ((1 : ℝ) / Real.exp (↑n * (-2 * π * t))) * ‖N ⟨↑u + ↑t * Complex.I, _⟩‖
            ≤ Real.exp (2 * π * n * t) * (C * Real.exp (-2 * π * 5 * t)) := by
              refine mul_le_mul ?_ hN_le' (norm_nonneg _) (Real.exp_pos _).le
              simp only [one_div, ← Real.exp_neg]
              apply le_of_eq; congr 1; ring
          _ = C * Real.exp (-2 * π * (5 - n : ℝ) * t) := by
              rw [mul_left_comm, ← Real.exp_add]
              congr 2; ring
      have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (C := C * Real.exp (-2 * π * (5 - n : ℝ) * t)) fun u hu => by
          rw [Set.uIoc_of_le zero_le_one] at hu
          exact hle u ⟨hu.1.le, hu.2⟩
      simpa using hnorm_int
    have htend : Tendsto (fun t : ℝ => C * Real.exp (-2 * π * (5 - n : ℝ) * t)) atTop (𝓝 0) := by
      have hpos : 0 < 2 * π * (5 - n : ℝ) := by
        have h5n : (0 : ℝ) < 5 - n := by exact_mod_cast (show 0 < (5 : ℤ) - n by omega)
        positivity
      have hlim : Tendsto (fun t : ℝ => Real.exp (-(2 * π * (5 - n : ℝ) * t))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atBot_iff.mpr (tendsto_id.const_mul_atTop hpos))
      rw [show (fun t : ℝ => C * Real.exp (-2 * π * (5 - n : ℝ) * t)) =
          fun t => C * Real.exp (-(2 * π * (5 - n : ℝ) * t)) by ext t; ring_nf]
      simpa using hlim.const_mul C
    have hnorm0 : ‖(qExpansion 1 N).coeff n‖ ≤ 0 := by
      refine ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨max T0 1, fun t ht => hbd t ht⟩)
    exact norm_le_zero_iff.mp hnorm0
  refine ModularForm.sturm_bound_levelOne ?_
  have hlt : ((↑((8 * d : ℤ).toNat / 12) : ℕ∞)) < 5 := by
    exact_mod_cast (by omega : (8 * d : ℤ).toNat / 12 < 5)
  refine lt_of_lt_of_le hlt ?_
  exact PowerSeries.nat_le_order _ 5 fun i hi => hcoeff0 i (by omega)

/-! ### Block 3: Theta functions, `Γ₀(4)` generators, cusp boundedness, and Shimura multiplier -/

private def V_mat : SL(2, ℤ) := ⟨!![1, 0; 4, 1], by decide⟩

private lemma V_mat_mem : V_mat ∈ CongruenceSubgroup.Gamma0 4 := by
  change ((V_mat 1 0 : ℤ) : ZMod 4) = 0
  decide

private def A_fun (τ : ℍ) : ℂ := jacobiTheta (2 * (τ : ℂ))
private def B_fun (τ : ℍ) : ℂ := jacobiTheta (2 * (τ : ℂ) + 1)

private lemma mdiff_A_fun : MDiff A_fun := by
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

private lemma mdiff_B_fun : MDiff B_fun := by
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

private lemma A_fun_T (τ : ℍ) : A_fun (ModularGroup.T • τ) = A_fun τ := by
  simp only [A_fun, modular_T_smul, UpperHalfPlane.coe_vadd, ofReal_one]
  rw [show 2 * (1 + (τ : ℂ)) = 2 + 2 * (τ : ℂ) by ring]
  exact jacobiTheta_two_add _

private lemma B_fun_T (τ : ℍ) : B_fun (ModularGroup.T • τ) = B_fun τ := by
  simp only [B_fun, modular_T_smul, UpperHalfPlane.coe_vadd, ofReal_one]
  rw [show 2 * (1 + (τ : ℂ)) + 1 = 2 + (2 * (τ : ℂ) + 1) by ring]
  exact jacobiTheta_two_add _

private lemma cpow_half_sq {w : ℂ} (hw : w ≠ 0) : (w ^ (1 / 2 : ℂ)) ^ 2 = w := by
  rw [pow_two, ← Complex.cpow_add _ _ hw]
  norm_num

private lemma cpow_half_re_pos_of_re_pos {w : ℂ} (hw : 0 < w.re) :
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

private lemma cpow_half_pos_of_im_pos {w : ℂ} (hw : 0 < w.im) :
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

private lemma eq_of_sq_eq_of_re_pos {u v w : ℂ} (hu : u ^ 2 = w) (hv : v ^ 2 = w)
    (hur : 0 < u.re) (hvr : 0 < v.re) : u = v := by
  have h : (u - v) * (u + v) = 0 := by linear_combination hu - hv
  have hne : u + v ≠ 0 := fun hz => by
    have := congrArg Complex.re hz
    simp only [Complex.add_re, Complex.zero_re] at this
    linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hne)

private lemma mul_cpow_half_of_re_pos {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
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

private lemma V_mat_smul (τ : ℍ) :
    ((V_mat • τ : ℍ) : ℂ) = (τ : ℂ) / (4 * (τ : ℂ) + 1) := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp [V_mat]

private lemma A_fun_V (τ : ℍ) :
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

private lemma B_fun_V (τ : ℍ) :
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

private lemma near_int_div (x y : ℤ) (hy : y ≠ 0) :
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

private lemma SL2Z_coe_neg_one :
    ((-1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![(-1 : ℤ), 0; 0, -1] := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

private def T_zpow_mat (k : ℤ) : SL(2, ℤ) :=
  ⟨!![1, k; 0, 1], by simp [Matrix.det_fin_two]⟩

private lemma T_zpow_mat_eq (k : ℤ) : ModularGroup.T ^ k = T_zpow_mat k := by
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

private def V_mat_zpow_mat (k : ℤ) : SL(2, ℤ) :=
  ⟨!![1, 0; 4 * k, 1], by simp [Matrix.det_fin_two]⟩

private lemma V_mat_zpow_mat_eq (k : ℤ) : V_mat ^ k = V_mat_zpow_mat k := by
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

private lemma SL2Z_generated :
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

private lemma Gamma0_4_generated :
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

private lemma slash_SL2Z_apply (k : ℤ) (f : ℍ → ℂ) (γ : SL(2, ℤ)) (τ : ℍ) :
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

private lemma neg_one_SL_smul (τ : ℍ) : (-1 : SL(2, ℤ)) • τ = τ := by
  ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp [eq_intCast]

private lemma mapGL_mem_Gamma04_iff (g : GL (Fin 2) ℝ) :
    g ∈ Γ₀4 ↔ ∃ γ ∈ CongruenceSubgroup.Gamma0 4, SpecialLinearGroup.mapGL ℝ γ = g := by
  rfl

private def mkModularForm_Gamma04 {k : ℤ} (hk_even : Even k) (f : ℍ → ℂ)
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

private def intSplitNat : ℕ ⊕ ℕ ≃ ℤ where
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

private lemma norm_jacobiTheta_term_eq (n : ℤ) (z : ℂ) :
    ‖Complex.exp (↑Real.pi * Complex.I * ↑n ^ 2 * z)‖ =
      Real.exp (-Real.pi * (n : ℝ) ^ 2 * z.im) := by
  rw [Complex.norm_exp]
  congr 1
  rw [show (↑n : ℂ) ^ 2 = ((n ^ 2 : ℤ) : ℂ) by push_cast; ring]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im]
  push_cast
  ring

private lemma summable_jacobiTheta_bound {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : c ≤ z.im) :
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

private lemma summable_jacobiTheta {z : ℂ} (hz : 0 < z.im) :
    Summable (fun n : ℤ => Complex.exp (↑Real.pi * Complex.I * ↑n ^ 2 * z)) :=
  (summable_jacobiTheta_bound hz le_rfl).1

private lemma norm_jacobiTheta_le_of_im_ge {c : ℝ} (hc : 0 < c) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℂ, c ≤ z.im → ‖jacobiTheta z‖ ≤ B :=
  ⟨2 * (1 - Real.exp (-Real.pi * c))⁻¹,
    mul_nonneg (by norm_num) (inv_nonneg.mpr (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])))),
    fun _ hz => (summable_jacobiTheta_bound hc hz).2⟩

private def intEvenOddEquiv : ℤ ⊕ ℤ ≃ ℤ where
  toFun s := match s with
    | Sum.inl k => 2 * k
    | Sum.inr k => 2 * k + 1
  invFun n := if n % 2 = 0 then Sum.inl (n / 2) else Sum.inr ((n - 1) / 2)
  left_inv s := by rcases s with k | k <;> simp
  right_inv n := by by_cases h : n % 2 = 0 <;> simp [h] <;> omega

private lemma jacobiTheta_split {z : ℂ} (hz : 0 < z.im) :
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

private lemma jacobiTheta_one_add_eq {z : ℂ} (hz : 0 < z.im) :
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

private def θ₃ (τ : ℍ) : ℂ := jacobiTheta (τ : ℂ)
private def θ₄ (τ : ℍ) : ℂ := jacobiTheta ((τ : ℂ) + 1)
private def θ₂ (τ : ℍ) : ℂ := jacobiTheta ((τ : ℂ) / 4) - jacobiTheta (τ : ℂ)

private lemma θ₃_T (τ : ℍ) : θ₃ (ModularGroup.T • τ) = θ₄ τ := by
  simp only [θ₃, θ₄, modular_T_smul, UpperHalfPlane.coe_vadd, ofReal_one, add_comm]

private lemma θ₄_T (τ : ℍ) : θ₄ (ModularGroup.T • τ) = θ₃ τ := by
  simp only [θ₄, θ₃, modular_T_smul, UpperHalfPlane.coe_vadd, ofReal_one]
  rw [show 1 + (τ : ℂ) + 1 = 2 + (τ : ℂ) by ring]
  exact jacobiTheta_two_add _

private lemma θ₂_eq_odd_tsum (τ : ℍ) :
    θ₂ τ = ∑' k : ℤ, Complex.exp (↑Real.pi * Complex.I * ↑(2 * k + 1) ^ 2 * ((τ : ℂ) / 4)) := by
  have hz4 : 0 < ((τ : ℂ) / 4).im := by simp; linarith [τ.im_pos]
  have hs := jacobiTheta_split hz4
  have h4 : 4 * ((τ : ℂ) / 4) = (τ : ℂ) := by ring
  rw [h4] at hs
  unfold θ₂
  linear_combination hs

private lemma θ₂_T (τ : ℍ) :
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

private lemma θ₃_S (τ : ℍ) :
    θ₃ (ModularGroup.S • τ) = (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) * θ₃ τ :=
  jacobiTheta_S_smul τ

private lemma θ₄_S (τ : ℍ) :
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

private lemma S_smul_S (τ : ℍ) : ModularGroup.S • (ModularGroup.S • τ) = τ := by
  have hS : ∀ w : ℍ, ((ModularGroup.S • w : ℍ) : ℂ) = -(w : ℂ)⁻¹ := fun w => by
    rw [modular_S_smul]; simp
  ext
  rw [hS, hS, inv_neg, neg_neg, inv_inv]

private lemma θ₂_S (τ : ℍ) :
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

private def Θ4 (i : Fin 3) (τ : ℍ) : ℂ :=
  match i with
  | 0 => (θ₃ τ) ^ 4
  | 1 => (θ₄ τ) ^ 4
  | 2 => (θ₂ τ) ^ 4

private lemma cpow_half_pow_four {w : ℂ} (hw : w ≠ 0) :
    (w ^ (1 / 2 : ℂ)) ^ 4 = w ^ 2 := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, cpow_half_sq hw]

private lemma Θ4_slash_scale {c : ℂ} {f : ℍ → ℂ} {γ : SL(2, ℤ)} :
    ((fun τ => c * f τ) ∣[(2 : ℤ)] γ) = fun τ => c * (f ∣[(2 : ℤ)] γ) τ := by
  ext τ
  simp only [slash_SL2Z_apply]
  ring

private lemma Θ4_SL2Z_perm (γ : SL(2, ℤ)) :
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

private lemma exists_SL2Z_upper_tri (P : Matrix (Fin 2) (Fin 2) ℤ) (hdet : 0 < P.det) :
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

private lemma mat_denom_ne_zero (P : Matrix (Fin 2) (Fin 2) ℤ) (hdet : 0 < P.det) (τ : ℍ) :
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

private lemma mat_act_im_pos (P : Matrix (Fin 2) (Fin 2) ℤ) (hdet : 0 < P.det) (τ : ℍ) :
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

private def matAct (P : Matrix (Fin 2) (Fin 2) ℤ) (hdet : 0 < P.det) (τ : ℍ) : ℍ :=
  ⟨((P 0 0 : ℂ) * (τ : ℂ) + (P 0 1 : ℂ)) / ((P 1 0 : ℂ) * (τ : ℂ) + (P 1 1 : ℂ)),
    mat_act_im_pos P hdet τ⟩

private lemma matAct_SL2Z (γ : SL(2, ℤ)) (τ : ℍ) :
    matAct (γ : Matrix (Fin 2) (Fin 2) ℤ) (by rw [γ.det_coe]; norm_num) τ = γ • τ := by
  ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  rfl

private lemma matAct_mul (P Q : Matrix (Fin 2) (Fin 2) ℤ) (hP : 0 < P.det) (hQ : 0 < Q.det) (τ : ℍ) :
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

private lemma norm_jacobiTheta_matAct_le (P : Matrix (Fin 2) (Fin 2) ℤ) (hdet : 0 < P.det) :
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

private lemma upper_tri_factor_bound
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

private lemma isBoundedAtImInfty_slash_of_bound {k : ℤ} {f : ℍ → ℂ} {γ : SL(2, ℤ)}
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

private lemma isBoundedAtImInfty_add {f g : ℍ → ℂ}
    (hf : IsBoundedAtImInfty f) (hg : IsBoundedAtImInfty g) :
    IsBoundedAtImInfty (f + g) := by
  rw [UpperHalfPlane.isBoundedAtImInfty_iff] at hf hg ⊢
  obtain ⟨M₁, A₁, h₁⟩ := hf
  obtain ⟨M₂, A₂, h₂⟩ := hg
  refine ⟨M₁ + M₂, max A₁ A₂, fun τ hτ => ?_⟩
  exact (norm_add_le (f τ) (g τ)).trans
    (add_le_add (h₁ τ ((le_max_left _ _).trans hτ)) (h₂ τ ((le_max_right _ _).trans hτ)))

private lemma isBoundedAtImInfty_smul (c : ℂ) {f : ℍ → ℂ} (hf : IsBoundedAtImInfty f) :
    IsBoundedAtImInfty (c • f) := by
  rw [UpperHalfPlane.isBoundedAtImInfty_iff] at hf ⊢
  obtain ⟨M, A, h⟩ := hf
  refine ⟨‖c‖ * M, A, fun τ hτ => ?_⟩
  change ‖c * f τ‖ ≤ ‖c‖ * M
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (h τ hτ) (norm_nonneg _)

private lemma isBoundedAtImInfty_sum {ι : Type*} (s : Finset ι) (F : ι → ℍ → ℂ)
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

private def A4_mf : ModularForm Γ₀4 2 :=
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

private def B4_mf : ModularForm Γ₀4 2 :=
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

private def sqFib (m : ℕ) : Finset ℤ :=
  (Finset.Icc (-(m : ℤ)) (m : ℤ)).filter (fun j => j.natAbs ^ 2 = m)

private lemma mem_sqFib {m : ℕ} {j : ℤ} : j ∈ sqFib m ↔ j.natAbs ^ 2 = m := by
  simp only [sqFib, Finset.mem_filter, Finset.mem_Icc, and_iff_right_iff_imp]
  intro h
  have hle : j.natAbs ≤ j.natAbs ^ 2 := by
    cases hz : j.natAbs with
    | zero => simp
    | succ k => nlinarith
  omega

private lemma sqFib_disjoint {m n : ℕ} (h : m ≠ n) : Disjoint (sqFib m) (sqFib n) := by
  rw [Finset.disjoint_left]
  intro j hm hn
  rw [mem_sqFib] at hm hn
  exact h (hm.symm.trans hn)

private def aZ (m : ℕ) : ℤ := ∑ _j ∈ sqFib m, (1 : ℤ)
private def bZ (m : ℕ) : ℤ := ∑ j ∈ sqFib m, (-1 : ℤ) ^ j.natAbs

private lemma norm_aZ_le (m : ℕ) : ‖(aZ m : ℂ)‖ ≤ 2 * (m : ℝ) + 1 := by
  have hcard : (sqFib m).card ≤ 2 * m + 1 := by
    calc (sqFib m).card ≤ (Finset.Icc (-(m : ℤ)) (m : ℤ)).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
      _ = 2 * m + 1 := by rw [Int.card_Icc]; omega
  have ha : aZ m = ((sqFib m).card : ℤ) := by simp [aZ]
  rw [ha, Complex.norm_intCast]
  push_cast
  have hreal : ((sqFib m).card : ℝ) ≤ (2 * m + 1 : ℕ) := by exact_mod_cast hcard
  simpa using hreal

private lemma norm_bZ_le (m : ℕ) : ‖(bZ m : ℂ)‖ ≤ 2 * (m : ℝ) + 1 := by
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

private lemma norm_qParam_lt_one (τ : ℍ) : ‖Function.Periodic.qParam (1 : ℝ) (τ : ℂ)‖ < 1 := by
  rw [Function.Periodic.qParam, Complex.ofReal_one, div_one, Complex.norm_exp]
  have him : (2 * ↑Real.pi * Complex.I * (τ : ℂ)).re = -2 * Real.pi * τ.im := by
    simp [Complex.mul_re]
  rw [him, Real.exp_lt_one_iff]
  nlinarith [Real.pi_pos, τ.im_pos]

private lemma qParam_pow_hasSum_of_tsum {w : ℤ → ℂ} {c : ℕ → ℂ} {τ : ℍ} {Sval : ℂ}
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

private lemma int_sq_cast_C (j : ℤ) : (j : ℂ) ^ 2 = ((j.natAbs ^ 2 : ℕ) : ℂ) := by
  have h : (j : ℤ) ^ 2 = ((j.natAbs ^ 2 : ℕ) : ℤ) := by
    rcases Int.natAbs_eq j with hj | hj
    · conv_lhs => rw [hj]
      norm_cast
    · conv_lhs => rw [hj]
      rw [neg_sq]
      norm_cast
  simpa only [Int.cast_pow, Int.cast_natCast] using congrArg (Int.cast : ℤ → ℂ) h

private lemma A_fun_hasSum (τ : ℍ) :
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

private lemma B_fun_hasSum (τ : ℍ) :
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

private def intCauchyMul (u v : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ p ∈ HasAntidiagonal.antidiagonal n, u p.1 * v p.2

private def intCauchyPow4 (u : ℕ → ℤ) : ℕ → ℤ :=
  intCauchyMul (intCauchyMul u u) (intCauchyMul u u)

private lemma summable_norm_linear_qParam {u : ℕ → ℤ}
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

private lemma hasSum_intCauchyMul {u v : ℕ → ℤ} {x A B : ℂ}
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

private lemma hasSum_intCauchyPow4 {u : ℕ → ℤ} {x A : ℂ}
    (hu : HasSum (fun m => (u m : ℂ) • x ^ m) A)
    (hun : Summable (fun m => ‖(u m : ℂ) * x ^ m‖)) :
    HasSum (fun n => (intCauchyPow4 u n : ℂ) • x ^ n) (A ^ 4) := by
  obtain ⟨h2, hn2⟩ := hasSum_intCauchyMul hu hu hun hun
  obtain ⟨h4, _⟩ := hasSum_intCauchyMul h2 h2 hn2 hn2
  simpa only [intCauchyPow4, show (A * A) * (A * A) = A ^ 4 by ring] using h4

private lemma qExpansion_coeff_A4_mf (m : ℕ) :
    PowerSeries.coeff m (qExpansion 1 A4_mf) = (intCauchyPow4 aZ m : ℂ) := by
  symm
  refine ModularFormClass.qExpansion_coeff_unique (F := ModularForm Γ₀4 2)
    (c := fun n => (intCauchyPow4 aZ n : ℂ)) (f := A4_mf)
    one_pos one_mem_strictPeriods_Gamma04 (fun τ => ?_) m
  exact hasSum_intCauchyPow4 (A_fun_hasSum τ)
    (summable_norm_linear_qParam norm_aZ_le (norm_qParam_lt_one τ))

private lemma qExpansion_coeff_B4_mf (m : ℕ) :
    PowerSeries.coeff m (qExpansion 1 B4_mf) = (intCauchyPow4 bZ m : ℂ) := by
  symm
  refine ModularFormClass.qExpansion_coeff_unique (F := ModularForm Γ₀4 2)
    (c := fun n => (intCauchyPow4 bZ n : ℂ)) (f := B4_mf)
    one_pos one_mem_strictPeriods_Gamma04 (fun τ => ?_) m
  exact hasSum_intCauchyPow4 (B_fun_hasSum τ)
    (summable_norm_linear_qParam norm_bZ_le (norm_qParam_lt_one τ))

private lemma aZ_cast_mod17 (m : ℕ) :
    ((aZ m : ℤ) : ZMod 17) = PowerSeries.coeff m WeiMod17.A := by
  rw [WeiMod17.A, WeiMod17.coeff_theta]
  have hfin : (∑' j : ℤ, if m = WeiMod17.sq j then (1 : ZMod 17) else 0) =
      ∑ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), if m = WeiMod17.sq j then (1 : ZMod 17) else 0 := by
    refine tsum_eq_sum fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    have hne : m ≠ WeiMod17.sq j := by
      intro heq
      have hle : j.natAbs ≤ WeiMod17.sq j := WeiMod17.abs_le_sq j
      rw [← heq] at hle
      exact hj (by omega)
    simp [hne]
  rw [hfin, aZ, sqFib, Int.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : j.natAbs ^ 2 = m
  · have hsq : m = WeiMod17.sq j := h.symm
    simp [h, hsq]
  · have hsq : m ≠ WeiMod17.sq j := fun heq => h heq.symm
    simp [h, hsq]

private lemma bZ_cast_mod17 (m : ℕ) :
    ((bZ m : ℤ) : ZMod 17) = PowerSeries.coeff m WeiMod17.B := by
  rw [WeiMod17.B_sum, WeiMod17.coeff_theta]
  have hfin : (∑' j : ℤ, if m = WeiMod17.sq j then ((-1 : ZMod 17) ^ WeiMod17.sq j) else 0) =
      ∑ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
        if m = WeiMod17.sq j then ((-1 : ZMod 17) ^ WeiMod17.sq j) else 0 := by
    refine tsum_eq_sum fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    have hne : m ≠ WeiMod17.sq j := by
      intro heq
      have hle : j.natAbs ≤ WeiMod17.sq j := WeiMod17.abs_le_sq j
      rw [← heq] at hle
      exact hj (by omega)
    simp [hne]
  rw [hfin, bZ, sqFib, Int.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : j.natAbs ^ 2 = m
  · have hsq : m = WeiMod17.sq j := h.symm
    have hmod : j.natAbs % 2 = (WeiMod17.sq j) % 2 := by
      rw [WeiMod17.sq]
      cases Nat.mod_two_eq_zero_or_one j.natAbs with
      | inl hm => simp [pow_two, Nat.mul_mod, hm]
      | inr hm => simp [pow_two, Nat.mul_mod, hm]
    have hpow : (-1 : ZMod 17) ^ WeiMod17.sq j = (-1 : ZMod 17) ^ j.natAbs :=
      (WeiMod17.sign_congr hmod).symm
    simp [h, hsq, hpow]
  · have hsq : m ≠ WeiMod17.sq j := fun heq => h heq.symm
    simp [h, hsq]

private lemma intCauchyMul_cast_mod17 (u v : ℕ → ℤ) (U V : PowerSeries (ZMod 17))
    (hu : ∀ m, ((u m : ℤ) : ZMod 17) = PowerSeries.coeff m U)
    (hv : ∀ m, ((v m : ℤ) : ZMod 17) = PowerSeries.coeff m V) (n : ℕ) :
    ((intCauchyMul u v n : ℤ) : ZMod 17) = PowerSeries.coeff n (U * V) := by
  rw [intCauchyMul, Int.cast_sum, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Int.cast_mul, hu p.1, hv p.2]

private lemma intCauchyPow4_aZ_cast_mod17 (n : ℕ) :
    ((intCauchyPow4 aZ n : ℤ) : ZMod 17) = PowerSeries.coeff n (WeiMod17.A ^ 4) := by
  have h2 := intCauchyMul_cast_mod17 aZ aZ WeiMod17.A WeiMod17.A aZ_cast_mod17 aZ_cast_mod17
  have h4 := intCauchyMul_cast_mod17 _ _ (WeiMod17.A * WeiMod17.A) (WeiMod17.A * WeiMod17.A) h2 h2 n
  simpa only [intCauchyPow4, show (WeiMod17.A * WeiMod17.A) * (WeiMod17.A * WeiMod17.A) =
    WeiMod17.A ^ 4 by ring] using h4

private lemma intCauchyPow4_bZ_cast_mod17 (n : ℕ) :
    ((intCauchyPow4 bZ n : ℤ) : ZMod 17) = PowerSeries.coeff n (WeiMod17.B ^ 4) := by
  have h2 := intCauchyMul_cast_mod17 bZ bZ WeiMod17.B WeiMod17.B bZ_cast_mod17 bZ_cast_mod17
  have h4 := intCauchyMul_cast_mod17 _ _ (WeiMod17.B * WeiMod17.B) (WeiMod17.B * WeiMod17.B) h2 h2 n
  simpa only [intCauchyPow4, show (WeiMod17.B * WeiMod17.B) * (WeiMod17.B * WeiMod17.B) =
    WeiMod17.B ^ 4 by ring] using h4

private lemma cpow_half_pos_of_im_neg {w : ℂ} (hw : w.im < 0) :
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

private lemma mul_cpow_half_eq_of_im_neg_pos {u v : ℂ} (hu : u.im < 0) (hv : 0 < v.im)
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

private lemma mul_cpow_half_eq_of_im_pos_pos {u v : ℂ} (hu : 0 < u.im) (hv : 0 < v.im)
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

private lemma neg_cpow_half_eq_I_mul_of_im_neg {w : ℂ} (hw : w.im < 0) :
    (-w) ^ (1 / 2 : ℂ) = Complex.I * w ^ (1 / 2 : ℂ) := by
  have hne : w ≠ 0 := fun h => by rw [h, Complex.zero_im] at hw; exact lt_irrefl 0 hw
  have hneg_im : 0 < (-w).im := by simp; linarith
  obtain ⟨hwr, hwi⟩ := cpow_half_pos_of_im_neg hw
  have hI_re : 0 < (Complex.I * w ^ (1 / 2 : ℂ)).re := by
    simp [Complex.mul_re]; linarith
  refine eq_of_sq_eq_of_re_pos (w := -w) (cpow_half_sq (neg_ne_zero.mpr hne)) ?_
    (cpow_half_pos_of_im_pos hneg_im).1 hI_re
  rw [mul_pow, Complex.I_sq, cpow_half_sq hne]; ring

private def eps4 (d : ℤ) : ℂ := if d % 4 = 1 then 1 else Complex.I

private lemma eps4_one : eps4 1 = 1 := by unfold eps4; norm_num

private lemma eps4_ne_zero (d : ℤ) : eps4 d ≠ 0 := by
  unfold eps4
  split_ifs <;> simp [Complex.I_ne_zero]

private lemma gamma0_4_bottom_odd (γ : CongruenceSubgroup.Gamma0 4) :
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

private def j_theta_sign (γ : CongruenceSubgroup.Gamma0 4) : ℤ :=
  if 0 < (γ : SL(2, ℤ)) 1 1 then 1 else -1

private def j_theta_c (γ : CongruenceSubgroup.Gamma0 4) : ℤ :=
  j_theta_sign γ * (γ : SL(2, ℤ)) 1 0

private def j_theta_d (γ : CongruenceSubgroup.Gamma0 4) : ℤ :=
  j_theta_sign γ * (γ : SL(2, ℤ)) 1 1

private lemma j_theta_d_pos (γ : CongruenceSubgroup.Gamma0 4) : 0 < j_theta_d γ := by
  have hodd := gamma0_4_bottom_odd γ
  have hne : (γ : SL(2, ℤ)) 1 1 ≠ 0 := by
    rcases hodd with ⟨k, hk⟩; omega
  unfold j_theta_d j_theta_sign
  split_ifs with h
  · simpa using h
  · omega

private lemma j_theta_d_odd (γ : CongruenceSubgroup.Gamma0 4) : Odd (j_theta_d γ).toNat := by
  have hodd := gamma0_4_bottom_odd γ
  have hpos := j_theta_d_pos γ
  rw [Nat.odd_iff]
  unfold j_theta_d j_theta_sign at hpos ⊢
  rcases hodd with ⟨k, hk⟩
  split_ifs at hpos ⊢ <;> omega

private lemma j_theta_c_dvd (γ : CongruenceSubgroup.Gamma0 4) : (4 : ℤ) ∣ j_theta_c γ := by
  have hc4 : (4 : ℤ) ∣ (γ : SL(2, ℤ)) 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp γ.prop
  exact dvd_mul_of_dvd_right hc4 _

private def j_theta (γ : CongruenceSubgroup.Gamma0 4) (τ : ℍ) : ℂ :=
  (eps4 (j_theta_d γ))⁻¹ * (jacobiSym (j_theta_c γ) (j_theta_d γ).toNat : ℂ) *
    ((j_theta_c γ : ℂ) * (τ : ℂ) + (j_theta_d γ : ℂ)) ^ (1 / 2 : ℂ)

private def Gamma0_4_neg1 : CongruenceSubgroup.Gamma0 4 :=
  ⟨(-1 : SL(2, ℤ)), by change (((-1 : SL(2, ℤ)) 1 0 : ℤ) : ZMod 4) = 0; decide⟩

private def Gamma0_4_T : CongruenceSubgroup.Gamma0 4 :=
  ⟨ModularGroup.T, by change ((ModularGroup.T 1 0 : ℤ) : ZMod 4) = 0; decide⟩

private def Gamma0_4_V : CongruenceSubgroup.Gamma0 4 := ⟨V_mat, V_mat_mem⟩

private lemma Gamma0_4_neg1_mul_self : Gamma0_4_neg1 * Gamma0_4_neg1 = 1 := by
  apply Subtype.ext
  ext i j
  change (((-1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
      ((-1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) i j =
    ((1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) i j
  rw [SL2Z_coe_neg_one]
  fin_cases i <;> fin_cases j <;> decide

private lemma j_theta_neg (γ : CongruenceSubgroup.Gamma0 4) (τ : ℍ) :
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

private lemma j_theta_one (τ : ℍ) : j_theta 1 τ = 1 := by
  have hc : j_theta_c 1 = 0 := by simp [j_theta_c, j_theta_sign]
  have hd : j_theta_d 1 = 1 := by simp [j_theta_d, j_theta_sign]
  have hjac : jacobiSym (0 : ℤ) 1 = 1 := jacobiSym.one_right 0
  unfold j_theta
  rw [hc, hd, eps4_one]
  norm_num [hjac]

private lemma j_theta_T (τ : ℍ) : j_theta Gamma0_4_T τ = 1 := by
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

private lemma j_theta_V (τ : ℍ) : j_theta Gamma0_4_V τ = (4 * (τ : ℂ) + 1) ^ (1 / 2 : ℂ) := by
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

private lemma natCast_zmod_eq_of_mod {m n r : ℕ} (h : n % m = r) :
    (n : ZMod m) = (r : ZMod m) := by
  conv_lhs => rw [← Nat.div_add_mod n m, h]
  push_cast
  rw [ZMod.natCast_self, zero_mul, zero_add]

private lemma jacobiSym_gamma_ne_zero (γ : CongruenceSubgroup.Gamma0 4) :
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

private lemma j_theta_ne_zero (γ : CongruenceSubgroup.Gamma0 4) (τ : ℍ) : j_theta γ τ ≠ 0 := by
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

private lemma exists_two_pow_mul_odd (n : ℕ) (hn : n ≠ 0) :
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

private lemma jacobiSym_two_pow_eq_of_mod8 {k b₁ b₂ : ℕ}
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

private lemma jacobiSym_shift_four {c d : ℤ} (hc : (4 : ℤ) ∣ c) (hd : 0 < d) (hodd : Odd d.toNat)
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

private lemma jacobiSym_neg_sub_four {c d : ℤ} (hc : (4 : ℤ) ∣ c) (hd : 0 < d) (hodd : Odd d.toNat)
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

private lemma j_theta_mul_V (γ : CongruenceSubgroup.Gamma0 4) (τ : ℍ) :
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

private lemma j_theta_mul_T (γ : CongruenceSubgroup.Gamma0 4) (τ : ℍ) :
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

private lemma j_theta_mul (γ₁ γ₂ : CongruenceSubgroup.Gamma0 4) (τ : ℍ) :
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

private lemma A_fun_Gamma0_4 (γ : CongruenceSubgroup.Gamma0 4) (τ : ℍ) :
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

private def phi4 (γ : CongruenceSubgroup.Gamma0 4) : ZMod 4 :=
  ((((γ : SL(2, ℤ)) 1 0 / 4 : ℤ) * ((γ : SL(2, ℤ)) 1 1 : ℤ) : ℤ) : ZMod 4)

private lemma phi4_mul (γ₁ γ₂ : CongruenceSubgroup.Gamma0 4) :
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

private def j_B (γ : CongruenceSubgroup.Gamma0 4) (τ : ℍ) : ℂ :=
  (-Complex.I) ^ (phi4 γ).val * j_theta γ τ

private lemma neg_I_pow_zmod4 (x y : ZMod 4) :
    (-Complex.I) ^ (x + y).val = (-Complex.I) ^ x.val * (-Complex.I) ^ y.val := by
  have h4 : (-Complex.I) ^ 4 = 1 := by
    calc (-Complex.I) ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [Complex.I_sq]
      _ = 1 := by norm_num
  have hmod : ∀ n : ℕ, (-Complex.I) ^ (n % 4) = (-Complex.I) ^ n := by
    intro n
    conv_rhs => rw [← Nat.div_add_mod n 4, pow_add, pow_mul, h4, one_pow, one_mul]
  rw [ZMod.val_add, hmod, pow_add]

private lemma j_B_mul (γ₁ γ₂ : CongruenceSubgroup.Gamma0 4) (τ : ℍ) :
    j_B (γ₁ * γ₂) τ = j_B γ₁ (γ₂ • τ) * j_B γ₂ τ := by
  unfold j_B
  rw [phi4_mul, neg_I_pow_zmod4, j_theta_mul]
  ring

private lemma j_B_one (τ : ℍ) : j_B 1 τ = 1 := by
  have hphi : phi4 1 = 0 := by simp [phi4]
  simp [j_B, hphi, j_theta_one]

private lemma j_B_T (τ : ℍ) : j_B Gamma0_4_T τ = 1 := by
  have hphi : phi4 Gamma0_4_T = 0 := by
    have hT10 : (ModularGroup.T 1 0 : ℤ) = 0 := by decide
    simp [phi4, Gamma0_4_T, hT10]
  simp [j_B, hphi, j_theta_T]

private lemma j_B_V (τ : ℍ) :
    j_B Gamma0_4_V τ = -Complex.I * (4 * (τ : ℂ) + 1) ^ (1 / 2 : ℂ) := by
  have hphi : phi4 Gamma0_4_V = 1 := by
    have hV10 : (V_mat 1 0 : ℤ) = 4 := by decide
    have hV11 : (V_mat 1 1 : ℤ) = 1 := by decide
    simp [phi4, Gamma0_4_V, hV10, hV11]
  have hval : (1 : ZMod 4).val = 1 := rfl
  rw [j_B, hphi, hval, pow_one, j_theta_V]

private lemma B_fun_Gamma0_4 (γ : CongruenceSubgroup.Gamma0 4) (τ : ℍ) :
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

/-! ### Block 4: Sparse integer-convolution verification, `T₁₇(B¹⁶)`, and `U₁₇(overG)` mod 17 -/

private def sumTreeFuel : ℕ → (ℕ → ℤ) → ℕ → ℕ → ℤ
  | 0, f, lo, hi => if lo < hi then f lo else 0
  | d + 1, f, lo, hi =>
    if lo + 1 < hi then
      let mid := (lo + hi) / 2
      sumTreeFuel d f lo mid + sumTreeFuel d f mid hi
    else if lo < hi then f lo else 0

private def get16 (cs : List (List ℤ)) (i : ℕ) : ℤ :=
  (cs.getD (i / 16) []).getD (i % 16) 0

private def sparseStep16 (K : ℕ) (cs : List (List ℤ)) (k : ℕ) : ℤ :=
  get16 cs k + (List.range K).foldl (fun acc j =>
    let s := (j + 1) * (j + 1)
    if s ≤ k then acc + 2 * get16 cs (k - s) else acc) 0

private def dotSign16 (s : Bool) (xs ys : List (List ℤ)) (k : ℕ) : ℤ :=
  sumTreeFuel 10 (fun i =>
    get16 xs i * (if s ∧ (k - i) % 2 = 1 then -get16 ys (k - i) else get16 ys (k - i))) 0 (k + 1)

private def a68_1_c : List (List ℤ) := [[1, 2, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0], [2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 0, 0, 0, 0]]
private def a68_2_c : List (List ℤ) := [[1, 4, 4, 0, 4, 8, 0, 0, 4, 4, 8, 0, 0, 8, 0, 0], [4, 8, 4, 0, 8, 0, 0, 0, 0, 12, 8, 0, 0, 8, 0, 0], [4, 0, 8, 0, 4, 8, 0, 0, 8, 8, 0, 0, 0, 8, 0, 0], [0, 4, 12, 0, 8, 8, 0, 0, 0, 0, 8, 0, 0, 8, 0, 0], [4, 16, 0, 0, 8]]
private def a68_3_c : List (List ℤ) := [[1, 6, 12, 8, 6, 24, 24, 0, 12, 30, 24, 24, 8, 24, 48, 0], [6, 48, 36, 24, 24, 48, 24, 0, 24, 30, 72, 32, 0, 72, 48, 0], [12, 48, 48, 48, 30, 24, 72, 0, 24, 96, 48, 24, 24, 72, 48, 0], [8, 54, 84, 48, 24, 72, 96, 0, 48, 48, 24, 72, 0, 72, 96, 0], [6, 96, 96, 24, 48]]
private def a68_4_c : List (List ℤ) := [[1, 8, 24, 32, 24, 48, 96, 64, 24, 104, 144, 96, 96, 112, 192, 192], [24, 144, 312, 160, 144, 256, 288, 192, 96, 248, 336, 320, 192, 240, 576, 256], [24, 384, 432, 384, 312, 304, 480, 448, 144, 336, 768, 352, 288, 624, 576, 384], [96, 456, 744, 576, 336, 432, 960, 576, 192, 640, 720, 480, 576, 496, 768, 832], [24, 672, 1152, 544, 432]]
private def a68_5_c : List (List ℤ) := [[1, 10, 40, 80, 90, 112, 240, 320, 200, 250, 560, 560, 400, 560, 800, 960], [730, 480, 1240, 1520, 752, 1120, 1840, 1600, 1200, 1210, 2000, 2240, 1600, 1680, 2720, 3200], [1480, 1440, 3680, 3040, 2250, 2800, 3280, 4160, 2800, 1920, 4320, 5040, 2800, 3472, 5920, 4480], [2960, 3370, 5240, 6240, 3760, 3920, 6720, 7360, 4000, 3360, 7920, 6800, 4800, 6160, 6720, 8000], [5850, 3840, 8960, 9840, 4320]]
private def a68_6_c : List (List ℤ) := [[1, 12, 60, 160, 252, 312, 544, 960, 1020, 876, 1560, 2400, 2080, 2040, 3264, 4160], [4092, 3480, 4380, 7200, 6552, 4608, 8160, 10560, 8224, 7812, 10200, 13120, 12480, 10104, 14144, 19200], [16380, 11520, 17400, 24960, 18396, 16440, 24480, 27200, 26520, 20184, 23040, 36960, 31200, 22776, 35904, 44160], [32800, 28236, 39060, 46400, 42840, 33720, 44608, 62400, 49344, 34560, 50520, 69600, 54080, 44664, 65280, 70080], [65532, 53040, 57600, 89760, 73080]]
private def a68_7_c : List (List ℤ) := [[1, 14, 84, 280, 574, 840, 1288, 2368, 3444, 3542, 4424, 7560, 9240, 8456, 11088, 16576], [18494, 17808, 19740, 27720, 34440, 29456, 31304, 49728, 52808, 43414, 52248, 68320, 74048, 68376, 71120, 99456], [110964, 89936, 94864, 136080, 145222, 114632, 132888, 182336, 181384, 163296, 163856, 209160, 249480, 197400, 201040, 298368], [295960, 235998, 264684, 337680, 346696, 303576, 314272, 414400, 454608, 350672, 352520, 506520, 518336, 409752, 452256, 599104], [591934, 510048, 517216, 632520, 730128]]
private def a68_8_c : List (List ℤ) := [[1, 16, 112, 448, 1136, 2016, 3136, 5504, 9328, 12112, 14112, 21312, 31808, 35168, 38528, 56448], [74864, 78624, 84784, 109760, 143136, 154112, 149184, 194688, 261184, 252016, 246176, 327040, 390784, 390240, 395136, 476672], [599152, 596736, 550368, 693504, 859952, 810464, 768320, 984704, 1175328, 1102752, 1078784, 1272128, 1513152, 1526112, 1362816, 1661184], [2096192, 1887888, 1764112, 2201472, 2496928, 2382048, 2289280, 2685312, 3208832, 3073280, 2731680, 3286080, 4007808, 3631712, 3336704, 4166528], [4793456, 4431168, 4177152, 4812224, 5582304]]

private lemma a68_step1_decide : ∀ k ∈ List.range 69, sparseStep16 9 a68_1_c k = get16 a68_2_c k := by decide
private lemma a68_step2_decide : ∀ k ∈ List.range 69, sparseStep16 9 a68_2_c k = get16 a68_3_c k := by decide
private lemma a68_step3_decide : ∀ k ∈ List.range 69, sparseStep16 9 a68_3_c k = get16 a68_4_c k := by decide
private lemma a68_step4_decide : ∀ k ∈ List.range 69, sparseStep16 9 a68_4_c k = get16 a68_5_c k := by decide
private lemma a68_step5_decide : ∀ k ∈ List.range 69, sparseStep16 9 a68_5_c k = get16 a68_6_c k := by decide
private lemma a68_step6_decide : ∀ k ∈ List.range 69, sparseStep16 9 a68_6_c k = get16 a68_7_c k := by decide
private lemma a68_step7_decide : ∀ k ∈ List.range 69, sparseStep16 9 a68_7_c k = get16 a68_8_c k := by decide

private def a5_12_c : List (List ℤ) := [[1, 24, 264, 1760, 7944]]

private lemma a5_12_step_decide :
    ∀ k ∈ List.range 5, dotSign16 false a68_4_c a68_8_c k = get16 a5_12_c k := by decide

private lemma t17_coeffs_decide :
    ∀ n ∈ [0, 1, 2, 3, 4],
      (if n % 2 = 1 then -dotSign16 false a68_8_c a68_8_c (17 * n) else dotSign16 false a68_8_c a68_8_c (17 * n)) +
        (if n = 0 then 17 ^ 7 * dotSign16 false a68_8_c a68_8_c 0 else 0) =
        772374528 * dotSign16 true a68_8_c a68_8_c n -
        772374528 * dotSign16 true a68_4_c a5_12_c n +
        410338674 * (if n % 2 = 1 then -dotSign16 false a68_8_c a68_8_c n else dotSign16 false a68_8_c a68_8_c n) := by
  decide

noncomputable section

private lemma sumTreeFuel_eq (d : ℕ) (f : ℕ → ℤ) (lo hi : ℕ) (hd : hi - lo ≤ 2 ^ d) :
    sumTreeFuel d f lo hi = ∑ i ∈ Finset.Ico lo hi, f i := by
  induction d generalizing lo hi with
  | zero =>
    unfold sumTreeFuel
    split_ifs with h
    · have h1 : hi = lo + 1 := by simp at hd; omega
      rw [h1, Nat.Ico_succ_singleton, Finset.sum_singleton]
    · rw [Finset.Ico_eq_empty_of_le (not_lt.mp h), Finset.sum_empty]
  | succ d ih =>
    unfold sumTreeFuel
    split_ifs with h1 h2
    · let mid := (lo + hi) / 2
      have hlm : lo ≤ mid := by dsimp [mid]; omega
      have hmh : mid ≤ hi := by dsimp [mid]; omega
      have hdl : mid - lo ≤ 2 ^ d := by dsimp [mid]; rw [pow_succ'] at hd; omega
      have hdr : hi - mid ≤ 2 ^ d := by dsimp [mid]; rw [pow_succ'] at hd; omega
      dsimp only
      rw [ih lo mid hdl, ih mid hi hdr,
        ← Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive lo mid hi),
        Finset.Ico_union_Ico_eq_Ico hlm hmh]
    · have h1' : hi = lo + 1 := by omega
      rw [h1', Nat.Ico_succ_singleton, Finset.sum_singleton]
    · rw [Finset.Ico_eq_empty_of_le (not_lt.mp h2), Finset.sum_empty]

private lemma foldl_range_add (g : ℕ → ℤ) (n : ℕ) (init : ℤ) :
    (List.range n).foldl (fun acc j => acc + g j) init = init + ∑ j ∈ Finset.range n, g j := by
  induction n generalizing init with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      Finset.sum_range_succ]
    ring

private lemma sparseStep16_eq_sum (K : ℕ) (cs : List (List ℤ)) (k : ℕ) :
    sparseStep16 K cs k =
      get16 cs k + ∑ j ∈ Finset.range K,
        if (j + 1) * (j + 1) ≤ k then 2 * get16 cs (k - (j + 1) * (j + 1)) else 0 := by
  unfold sparseStep16
  have hfn : (fun (acc : ℤ) (j : ℕ) =>
      let s := (j + 1) * (j + 1)
      if s ≤ k then acc + 2 * get16 cs (k - s) else acc) =
      fun acc j => acc + (if (j + 1) * (j + 1) ≤ k then 2 * get16 cs (k - (j + 1) * (j + 1)) else 0) := by
    ext acc j
    dsimp only
    split_ifs <;> ring
  rw [hfn, foldl_range_add]
  ring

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

private lemma aZ_eq_of_le (k : ℕ) (hk : k ≤ 68) : get16 a68_1_c k = aZ k := by
  have hc : ∀ m ≤ 68, get16 a68_1_c m = if ∃ j ∈ Finset.range 9, j * j = m then
      if m = 0 then 1 else 2 else 0 := by
    decide
  rw [hc k hk]
  rw [aZ]
  by_cases hm0 : k = 0
  · subst hm0
    have hex : ∃ j ∈ Finset.range 9, j * j = 0 := ⟨0, by decide, rfl⟩
    rw [if_pos hex, if_pos rfl]
    have hsq0 : sqFib 0 = {0} := by
      ext j
      simp [mem_sqFib]
    rw [hsq0]
    simp
  · by_cases hex : ∃ j ∈ Finset.range 9, j * j = k
    · rw [if_pos hex, if_neg hm0]
      obtain ⟨j, hjr, hjk⟩ := hex
      have hj0 : j ≠ 0 := fun h => by subst h; simp at hjk; exact hm0 hjk.symm
      have hsq : sqFib k = {(j : ℤ), -(j : ℤ)} := by
        ext z
        rw [mem_sqFib, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hz
          have h1 : z.natAbs ^ 2 = j ^ 2 := by rw [hz, ← hjk, pow_two]
          have h2 : z.natAbs = j := Nat.pow_left_injective (by decide : 2 ≠ 0) h1
          rcases Int.natAbs_eq z with h | h <;> [left; right] <;> omega
        · intro hz
          rcases hz with rfl | rfl <;> [simp [← hjk, pow_two]; simp [← hjk, pow_two]]
      rw [hsq, Finset.sum_pair (by omega : (j : ℤ) ≠ -(j : ℤ))]
      norm_num
    · rw [if_neg hex]
      have hsq : sqFib k = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro z hz
        rw [mem_sqFib] at hz
        apply hex
        refine ⟨z.natAbs, Finset.mem_range.mpr ?_, ?_⟩
        · have hle : z.natAbs ^ 2 ≤ 68 := hz ▸ hk
          nlinarith
        · rw [← pow_two, hz]
      rw [hsq, Finset.sum_empty]

private def aPow : ℕ → ℕ → ℤ
  | 0, n => if n = 0 then 1 else 0
  | m + 1, n => intCauchyMul (aPow m) aZ n

private def bPow : ℕ → ℕ → ℤ
  | 0, n => if n = 0 then 1 else 0
  | m + 1, n => intCauchyMul (bPow m) bZ n

private lemma coeff_mk_mul (u v : ℕ → ℤ) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.mk u * PowerSeries.mk v) = intCauchyMul u v n := by
  rw [PowerSeries.coeff_mul, intCauchyMul]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp

private lemma mk_aPow (m : ℕ) : PowerSeries.mk (aPow m) = (PowerSeries.mk aZ) ^ m := by
  induction m with
  | zero =>
    ext n
    simp [aPow, PowerSeries.coeff_one]
  | succ m ih =>
    rw [pow_succ, ← ih]
    ext n
    rw [PowerSeries.coeff_mk, coeff_mk_mul]
    rfl

private lemma mk_bPow (m : ℕ) : PowerSeries.mk (bPow m) = (PowerSeries.mk bZ) ^ m := by
  induction m with
  | zero =>
    ext n
    simp [bPow, PowerSeries.coeff_one]
  | succ m ih =>
    rw [pow_succ, ← ih]
    ext n
    rw [PowerSeries.coeff_mk, coeff_mk_mul]
    rfl

private lemma intCauchyMul_aPow (m₁ m₂ n : ℕ) :
    intCauchyMul (aPow m₁) (aPow m₂) n = aPow (m₁ + m₂) n := by
  rw [← coeff_mk_mul, mk_aPow, mk_aPow, ← pow_add, ← mk_aPow, PowerSeries.coeff_mk]

private lemma intCauchyMul_bPow (m₁ m₂ n : ℕ) :
    intCauchyMul (bPow m₁) (bPow m₂) n = bPow (m₁ + m₂) n := by
  rw [← coeff_mk_mul, mk_bPow, mk_bPow, ← pow_add, ← mk_bPow, PowerSeries.coeff_mk]

private lemma intCauchyPow4_aZ_eq (n : ℕ) : intCauchyPow4 aZ n = aPow 4 n := by
  have hmk : PowerSeries.mk (intCauchyPow4 aZ) = (PowerSeries.mk aZ) ^ 4 := by
    ext k
    have h1 : PowerSeries.mk (intCauchyMul aZ aZ) = (PowerSeries.mk aZ) * (PowerSeries.mk aZ) := by
      ext j; rw [PowerSeries.coeff_mk, coeff_mk_mul]
    calc PowerSeries.coeff k (PowerSeries.mk (intCauchyPow4 aZ))
        = intCauchyMul (intCauchyMul aZ aZ) (intCauchyMul aZ aZ) k := PowerSeries.coeff_mk _ _
      _ = PowerSeries.coeff k (PowerSeries.mk (intCauchyMul aZ aZ) * PowerSeries.mk (intCauchyMul aZ aZ)) :=
          (coeff_mk_mul _ _ k).symm
      _ = PowerSeries.coeff k ((PowerSeries.mk aZ) ^ 4) := by rw [h1]; ring_nf
  rw [← mk_aPow] at hmk
  simpa using congrArg (PowerSeries.coeff n) hmk

private lemma intCauchyPow4_bZ_eq (n : ℕ) : intCauchyPow4 bZ n = bPow 4 n := by
  have hmk : PowerSeries.mk (intCauchyPow4 bZ) = (PowerSeries.mk bZ) ^ 4 := by
    ext k
    have h1 : PowerSeries.mk (intCauchyMul bZ bZ) = (PowerSeries.mk bZ) * (PowerSeries.mk bZ) := by
      ext j; rw [PowerSeries.coeff_mk, coeff_mk_mul]
    calc PowerSeries.coeff k (PowerSeries.mk (intCauchyPow4 bZ))
        = intCauchyMul (intCauchyMul bZ bZ) (intCauchyMul bZ bZ) k := PowerSeries.coeff_mk _ _
      _ = PowerSeries.coeff k (PowerSeries.mk (intCauchyMul bZ bZ) * PowerSeries.mk (intCauchyMul bZ bZ)) :=
          (coeff_mk_mul _ _ k).symm
      _ = PowerSeries.coeff k ((PowerSeries.mk bZ) ^ 4) := by rw [h1]; ring_nf
  rw [← mk_bPow] at hmk
  simpa using congrArg (PowerSeries.coeff n) hmk

private lemma intCauchyPow16_bZ_eq (n : ℕ) :
    intCauchyPow4 (intCauchyPow4 bZ) n = bPow 16 n := by
  have hmk : PowerSeries.mk (intCauchyPow4 (intCauchyPow4 bZ)) = (PowerSeries.mk bZ) ^ 16 := by
    have h4 : PowerSeries.mk (intCauchyPow4 bZ) = (PowerSeries.mk bZ) ^ 4 := by
      ext k; rw [PowerSeries.coeff_mk, intCauchyPow4_bZ_eq, ← mk_bPow, PowerSeries.coeff_mk]
    have h2 : PowerSeries.mk (intCauchyMul (intCauchyPow4 bZ) (intCauchyPow4 bZ)) =
        (PowerSeries.mk (intCauchyPow4 bZ)) * (PowerSeries.mk (intCauchyPow4 bZ)) := by
      ext j; rw [PowerSeries.coeff_mk, coeff_mk_mul]
    ext k
    calc PowerSeries.coeff k (PowerSeries.mk (intCauchyPow4 (intCauchyPow4 bZ)))
        = intCauchyMul (intCauchyMul (intCauchyPow4 bZ) (intCauchyPow4 bZ))
            (intCauchyMul (intCauchyPow4 bZ) (intCauchyPow4 bZ)) k := PowerSeries.coeff_mk _ _
      _ = PowerSeries.coeff k (PowerSeries.mk (intCauchyMul (intCauchyPow4 bZ) (intCauchyPow4 bZ)) *
            PowerSeries.mk (intCauchyMul (intCauchyPow4 bZ) (intCauchyPow4 bZ))) :=
          (coeff_mk_mul _ _ k).symm
      _ = PowerSeries.coeff k ((PowerSeries.mk bZ) ^ 16) := by rw [h2, h4]; ring_nf
  rw [← mk_bPow] at hmk
  simpa using congrArg (PowerSeries.coeff n) hmk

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

private lemma bPow_eq_sign_aPow (m n : ℕ) : bPow m n = (-1 : ℤ) ^ n * aPow m n := by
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

private lemma step16_transfer {N K : ℕ} (hNK : N ≤ K * K) {u : ℕ → ℤ}
    {cs1 cs2 : List (List ℤ)}
    (h1 : ∀ k ≤ N, get16 cs1 k = u k)
    (hstep : ∀ k ∈ List.range (N + 1), sparseStep16 K cs1 k = get16 cs2 k) :
    ∀ k ≤ N, get16 cs2 k = intCauchyMul u aZ k := by
  intro k hk
  have hmem : k ∈ List.range (N + 1) := List.mem_range.mpr (Nat.lt_succ_of_le hk)
  rw [← hstep k hmem, sparseStep16_eq_sum, intCauchyMul_aZ_eq_sparse (hk.trans hNK), h1 k hk]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hs
  · rw [h1 (k - (j + 1) * (j + 1)) (by omega)]
  · rfl

private lemma aPow_one_eq (n : ℕ) : aPow 1 n = aZ n := by
  have h1 : PowerSeries.mk (aPow 1) = PowerSeries.mk aZ := by rw [mk_aPow, pow_one]
  simpa using congrArg (PowerSeries.coeff n) h1

private lemma a68_1_eq : ∀ k ≤ 68, get16 a68_1_c k = aPow 1 k := fun k hk => by
  rw [aPow_one_eq]; exact aZ_eq_of_le k hk

private lemma a68_2_eq : ∀ k ≤ 68, get16 a68_2_c k = aPow 2 k :=
  step16_transfer (by decide) a68_1_eq a68_step1_decide

private lemma a68_3_eq : ∀ k ≤ 68, get16 a68_3_c k = aPow 3 k :=
  step16_transfer (by decide) a68_2_eq a68_step2_decide

private lemma a68_4_eq : ∀ k ≤ 68, get16 a68_4_c k = aPow 4 k :=
  step16_transfer (by decide) a68_3_eq a68_step3_decide

private lemma a68_5_eq : ∀ k ≤ 68, get16 a68_5_c k = aPow 5 k :=
  step16_transfer (by decide) a68_4_eq a68_step4_decide

private lemma a68_6_eq : ∀ k ≤ 68, get16 a68_6_c k = aPow 6 k :=
  step16_transfer (by decide) a68_5_eq a68_step5_decide

private lemma a68_7_eq : ∀ k ≤ 68, get16 a68_7_c k = aPow 7 k :=
  step16_transfer (by decide) a68_6_eq a68_step6_decide

private lemma a68_8_eq : ∀ k ≤ 68, get16 a68_8_c k = aPow 8 k :=
  step16_transfer (by decide) a68_7_eq a68_step7_decide

private lemma dotSign16_eq {s : Bool} {m₁ m₂ : ℕ} {xs ys : List (List ℤ)} {N k : ℕ}
    (hkN : k ≤ N) (hk : k + 1 ≤ 2 ^ 10)
    (hxs : ∀ i ≤ N, get16 xs i = aPow m₁ i)
    (hys : ∀ i ≤ N, get16 ys i = aPow m₂ i) :
    dotSign16 s xs ys k =
      if s then intCauchyMul (aPow m₁) (bPow m₂) k else intCauchyMul (aPow m₁) (aPow m₂) k := by
  unfold dotSign16
  rw [sumTreeFuel_eq 10 _ 0 (k + 1) (by simpa using hk)]
  have hanti : (∑ i ∈ Finset.Ico 0 (k + 1),
      get16 xs i * (if s ∧ (k - i) % 2 = 1 then -get16 ys (k - i) else get16 ys (k - i))) =
      ∑ i ∈ Finset.range (k + 1),
        aPow m₁ i * ((if s then (-1 : ℤ) ^ (k - i) else 1) * aPow m₂ (k - i)) := by
    rw [Nat.Ico_zero_eq_range]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [hxs i (hik.trans hkN), hys (k - i) (by omega)]
    cases s
    · simp
    · simp only [true_and, ↓reduceIte]
      by_cases hmod : (k - i) % 2 = 1
      · have hp : (-1 : ℤ) ^ (k - i) = -1 := by
          rw [← Nat.div_add_mod (k - i) 2, hmod, pow_add, pow_mul]; norm_num
        rw [if_pos hmod, hp]; ring
      · have hm0 : (k - i) % 2 = 0 := by omega
        have hp : (-1 : ℤ) ^ (k - i) = 1 := by
          rw [← Nat.div_add_mod (k - i) 2, hm0, pow_add, pow_mul]; norm_num
        rw [if_neg hmod, hp]; ring
  rw [hanti]
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    rw [intCauchyMul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => aPow m₁ x * aPow m₂ y)]
  · simp only [↓reduceIte]
    rw [intCauchyMul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => aPow m₁ x * bPow m₂ y)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [bPow_eq_sign_aPow]

private lemma neg_sign_even_mul_pow {m₁ m₂ k : ℕ} :
    (-1 : ℤ) ^ k * aPow (m₁ + m₂) k = intCauchyMul (bPow m₁) (bPow m₂) k := by
  rw [intCauchyMul_bPow, bPow_eq_sign_aPow]

private lemma a5_12_eq : ∀ k ≤ 4, get16 a5_12_c k = aPow 12 k := by
  intro k hk
  have hk_mem : k ∈ List.range 5 := List.mem_range.mpr (by omega)
  rw [← a5_12_step_decide k hk_mem,
    dotSign16_eq (s := false) (N := 68) (m₁ := 4) (m₂ := 8) (by omega) (by omega) a68_4_eq a68_8_eq]
  simp only [Bool.false_eq_true, ↓reduceIte, intCauchyMul_aPow]

private lemma sign_neg_one_ite (n : ℕ) (x : ℤ) :
    (-1 : ℤ) ^ n * x = if n % 2 = 1 then -x else x := by
  by_cases h : n % 2 = 1
  · have hp : (-1 : ℤ) ^ n = -1 := by
      rw [← Nat.div_add_mod n 2, h, pow_add, pow_mul]; norm_num
    rw [if_pos h, hp]; ring
  · have hm : n % 2 = 0 := by omega
    have hp : (-1 : ℤ) ^ n = 1 := by
      rw [← Nat.div_add_mod n 2, hm, pow_add, pow_mul]; norm_num
    rw [if_neg h, hp]; ring

/-! #### Holomorphicity, slashing, and `T₁₇(B¹⁶)` modular form -/

private lemma mdiff_comp_matAct_upper {f : ℍ → ℂ} (hf : MDiff f)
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

private lemma slash_SL2Z_add (k : ℤ) (f g : ℍ → ℂ) (γ : SL(2, ℤ)) :
    ((f + g) ∣[k] γ) = (f ∣[k] γ) + (g ∣[k] γ) := by
  ext τ
  simp only [slash_SL2Z_apply, Pi.add_apply]
  ring

private lemma slash_SL2Z_smul (k : ℤ) (c : ℂ) (f : ℍ → ℂ) (γ : SL(2, ℤ)) :
    ((c • f) ∣[k] γ) = c • (f ∣[k] γ) := by
  ext τ
  simp only [slash_SL2Z_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma slash_SL2Z_sum {ι : Type*} (k : ℤ) (s : Finset ι) (F : ι → ℍ → ℂ) (γ : SL(2, ℤ)) :
    ((∑ i ∈ s, F i) ∣[k] γ) = ∑ i ∈ s, (F i ∣[k] γ) := by
  ext τ
  simp only [slash_SL2Z_apply, Finset.sum_apply, Finset.mul_sum]

private lemma isBoundedAtImInfty_B_pow16_matAct (M : Matrix (Fin 2) (Fin 2) ℤ)
    (hM0 : 0 < M 0 0) (hMd : 0 < M 1 1) (hMc : M 1 0 = 0) (γ : SL(2, ℤ)) :
    IsBoundedAtImInfty
      ((fun τ : ℍ => B_fun (matAct M (by rw [Matrix.det_fin_two, hMc]; simp; exact mul_pos hM0 hMd) τ) ^ 16) ∣[(8 : ℤ)] γ) := by
  obtain ⟨C, A, hC, _, hbdd⟩ := upper_tri_factor_bound M hM0 hMd hMc true γ
  refine isBoundedAtImInfty_slash_of_bound (k := 8) (A := A) (pow_nonneg hC 16) fun τ hτ => ?_
  have hb := hbdd τ hτ
  simp only [↓reduceIte] at hb
  calc ‖(B_fun (matAct M _ (γ • τ))) ^ 16‖
      = ‖B_fun (matAct M _ (γ • τ))‖ ^ 16 := norm_pow _ 16
    _ ≤ (C * ‖(γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)‖ ^ (1 / 2 : ℝ)) ^ 16 :=
        pow_le_pow_left₀ (norm_nonneg _) hb 16
    _ = C ^ 16 * (‖(γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)‖ ^ (1 / 2 : ℝ)) ^ 16 := mul_pow _ _ _
    _ = C ^ 16 * ‖(γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)‖ ^ ((8 : ℤ) : ℝ) := by
        congr 1
        rw [← Real.rpow_natCast (_ ^ (1 / 2 : ℝ)) 16, ← Real.rpow_mul (norm_nonneg _)]
        norm_num

private lemma A_fun_pow4_Gamma0_4 (γ : CongruenceSubgroup.Gamma0 4) (τ : ℍ) :
    A_fun ((γ : SL(2, ℤ)) • τ) ^ 4 =
      (((γ : SL(2, ℤ)) 1 0 : ℂ) * (τ : ℂ) + ((γ : SL(2, ℤ)) 1 1 : ℂ)) ^ 2 * A_fun τ ^ 4 := by
  have hgl : SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℤ)) ∈ Γ₀4 := ⟨γ, γ.prop, rfl⟩
  have hslash := congrFun (A4_mf.slash_action_eq' _ hgl) τ
  change ((A4_mf : ℍ → ℂ) ∣[(2 : ℤ)] (γ : SL(2, ℤ))) τ = A4_mf τ at hslash
  rw [slash_SL2Z_apply] at hslash
  have hden0 : ((γ : SL(2, ℤ)) 1 0 : ℂ) * (τ : ℂ) + ((γ : SL(2, ℤ)) 1 1 : ℂ) ≠ 0 := by
    have hdet : 0 < ((γ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).det := by rw [(γ : SL(2, ℤ)).det_coe]; norm_num
    exact mat_denom_ne_zero ((γ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) hdet τ
  have hmul := congrArg (fun x => (((γ : SL(2, ℤ)) 1 0 : ℂ) * (τ : ℂ) + ((γ : SL(2, ℤ)) 1 1 : ℂ)) ^ 2 * x) hslash
  have hA4 : ∀ z : ℍ, (A4_mf : ℍ → ℂ) z = A_fun z ^ 4 := fun _ => rfl
  simp only [hA4] at hmul
  rw [← mul_assoc, show (((γ : SL(2, ℤ)) 1 0 : ℂ) * (τ : ℂ) + ((γ : SL(2, ℤ)) 1 1 : ℂ)) ^ 2 =
      (((γ : SL(2, ℤ)) 1 0 : ℂ) * (τ : ℂ) + ((γ : SL(2, ℤ)) 1 1 : ℂ)) ^ (2 : ℤ) by norm_cast,
    ← zpow_add₀ hden0, add_neg_cancel, zpow_zero, one_mul] at hmul
  norm_cast at hmul ⊢

private lemma B_fun_pow4_Gamma0_4 (γ : CongruenceSubgroup.Gamma0 4) (τ : ℍ) :
    B_fun ((γ : SL(2, ℤ)) • τ) ^ 4 =
      (((γ : SL(2, ℤ)) 1 0 : ℂ) * (τ : ℂ) + ((γ : SL(2, ℤ)) 1 1 : ℂ)) ^ 2 * B_fun τ ^ 4 := by
  have hgl : SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℤ)) ∈ Γ₀4 := ⟨γ, γ.prop, rfl⟩
  have hslash := congrFun (B4_mf.slash_action_eq' _ hgl) τ
  change ((B4_mf : ℍ → ℂ) ∣[(2 : ℤ)] (γ : SL(2, ℤ))) τ = B4_mf τ at hslash
  rw [slash_SL2Z_apply] at hslash
  have hden0 : ((γ : SL(2, ℤ)) 1 0 : ℂ) * (τ : ℂ) + ((γ : SL(2, ℤ)) 1 1 : ℂ) ≠ 0 := by
    have hdet : 0 < ((γ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).det := by rw [(γ : SL(2, ℤ)).det_coe]; norm_num
    exact mat_denom_ne_zero ((γ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) hdet τ
  have hmul := congrArg (fun x => (((γ : SL(2, ℤ)) 1 0 : ℂ) * (τ : ℂ) + ((γ : SL(2, ℤ)) 1 1 : ℂ)) ^ 2 * x) hslash
  have hB4 : ∀ z : ℍ, (B4_mf : ℍ → ℂ) z = B_fun z ^ 4 := fun _ => rfl
  simp only [hB4] at hmul
  rw [← mul_assoc, show (((γ : SL(2, ℤ)) 1 0 : ℂ) * (τ : ℂ) + ((γ : SL(2, ℤ)) 1 1 : ℂ)) ^ 2 =
      (((γ : SL(2, ℤ)) 1 0 : ℂ) * (τ : ℂ) + ((γ : SL(2, ℤ)) 1 1 : ℂ)) ^ (2 : ℤ) by norm_cast,
    ← zpow_add₀ hden0, add_neg_cancel, zpow_zero, one_mul] at hmul
  norm_cast at hmul ⊢

private lemma B_fun_pow16_Gamma0_4 (γ : CongruenceSubgroup.Gamma0 4) (τ : ℍ) :
    B_fun ((γ : SL(2, ℤ)) • τ) ^ 16 =
      (((γ : SL(2, ℤ)) 1 0 : ℂ) * (τ : ℂ) + ((γ : SL(2, ℤ)) 1 1 : ℂ)) ^ 8 * B_fun τ ^ 16 := by
  have h4 := B_fun_pow4_Gamma0_4 γ τ
  calc B_fun ((γ : SL(2, ℤ)) • τ) ^ 16
      = (B_fun ((γ : SL(2, ℤ)) • τ) ^ 4) ^ 4 := by ring
    _ = ((((γ : SL(2, ℤ)) 1 0 : ℂ) * (τ : ℂ) + ((γ : SL(2, ℤ)) 1 1 : ℂ)) ^ 2 * B_fun τ ^ 4) ^ 4 := by
        rw [h4]
    _ = (((γ : SL(2, ℤ)) 1 0 : ℂ) * (τ : ℂ) + ((γ : SL(2, ℤ)) 1 1 : ℂ)) ^ 8 * B_fun τ ^ 16 := by ring

private lemma B_fun_add_nat (τ : ℍ) (n : ℕ) :
    B_fun ⟨(τ : ℂ) + (n : ℂ), by simp [τ.im_pos]⟩ = B_fun τ := by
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
    rw [hstep, B_fun_T]
    exact ih

private def mat17Shift (b : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, b; 0, 17]
private def mat17Mul : Matrix (Fin 2) (Fin 2) ℤ := !![17, 0; 0, 1]

private lemma det_mat17Shift (b : ℤ) : 0 < (mat17Shift b).det := by
  rw [Matrix.det_fin_two]; simp [mat17Shift]

private lemma det_mat17Mul : 0 < mat17Mul.det := by decide

private lemma mat17Shift_00 (b : ℤ) : 0 < (mat17Shift b) 0 0 := by simp [mat17Shift]
private lemma mat17Shift_11 (b : ℤ) : 0 < (mat17Shift b) 1 1 := by simp [mat17Shift]
private lemma mat17Shift_10 (b : ℤ) : (mat17Shift b) 1 0 = 0 := by simp [mat17Shift]

private lemma matAct_mat17Shift_coe (b : ℤ) (τ : ℍ) :
    (matAct (mat17Shift b) (det_mat17Shift b) τ : ℂ) = ((τ : ℂ) + (b : ℂ)) / 17 := by
  simp [matAct, mat17Shift]

private lemma matAct_mat17Mul_coe (τ : ℍ) :
    (matAct mat17Mul det_mat17Mul τ : ℂ) = 17 * (τ : ℂ) := by
  simp [matAct, mat17Mul]

private def T17_B16_fun (τ : ℍ) : ℂ :=
  (1 / 17 : ℂ) * ∑ b : Fin 17, B_fun (matAct (mat17Shift b.val) (det_mat17Shift b.val) τ) ^ 16 +
    (17 : ℂ) ^ 7 * B_fun (matAct mat17Mul det_mat17Mul τ) ^ 16

private lemma T17_B16_fun_T (τ : ℍ) :
    T17_B16_fun (ModularGroup.T • τ) = T17_B16_fun τ := by
  unfold T17_B16_fun
  have h17_T : B_fun (matAct mat17Mul det_mat17Mul (ModularGroup.T • τ)) =
      B_fun (matAct mat17Mul det_mat17Mul τ) := by
    have heq : matAct mat17Mul det_mat17Mul (ModularGroup.T • τ) =
        ⟨(matAct mat17Mul det_mat17Mul τ : ℂ) + ((17 : ℕ) : ℂ),
          by simp [(matAct mat17Mul det_mat17Mul τ).im_pos]⟩ := by
      ext
      simp only [matAct_mat17Mul_coe, modular_T_smul, UpperHalfPlane.coe_vadd, ofReal_one]
      norm_num; ring
    rw [heq, B_fun_add_nat]
  have hsum_T : ∑ b : Fin 17, B_fun (matAct (mat17Shift b.val) (det_mat17Shift b.val) (ModularGroup.T • τ)) ^ 16 =
      ∑ b : Fin 17, B_fun (matAct (mat17Shift b.val) (det_mat17Shift b.val) τ) ^ 16 := by
    let f : Fin 17 → Fin 17 := fun b => ⟨(b.val + 1) % 17, Nat.mod_lt _ (by decide)⟩
    have hf_bij : Function.Bijective f := by
      refine ⟨fun b₁ b₂ h => ?_, fun b => ?_⟩
      · have hv := congrArg Fin.val h
        dsimp [f] at hv
        ext; omega
      · refine ⟨⟨(b.val + 16) % 17, Nat.mod_lt _ (by decide)⟩, ?_⟩
        ext; dsimp [f]; omega
    refine Fintype.sum_equiv (Equiv.ofBijective f hf_bij) _ _ fun b => ?_
    change B_fun (matAct (mat17Shift b.val) (det_mat17Shift b.val) (ModularGroup.T • τ)) ^ 16 =
      B_fun (matAct (mat17Shift (f b).val) (det_mat17Shift (f b).val) τ) ^ 16
    by_cases hb16 : b.val = 16
    · have hf0 : f b = 0 := by ext; dsimp [f]; omega
      have hact : matAct (mat17Shift b.val) (det_mat17Shift b.val) (ModularGroup.T • τ) =
          ModularGroup.T • matAct (mat17Shift (f b).val) (det_mat17Shift (f b).val) τ := by
        ext
        rw [matAct_mat17Shift_coe, modular_T_smul, UpperHalfPlane.coe_vadd, ofReal_one,
          modular_T_smul, UpperHalfPlane.coe_vadd, ofReal_one, matAct_mat17Shift_coe, hb16, hf0]
        norm_num; ring
      rw [hact, B_fun_T]
    · have hfs : (f b).val = b.val + 1 := by dsimp [f]; omega
      have hact : matAct (mat17Shift b.val) (det_mat17Shift b.val) (ModularGroup.T • τ) =
          matAct (mat17Shift (f b).val) (det_mat17Shift (f b).val) τ := by
        ext
        rw [matAct_mat17Shift_coe, modular_T_smul, UpperHalfPlane.coe_vadd, ofReal_one,
          matAct_mat17Shift_coe, hfs]
        push_cast; ring
      rw [hact]
  rw [h17_T, hsum_T]

private def bp17List : List (Fin 17) :=
  [0, 7, 4, 12, 0, 14, 5, 2, 9, 3, 16, 1, 11, 15, 8, 10, 6]

private def bp17 (b : Fin 17) : Fin 17 := bp17List.getD b.val 0

private lemma bp17_ne13 : ∀ b : Fin 17, b ≠ 4 → bp17 b ≠ 13 := by decide
private lemma bp17_inj : ∀ b₁ b₂ : Fin 17, b₁ ≠ 4 → b₂ ≠ 4 → bp17 b₁ = bp17 b₂ → b₁ = b₂ := by decide
private lemma bp17_surj : ∀ b' : Fin 17, b' ≠ 13 → ∃ b : Fin 17, b ≠ 4 ∧ bp17 b = b' := by decide
private lemma bp17_mod17 : ∀ b : Fin 17, b ≠ 4 →
    ((4 * (b.val : ℤ) + 1) * ((bp17 b).val : ℤ) - (b.val : ℤ)) % 17 = 0 := by decide

private lemma T17_B16_fun_V (τ : ℍ) :
    T17_B16_fun (V_mat • τ) = (4 * (τ : ℂ) + 1) ^ 8 * T17_B16_fun τ := by
  let term : Fin 17 → ℂ := fun b =>
    B_fun (matAct (mat17Shift b.val) (det_mat17Shift b.val) (V_mat • τ)) ^ 16
  let term0 : Fin 17 → ℂ := fun b =>
    B_fun (matAct (mat17Shift b.val) (det_mat17Shift b.val) τ) ^ 16
  have hb4_eq : (1 / 17 : ℂ) * term 4 =
      (4 * (τ : ℂ) + 1) ^ 8 * ((17 : ℂ) ^ 7 * B_fun (matAct mat17Mul det_mat17Mul τ) ^ 16) := by
    let M4 : Matrix (Fin 2) (Fin 2) ℤ := !![1, 4; 4, 17]
    have hM4det : M4.det = 1 := by decide
    have hM4mem : (⟨M4, hM4det⟩ : SL(2, ℤ)) ∈ CongruenceSubgroup.Gamma0 4 := by
      change (((M4 1 0 : ℤ) : ZMod 4)) = 0; decide
    let γ4 : CongruenceSubgroup.Gamma0 4 := ⟨⟨M4, hM4det⟩, hM4mem⟩
    have hγ4_coe : ((γ4 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = M4 := rfl
    have hmat_eq : mat17Shift 4 * (V_mat : Matrix (Fin 2) (Fin 2) ℤ) =
        ((γ4 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * mat17Mul := by
      rw [hγ4_coe]; ext i j; fin_cases i <;> fin_cases j <;> decide
    have hact_eq : matAct (mat17Shift 4) (det_mat17Shift 4) (V_mat • τ) =
        (γ4 : SL(2, ℤ)) • matAct mat17Mul det_mat17Mul τ := by
      rw [← matAct_SL2Z V_mat τ, ← matAct_mul _ _ (det_mat17Shift 4) (by rw [V_mat.det_coe]; norm_num),
        ← matAct_SL2Z (γ4 : SL(2, ℤ)),
        ← matAct_mul _ _ (by rw [(γ4 : SL(2, ℤ)).det_coe]; norm_num) det_mat17Mul]
      ext; simp only [matAct, hmat_eq]
    have hfac : ((γ4 : SL(2, ℤ)) 1 0 : ℂ) * (matAct mat17Mul det_mat17Mul τ : ℂ) +
        ((γ4 : SL(2, ℤ)) 1 1 : ℂ) = 17 * (4 * (τ : ℂ) + 1) := by
      have h10 : ((γ4 : SL(2, ℤ)) 1 0 : ℂ) = 4 := by exact_mod_cast (by decide : M4 1 0 = 4)
      have h11 : ((γ4 : SL(2, ℤ)) 1 1 : ℂ) = 17 := by exact_mod_cast (by decide : M4 1 1 = 17)
      rw [h10, h11, matAct_mat17Mul_coe]
      ring
    dsimp only [term]
    change (1 / 17 : ℂ) * B_fun (matAct (mat17Shift 4) (det_mat17Shift 4) (V_mat • τ)) ^ 16 = _
    rw [hact_eq, B_fun_pow16_Gamma0_4 γ4 _, hfac]
    ring
  have hinf_eq : (17 : ℂ) ^ 7 * B_fun (matAct mat17Mul det_mat17Mul (V_mat • τ)) ^ 16 =
      (4 * (τ : ℂ) + 1) ^ 8 * ((1 / 17 : ℂ) * term0 13) := by
    let Minf : Matrix (Fin 2) (Fin 2) ℤ := !![17, -13; 4, -3]
    have hMinfdet : Minf.det = 1 := by decide
    have hMinfmem : (⟨Minf, hMinfdet⟩ : SL(2, ℤ)) ∈ CongruenceSubgroup.Gamma0 4 := by
      change (((Minf 1 0 : ℤ) : ZMod 4)) = 0; decide
    let γinf : CongruenceSubgroup.Gamma0 4 := ⟨⟨Minf, hMinfdet⟩, hMinfmem⟩
    have hγinf_coe : ((γinf : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = Minf := rfl
    have hmat_eq : mat17Mul * (V_mat : Matrix (Fin 2) (Fin 2) ℤ) =
        ((γinf : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * mat17Shift 13 := by
      rw [hγinf_coe]; ext i j; fin_cases i <;> fin_cases j <;> decide
    have hact_eq : matAct mat17Mul det_mat17Mul (V_mat • τ) =
        (γinf : SL(2, ℤ)) • matAct (mat17Shift 13) (det_mat17Shift 13) τ := by
      rw [← matAct_SL2Z V_mat τ, ← matAct_mul _ _ det_mat17Mul (by rw [V_mat.det_coe]; norm_num),
        ← matAct_SL2Z (γinf : SL(2, ℤ)),
        ← matAct_mul _ _ (by rw [(γinf : SL(2, ℤ)).det_coe]; norm_num) (det_mat17Shift 13)]
      ext; simp only [matAct, hmat_eq]
    have hfac : ((γinf : SL(2, ℤ)) 1 0 : ℂ) * (matAct (mat17Shift 13) (det_mat17Shift 13) τ : ℂ) +
        ((γinf : SL(2, ℤ)) 1 1 : ℂ) = (4 * (τ : ℂ) + 1) / 17 := by
      have h10 : ((γinf : SL(2, ℤ)) 1 0 : ℂ) = 4 := by exact_mod_cast (by decide : Minf 1 0 = 4)
      have h11 : ((γinf : SL(2, ℤ)) 1 1 : ℂ) = -3 := by exact_mod_cast (by decide : Minf 1 1 = -3)
      rw [h10, h11, matAct_mat17Shift_coe]
      norm_num; ring
    dsimp only [term0]
    change (17 : ℂ) ^ 7 * B_fun (matAct mat17Mul det_mat17Mul (V_mat • τ)) ^ 16 =
      (4 * (τ : ℂ) + 1) ^ 8 * ((1 / 17 : ℂ) * B_fun (matAct (mat17Shift 13) (det_mat17Shift 13) τ) ^ 16)
    rw [hact_eq, B_fun_pow16_Gamma0_4 γinf _, hfac]
    ring
  have h16_eq : ∑ b ∈ Finset.univ.erase (4 : Fin 17), term b =
      (4 * (τ : ℂ) + 1) ^ 8 * ∑ b' ∈ Finset.univ.erase (13 : Fin 17), term0 b' := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun b _ => bp17 b) ?_ ?_ ?_ ?_
    · intro b hb
      rw [Finset.mem_erase] at hb ⊢
      exact ⟨bp17_ne13 b hb.1, Finset.mem_univ _⟩
    · intro b₁ hb₁ b₂ hb₂ heq
      rw [Finset.mem_erase] at hb₁ hb₂
      exact bp17_inj b₁ b₂ hb₁.1 hb₂.1 heq
    · intro b' hb'
      rw [Finset.mem_erase] at hb'
      obtain ⟨b, hb4, rfl⟩ := bp17_surj b' hb'.1
      exact ⟨b, Finset.mem_erase.mpr ⟨hb4, Finset.mem_univ _⟩, rfl⟩
    · intro b hb
      rw [Finset.mem_erase] at hb
      let b' := bp17 b
      have hdiv17 := bp17_mod17 b hb.1
      let m : ℤ := ((4 * (b.val : ℤ) + 1) * (b'.val : ℤ) - (b.val : ℤ)) / 17
      have hm_eq : 17 * m = (4 * (b.val : ℤ) + 1) * (b'.val : ℤ) - (b.val : ℤ) :=
        Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hdiv17)
      let Mb : Matrix (Fin 2) (Fin 2) ℤ := !![4 * (b.val : ℤ) + 1, -m; 68, 1 - 4 * (b'.val : ℤ)]
      have hMbdet : Mb.det = 1 := by
        rw [Matrix.det_fin_two]
        simp only [Mb, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
        linarith
      have hMbmem : (⟨Mb, hMbdet⟩ : SL(2, ℤ)) ∈ CongruenceSubgroup.Gamma0 4 := by
        change (((68 : ℤ) : ZMod 4)) = 0; decide
      let γb : CongruenceSubgroup.Gamma0 4 := ⟨⟨Mb, hMbdet⟩, hMbmem⟩
      have hγb_coe : ((γb : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = Mb := rfl
      have hmat_eq : mat17Shift b.val * (V_mat : Matrix (Fin 2) (Fin 2) ℤ) =
          ((γb : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * mat17Shift b'.val := by
        rw [hγb_coe]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [mat17Shift, V_mat, Mb, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
      have hact_eq : matAct (mat17Shift b.val) (det_mat17Shift b.val) (V_mat • τ) =
          (γb : SL(2, ℤ)) • matAct (mat17Shift b'.val) (det_mat17Shift b'.val) τ := by
        rw [← matAct_SL2Z V_mat τ, ← matAct_mul _ _ (det_mat17Shift b.val) (by rw [V_mat.det_coe]; norm_num),
          ← matAct_SL2Z (γb : SL(2, ℤ)),
          ← matAct_mul _ _ (by rw [(γb : SL(2, ℤ)).det_coe]; norm_num) (det_mat17Shift b'.val)]
        ext; simp only [matAct, hmat_eq]
      have hfac : ((γb : SL(2, ℤ)) 1 0 : ℂ) * (matAct (mat17Shift b'.val) (det_mat17Shift b'.val) τ : ℂ) +
          ((γb : SL(2, ℤ)) 1 1 : ℂ) = 4 * (τ : ℂ) + 1 := by
        have h10 : ((γb : SL(2, ℤ)) 1 0 : ℂ) = 68 := by
          change ((Mb 1 0 : ℤ) : ℂ) = 68; simp [Mb]
        have h11 : ((γb : SL(2, ℤ)) 1 1 : ℂ) = 1 - 4 * (b'.val : ℂ) := by
          change ((Mb 1 1 : ℤ) : ℂ) = 1 - 4 * (b'.val : ℂ); simp [Mb]
        rw [h10, h11, matAct_mat17Shift_coe]
        push_cast; ring
      dsimp only [term, term0]
      rw [hact_eq, B_fun_pow16_Gamma0_4 γb _, hfac]
  unfold T17_B16_fun
  change (1 / 17 : ℂ) * ∑ b : Fin 17, term b +
      (17 : ℂ) ^ 7 * B_fun (matAct mat17Mul det_mat17Mul (V_mat • τ)) ^ 16 =
    (4 * (τ : ℂ) + 1) ^ 8 * ((1 / 17 : ℂ) * ∑ b : Fin 17, term0 b +
      (17 : ℂ) ^ 7 * B_fun (matAct mat17Mul det_mat17Mul τ) ^ 16)
  rw [← Finset.add_sum_erase Finset.univ term (Finset.mem_univ (4 : Fin 17)),
    ← Finset.add_sum_erase Finset.univ term0 (Finset.mem_univ (13 : Fin 17))]
  calc (1 / 17 : ℂ) * (term 4 + ∑ b ∈ Finset.univ.erase 4, term b) +
        (17 : ℂ) ^ 7 * B_fun (matAct mat17Mul det_mat17Mul (V_mat • τ)) ^ 16
      = (1 / 17 : ℂ) * term 4 + (1 / 17 : ℂ) * ∑ b ∈ Finset.univ.erase 4, term b +
          (17 : ℂ) ^ 7 * B_fun (matAct mat17Mul det_mat17Mul (V_mat • τ)) ^ 16 := by ring
    _ = (4 * (τ : ℂ) + 1) ^ 8 * ((17 : ℂ) ^ 7 * B_fun (matAct mat17Mul det_mat17Mul τ) ^ 16) +
          (1 / 17 : ℂ) * ((4 * (τ : ℂ) + 1) ^ 8 * ∑ b' ∈ Finset.univ.erase 13, term0 b') +
          (4 * (τ : ℂ) + 1) ^ 8 * ((1 / 17 : ℂ) * term0 13) := by
        rw [hb4_eq, h16_eq, hinf_eq]
    _ = _ := by ring

private lemma mdiff_sum {ι : Type*} (s : Finset ι) (F : ι → ℍ → ℂ)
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

private def T17_B16 : ModularForm Γ₀4 8 :=
  mkModularForm_Gamma04 ⟨4, rfl⟩ T17_B16_fun T17_B16_fun_T T17_B16_fun_V
    (fun τ => by
      have h1 : MDiff (fun z : ℍ => ∑ b : Fin 17, B_fun (matAct (mat17Shift b.val) (det_mat17Shift b.val) z) ^ 16) :=
        mdiff_sum Finset.univ _ fun b _ =>
          (mdiff_comp_matAct_upper mdiff_B_fun _ (mat17Shift_00 b.val) (mat17Shift_11 b.val) (mat17Shift_10 b.val)).pow 16
      have h2 : MDiff (fun z : ℍ => B_fun (matAct mat17Mul det_mat17Mul z) ^ 16) :=
        (mdiff_comp_matAct_upper mdiff_B_fun _ (by decide) (by decide) (by decide)).pow 16
      exact (mdifferentiableAt_const.mul (h1 τ)).add (mdifferentiableAt_const.mul (h2 τ)))
    (fun γ => by
      change IsBoundedAtImInfty ((((1 / 17 : ℂ) • (∑ b : Fin 17, fun τ =>
          B_fun (matAct (mat17Shift b.val) (det_mat17Shift b.val) τ) ^ 16)) +
          ((17 : ℂ) ^ 7 • (fun τ => B_fun (matAct mat17Mul det_mat17Mul τ) ^ 16))) ∣[(8 : ℤ)] γ)
      rw [slash_SL2Z_add, slash_SL2Z_smul, slash_SL2Z_smul, slash_SL2Z_sum]
      refine isBoundedAtImInfty_add (isBoundedAtImInfty_smul _ (isBoundedAtImInfty_sum Finset.univ _ fun b _ =>
        isBoundedAtImInfty_B_pow16_matAct (mat17Shift b.val)
          (mat17Shift_00 b.val) (mat17Shift_11 b.val) (mat17Shift_10 b.val) γ))
        (isBoundedAtImInfty_smul _ (isBoundedAtImInfty_B_pow16_matAct _ (by decide) (by decide) (by decide) γ)))

/-! #### `q`-expansion of `T₁₇(B¹⁶)` and Sturm bound -/

private lemma hasSum_bPow16 (τ : ℍ) :
    HasSum (fun m : ℕ => ((bPow 16 m : ℤ) : ℂ) • Function.Periodic.qParam (1 : ℝ) (τ : ℂ) ^ m)
      (B_fun τ ^ 16) := by
  have hb1 := B_fun_hasSum τ
  have hb1n := summable_norm_linear_qParam norm_bZ_le (norm_qParam_lt_one τ)
  obtain ⟨h2, hn2⟩ := hasSum_intCauchyMul hb1 hb1 hb1n hb1n
  obtain ⟨h4, hn4⟩ := hasSum_intCauchyMul h2 h2 hn2 hn2
  obtain ⟨h8, hn8⟩ := hasSum_intCauchyMul h4 h4 hn4 hn4
  obtain ⟨h16, _⟩ := hasSum_intCauchyMul h8 h8 hn8 hn8
  have h16_eq : ∀ m : ℕ, intCauchyMul (intCauchyMul (intCauchyMul (intCauchyMul bZ bZ) (intCauchyMul bZ bZ))
      (intCauchyMul (intCauchyMul bZ bZ) (intCauchyMul bZ bZ)))
      (intCauchyMul (intCauchyMul (intCauchyMul bZ bZ) (intCauchyMul bZ bZ))
      (intCauchyMul (intCauchyMul bZ bZ) (intCauchyMul bZ bZ))) m = bPow 16 m := by
    intro m
    exact intCauchyPow16_bZ_eq m
  have hpow : (((B_fun τ * B_fun τ) * (B_fun τ * B_fun τ)) *
      ((B_fun τ * B_fun τ) * (B_fun τ * B_fun τ))) *
      (((B_fun τ * B_fun τ) * (B_fun τ * B_fun τ)) *
      ((B_fun τ * B_fun τ) * (B_fun τ * B_fun τ))) = B_fun τ ^ 16 := by ring
  simpa only [h16_eq, hpow] using h16

private lemma roots_of_unity_sum (N : ℕ) (hN : 0 < N) (m : ℕ) :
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

private lemma qExpansion_coeff_T17_B16 (n : ℕ) :
    PowerSeries.coeff n (qExpansion 1 T17_B16) =
      ((bPow 16 (17 * n) + if 17 ∣ n then 17 ^ 7 * bPow 16 (n / 17) else 0 : ℤ) : ℂ) := by
  symm
  refine ModularFormClass.qExpansion_coeff_unique (F := ModularForm Γ₀4 8)
    (c := fun k => ((bPow 16 (17 * k) + if 17 ∣ k then 17 ^ 7 * bPow 16 (k / 17) else 0 : ℤ) : ℂ))
    (f := T17_B16) one_pos one_mem_strictPeriods_Gamma04 (fun τ => ?_) n
  let x := Function.Periodic.qParam (1 : ℝ) (τ : ℂ)
  let r := Function.Periodic.qParam (1 : ℝ) ((τ : ℂ) / 17)
  let ω := Complex.exp (2 * ↑Real.pi * Complex.I / 17)
  have hr17 : r ^ 17 = x := by
    dsimp only [r, x, Function.Periodic.qParam]
    rw [Complex.ofReal_one, div_one, div_one, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have hterm : ∀ b : Fin 17,
      HasSum (fun m : ℕ => ((bPow 16 m : ℤ) : ℂ) * ω ^ (b.val * m) * r ^ m)
        (B_fun (matAct (mat17Shift b.val) (det_mat17Shift b.val) τ) ^ 16) := by
    intro b
    have hs := hasSum_bPow16 (matAct (mat17Shift b.val) (det_mat17Shift b.val) τ)
    have hq : Function.Periodic.qParam (1 : ℝ) (matAct (mat17Shift b.val) (det_mat17Shift b.val) τ : ℂ) =
        ω ^ b.val * r := by
      dsimp only [ω, r, Function.Periodic.qParam]
      rw [matAct_mat17Shift_coe, Complex.ofReal_one, div_one, div_one, ← Complex.exp_nat_mul,
        ← Complex.exp_add]
      congr 1; push_cast; ring
    simp_rw [hq, mul_pow, ← pow_mul, smul_eq_mul] at hs
    refine hs.congr_fun fun m => ?_
    ring
  have hsum_b : HasSum (fun m : ℕ =>
      (∑ b : Fin 17, ((bPow 16 m : ℤ) : ℂ) * ω ^ (b.val * m) * r ^ m))
      (∑ b : Fin 17, B_fun (matAct (mat17Shift b.val) (det_mat17Shift b.val) τ) ^ 16) :=
    hasSum_sum fun b _ => hterm b
  have hsum_b' : HasSum (fun m : ℕ => if 17 ∣ m then ((bPow 16 m : ℤ) : ℂ) • r ^ m else 0)
      ((1 / 17 : ℂ) * ∑ b : Fin 17, B_fun (matAct (mat17Shift b.val) (det_mat17Shift b.val) τ) ^ 16) := by
    have hmul := hsum_b.mul_left (1 / 17 : ℂ)
    refine hmul.congr_fun fun m => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    dsimp only [ω]
    rw [show (17 : ℂ) = ((17 : ℕ) : ℂ) by norm_num, roots_of_unity_sum 17 (by decide) m]
    split_ifs <;> simp [smul_eq_mul]
    ring
  have hinj : Function.Injective (fun k : ℕ => 17 * k) := fun a b h => by dsimp at h; omega
  have hcomp1 : HasSum (fun k : ℕ => ((bPow 16 (17 * k) : ℤ) : ℂ) • x ^ k)
      ((1 / 17 : ℂ) * ∑ b : Fin 17, B_fun (matAct (mat17Shift b.val) (det_mat17Shift b.val) τ) ^ 16) := by
    have hcomp1_aux : HasSum
        ((fun m : ℕ => if 17 ∣ m then ((bPow 16 m : ℤ) : ℂ) • r ^ m else 0) ∘ (fun k : ℕ => 17 * k))
        ((1 / 17 : ℂ) * ∑ b : Fin 17, B_fun (matAct (mat17Shift b.val) (det_mat17Shift b.val) τ) ^ 16) := by
      rw [Function.Injective.hasSum_iff hinj (fun m hm => ?_)]
      · exact hsum_b'
      · rw [if_neg]
        intro hdvd; apply hm
        obtain ⟨k, rfl⟩ := hdvd
        exact ⟨k, rfl⟩
    refine hcomp1_aux.congr_fun fun k => ?_
    rw [Function.comp_apply, if_pos (dvd_mul_right 17 k), pow_mul, hr17]
  have h17τ : HasSum (fun m : ℕ => if 17 ∣ m then (((17 ^ 7 * bPow 16 (m / 17) : ℤ) : ℂ)) • x ^ m else 0)
      ((17 : ℂ) ^ 7 * B_fun (matAct mat17Mul det_mat17Mul τ) ^ 16) := by
    have hs := (hasSum_bPow16 (matAct mat17Mul det_mat17Mul τ)).mul_left ((17 : ℂ) ^ 7)
    have hq : Function.Periodic.qParam (1 : ℝ) (matAct mat17Mul det_mat17Mul τ : ℂ) = x ^ 17 := by
      dsimp only [x, Function.Periodic.qParam]
      rw [matAct_mat17Mul_coe, Complex.ofReal_one, div_one, div_one, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    simp_rw [hq, ← pow_mul, smul_eq_mul] at hs
    refine (Function.Injective.hasSum_iff hinj (fun m hm => ?_)).mp ?_
    · rw [if_neg]
      intro hdvd; apply hm
      obtain ⟨k, rfl⟩ := hdvd
      exact ⟨k, rfl⟩
    · refine hs.congr_fun fun k => ?_
      rw [Function.comp_apply, if_pos (dvd_mul_right 17 k), Nat.mul_div_cancel_left _ (by decide),
        smul_eq_mul, mul_comm 17 k]
      push_cast; ring
  have htot := hcomp1.add h17τ
  change HasSum _ (T17_B16_fun τ)
  refine htot.congr_fun fun m => ?_
  dsimp only [x]
  split_ifs
  · push_cast; simp [smul_eq_mul]; ring
  · push_cast; simp [smul_eq_mul]

private def A8B8_mf : ModularForm Γ₀4 8 :=
  ModularForm.mcast (by norm_num) ((A4_mf.pow 2).mul (B4_mf.pow 2)) rfl

private def A4B12_mf : ModularForm Γ₀4 8 :=
  ModularForm.mcast (by norm_num) (A4_mf.mul (B4_mf.pow 3)) rfl

private def B16_mf : ModularForm Γ₀4 8 :=
  ModularForm.mcast (by norm_num) (B4_mf.pow 4) rfl

private def T17_poly_mf : ModularForm Γ₀4 8 :=
  (772374528 : ℝ) • A8B8_mf - (772374528 : ℝ) • A4B12_mf + (410338674 : ℝ) • B16_mf

private lemma qExpansion_A8B8_coeff (n : ℕ) :
    PowerSeries.coeff n (qExpansion 1 A8B8_mf) = (intCauchyMul (aPow 8) (bPow 8) n : ℂ) := by
  dsimp only [A8B8_mf]
  rw [ModularForm.qExpansion_mcast, ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_Gamma04,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_Gamma04,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_Gamma04]
  have hA : qExpansion 1 A4_mf = PowerSeries.mk (fun m => (aPow 4 m : ℂ)) := by
    ext m; rw [qExpansion_coeff_A4_mf, intCauchyPow4_aZ_eq, PowerSeries.coeff_mk]
  have hB : qExpansion 1 B4_mf = PowerSeries.mk (fun m => (bPow 4 m : ℂ)) := by
    ext m; rw [qExpansion_coeff_B4_mf, intCauchyPow4_bZ_eq, PowerSeries.coeff_mk]
  have hA2 : (PowerSeries.mk (fun m => (aPow 4 m : ℂ))) ^ 2 =
      PowerSeries.mk (fun m => (aPow 8 m : ℂ)) := by
    ext m
    rw [pow_two, PowerSeries.coeff_mul, PowerSeries.coeff_mk, ← intCauchyMul_aPow 4 4 m,
      intCauchyMul, Int.cast_sum]
    refine Finset.sum_congr rfl fun p _ => by simp
  have hB2 : (PowerSeries.mk (fun m => (bPow 4 m : ℂ))) ^ 2 =
      PowerSeries.mk (fun m => (bPow 8 m : ℂ)) := by
    ext m
    rw [pow_two, PowerSeries.coeff_mul, PowerSeries.coeff_mk, ← intCauchyMul_bPow 4 4 m,
      intCauchyMul, Int.cast_sum]
    refine Finset.sum_congr rfl fun p _ => by simp
  rw [hA, hB, hA2, hB2, PowerSeries.coeff_mul, intCauchyMul, Int.cast_sum]
  refine Finset.sum_congr rfl fun p _ => by simp

private lemma qExpansion_A4B12_coeff (n : ℕ) :
    PowerSeries.coeff n (qExpansion 1 A4B12_mf) = (intCauchyMul (aPow 4) (bPow 12) n : ℂ) := by
  dsimp only [A4B12_mf]
  rw [ModularForm.qExpansion_mcast, ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_Gamma04,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_Gamma04]
  have hA : qExpansion 1 A4_mf = PowerSeries.mk (fun m => (aPow 4 m : ℂ)) := by
    ext m; rw [qExpansion_coeff_A4_mf, intCauchyPow4_aZ_eq, PowerSeries.coeff_mk]
  have hB : qExpansion 1 B4_mf = PowerSeries.mk (fun m => (bPow 4 m : ℂ)) := by
    ext m; rw [qExpansion_coeff_B4_mf, intCauchyPow4_bZ_eq, PowerSeries.coeff_mk]
  have hB3 : (PowerSeries.mk (fun m => (bPow 4 m : ℂ))) ^ 3 =
      PowerSeries.mk (fun m => (bPow 12 m : ℂ)) := by
    have hB2 : (PowerSeries.mk (fun m => (bPow 4 m : ℂ))) ^ 2 =
        PowerSeries.mk (fun m => (bPow 8 m : ℂ)) := by
      ext m
      rw [pow_two, PowerSeries.coeff_mul, PowerSeries.coeff_mk, ← intCauchyMul_bPow 4 4 m,
        intCauchyMul, Int.cast_sum]
      refine Finset.sum_congr rfl fun p _ => by simp
    ext m
    rw [pow_succ, hB2, PowerSeries.coeff_mul, PowerSeries.coeff_mk, ← intCauchyMul_bPow 8 4 m,
      intCauchyMul, Int.cast_sum]
    refine Finset.sum_congr rfl fun p _ => by simp
  rw [hA, hB, hB3, PowerSeries.coeff_mul, intCauchyMul, Int.cast_sum]
  refine Finset.sum_congr rfl fun p _ => by simp

private lemma qExpansion_B16_coeff (n : ℕ) :
    PowerSeries.coeff n (qExpansion 1 B16_mf) = (bPow 16 n : ℂ) := by
  dsimp only [B16_mf]
  rw [ModularForm.qExpansion_mcast, ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_Gamma04]
  have hB : qExpansion 1 B4_mf = PowerSeries.mk (fun m => (bPow 4 m : ℂ)) := by
    ext m; rw [qExpansion_coeff_B4_mf, intCauchyPow4_bZ_eq, PowerSeries.coeff_mk]
  have hB4 : (PowerSeries.mk (fun m => (bPow 4 m : ℂ))) ^ 4 =
      PowerSeries.mk (fun m => (bPow 16 m : ℂ)) := by
    have hB2 : (PowerSeries.mk (fun m => (bPow 4 m : ℂ))) ^ 2 =
        PowerSeries.mk (fun m => (bPow 8 m : ℂ)) := by
      ext m
      rw [pow_two, PowerSeries.coeff_mul, PowerSeries.coeff_mk, ← intCauchyMul_bPow 4 4 m,
        intCauchyMul, Int.cast_sum]
      refine Finset.sum_congr rfl fun p _ => by simp
    ext m
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hB2, pow_two, PowerSeries.coeff_mul,
      PowerSeries.coeff_mk, ← intCauchyMul_bPow 8 8 m, intCauchyMul, Int.cast_sum]
    refine Finset.sum_congr rfl fun p _ => by simp
  rw [hB, hB4, PowerSeries.coeff_mk]

private lemma qExpansion_real_smul (c : ℝ) (f : ModularForm Γ₀4 8) :
    qExpansion 1 ⇑(c • f) = (c : ℂ) • qExpansion 1 f := by
  have hcoe : ((c • f : ModularForm Γ₀4 8) : ℍ → ℂ) = (c : ℂ) • (f : ℍ → ℂ) := by
    ext τ
    change c • f τ = (c : ℂ) * f τ
    rw [Complex.real_smul]
  rw [hcoe]
  exact ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_Gamma04 (c : ℂ) f

private lemma qExpansion_T17_poly_coeff (n : ℕ) :
    PowerSeries.coeff n (qExpansion 1 T17_poly_mf) =
      ((772374528 * intCauchyMul (aPow 8) (bPow 8) n -
        772374528 * intCauchyMul (aPow 4) (bPow 12) n +
        410338674 * bPow 16 n : ℤ) : ℂ) := by
  dsimp only [T17_poly_mf]
  rw [FunLike.coe_add, ModularForm.qExpansion_add one_pos one_mem_strictPeriods_Gamma04,
    FunLike.coe_sub, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_Gamma04,
    qExpansion_real_smul, qExpansion_real_smul, qExpansion_real_smul]
  simp only [map_add, map_sub, PowerSeries.coeff_smul, smul_eq_mul, qExpansion_A8B8_coeff,
    qExpansion_A4B12_coeff, qExpansion_B16_coeff]
  push_cast; ring

private lemma T17_B16_eq_poly : T17_B16 = T17_poly_mf := by
  rw [← sub_eq_zero]
  refine sturm_bound_Gamma04 (T17_B16 - T17_poly_mf) fun n hn => ?_
  rw [FunLike.coe_sub, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_Gamma04, map_sub,
    qExpansion_coeff_T17_B16, qExpansion_T17_poly_coeff]
  have h17n : (17 ∣ n) ↔ n = 0 := ⟨fun h => by obtain ⟨k, rfl⟩ := h; omega, fun h => by subst h; exact dvd_zero 17⟩
  have hn_mem : n ∈ ([0, 1, 2, 3, 4] : List ℕ) := by simp; omega
  have hdec := t17_coeffs_decide n hn_mem
  have hdot1 : ∀ k ≤ 68, dotSign16 false a68_8_c a68_8_c k = aPow 16 k := fun k hk => by
    have hd := dotSign16_eq (s := false) (N := 68) (m₁ := 8) (m₂ := 8) hk (by omega) a68_8_eq a68_8_eq
    simpa [intCauchyMul_aPow] using hd
  have hb16_17n : (if n % 2 = 1 then -dotSign16 false a68_8_c a68_8_c (17 * n) else
      dotSign16 false a68_8_c a68_8_c (17 * n)) = bPow 16 (17 * n) := by
    rw [hdot1 (17 * n) (by omega), bPow_eq_sign_aPow, sign_neg_one_ite]
    have hm : (17 * n) % 2 = n % 2 := by omega
    simp [hm]
  have hb16_n : (if n % 2 = 1 then -dotSign16 false a68_8_c a68_8_c n else
      dotSign16 false a68_8_c a68_8_c n) = bPow 16 n := by
    rw [hdot1 n (by omega), bPow_eq_sign_aPow, sign_neg_one_ite]
  have hb16_0 : dotSign16 false a68_8_c a68_8_c 0 = bPow 16 0 := by
    rw [hdot1 0 (by decide), bPow_eq_sign_aPow]; simp
  have ha8b8 : dotSign16 true a68_8_c a68_8_c n = intCauchyMul (aPow 8) (bPow 8) n := by
    simpa using dotSign16_eq (s := true) (N := 68) (m₁ := 8) (m₂ := 8) (by omega) (by omega) a68_8_eq a68_8_eq
  have ha4b12 : dotSign16 true a68_4_c a5_12_c n = intCauchyMul (aPow 4) (bPow 12) n := by
    simpa using dotSign16_eq (s := true) (N := 4) (m₁ := 4) (m₂ := 12) (by omega) (by omega)
      (fun i hi => a68_4_eq i (by omega)) a5_12_eq
  rw [hb16_17n, hb16_0, ha8b8, ha4b12, hb16_n] at hdec
  have hint : bPow 16 (17 * n) + (if 17 ∣ n then 17 ^ 7 * bPow 16 (n / 17) else 0) =
      772374528 * intCauchyMul (aPow 8) (bPow 8) n -
        772374528 * intCauchyMul (aPow 4) (bPow 12) n +
        410338674 * bPow 16 n := by
    by_cases hn0 : n = 0
    · subst hn0; simpa using hdec
    · have hnd : ¬ 17 ∣ n := by rwa [h17n]
      simpa [hn0, hnd] using hdec
  rw [hint, sub_self]

private lemma qExpansion_T17_eq_poly (n : ℕ) :
    bPow 16 (17 * n) + (if 17 ∣ n then 17 ^ 7 * bPow 16 (n / 17) else 0) =
      772374528 * intCauchyMul (aPow 8) (bPow 8) n -
        772374528 * intCauchyMul (aPow 4) (bPow 12) n +
        410338674 * bPow 16 n := by
  have h := congrArg (PowerSeries.coeff n) (congrArg (fun f : ModularForm Γ₀4 8 => qExpansion 1 f) T17_B16_eq_poly)
  rw [qExpansion_coeff_T17_B16, qExpansion_T17_poly_coeff] at h
  exact Int.cast_injective h

private lemma aPow_cast_mod17 (m n : ℕ) :
    ((aPow m n : ℤ) : WeiMod17.K) = PowerSeries.coeff n (WeiMod17.A ^ m) := by
  induction m generalizing n with
  | zero =>
    unfold aPow
    split_ifs with h
    · subst h; simp [PowerSeries.coeff_one]
    · simp [PowerSeries.coeff_one, h]
  | succ m ih =>
    change ((intCauchyMul (aPow m) aZ n : ℤ) : WeiMod17.K) =
      PowerSeries.coeff n (WeiMod17.A ^ (m + 1))
    rw [pow_succ, intCauchyMul_cast_mod17 (aPow m) aZ (WeiMod17.A ^ m) WeiMod17.A ih aZ_cast_mod17 n]

private lemma bPow_cast_mod17 (m n : ℕ) :
    ((bPow m n : ℤ) : WeiMod17.K) = PowerSeries.coeff n (WeiMod17.B ^ m) := by
  induction m generalizing n with
  | zero =>
    unfold bPow
    split_ifs with h
    · subst h; simp [PowerSeries.coeff_one]
    · simp [PowerSeries.coeff_one, h]
  | succ m ih =>
    change ((intCauchyMul (bPow m) bZ n : ℤ) : WeiMod17.K) =
      PowerSeries.coeff n (WeiMod17.B ^ (m + 1))
    rw [pow_succ, intCauchyMul_cast_mod17 (bPow m) bZ (WeiMod17.B ^ m) WeiMod17.B ih bZ_cast_mod17 n]

private lemma U17_overG_eq :
    WeiMod17.U 17 WeiMod17.overG =
      WeiMod17.B ^ 7 * (PowerSeries.C (-4 : WeiMod17.K) * WeiMod17.A ^ 8 +
        PowerSeries.C (4 : WeiMod17.K) * WeiMod17.A ^ 4 * WeiMod17.B ^ 4 + WeiMod17.B ^ 8) := by
  have hU17_B16 : WeiMod17.U 17 (WeiMod17.B ^ 16) =
      WeiMod17.B ^ 8 * (PowerSeries.C (-4 : WeiMod17.K) * WeiMod17.A ^ 8 +
        PowerSeries.C (4 : WeiMod17.K) * WeiMod17.A ^ 4 * WeiMod17.B ^ 4 + WeiMod17.B ^ 8) := by
    ext n
    have hq := congrArg (Int.cast : ℤ → WeiMod17.K) (qExpansion_T17_eq_poly n)
    have h17p : ((17 ^ 7 : ℤ) : WeiMod17.K) = 0 := by decide
    have hc1 : (772374528 : WeiMod17.K) = (-4 : WeiMod17.K) := by decide
    have hc2 : (410338674 : WeiMod17.K) = (1 : WeiMod17.K) := by decide
    have hite : ((if 17 ∣ n then (17 : ℤ) ^ 7 * bPow 16 (n / 17) else 0 : ℤ) : WeiMod17.K) = 0 := by
      split_ifs
      · rw [Int.cast_mul, h17p, zero_mul]
      · simp
    rw [Int.cast_add, hite, add_zero] at hq
    push_cast at hq
    rw [bPow_cast_mod17 16 (17 * n),
      intCauchyMul_cast_mod17 (aPow 8) (bPow 8) (WeiMod17.A ^ 8) (WeiMod17.B ^ 8)
        (aPow_cast_mod17 8) (bPow_cast_mod17 8) n,
      intCauchyMul_cast_mod17 (aPow 4) (bPow 12) (WeiMod17.A ^ 4) (WeiMod17.B ^ 12)
        (aPow_cast_mod17 4) (bPow_cast_mod17 12) n,
      bPow_cast_mod17 16 n, hc1, hc2] at hq
    have hU : PowerSeries.coeff n (WeiMod17.U 17 (WeiMod17.B ^ 16)) =
        PowerSeries.coeff (17 * n) (WeiMod17.B ^ 16) := WeiMod17.coeff_U _ _ _
    rw [← hU] at hq
    rw [hq]
    have hrhs : PowerSeries.C (-4 : WeiMod17.K) * (WeiMod17.A ^ 8 * WeiMod17.B ^ 8) -
          PowerSeries.C (-4 : WeiMod17.K) * (WeiMod17.A ^ 4 * WeiMod17.B ^ 12) +
          1 * WeiMod17.B ^ 16 =
        WeiMod17.B ^ 8 * (PowerSeries.C (-4 : WeiMod17.K) * WeiMod17.A ^ 8 +
          PowerSeries.C (4 : WeiMod17.K) * WeiMod17.A ^ 4 * WeiMod17.B ^ 4 + WeiMod17.B ^ 8) := by
      have hc4 : -PowerSeries.C (-4 : WeiMod17.K) = PowerSeries.C (4 : WeiMod17.K) := by
        rw [← map_neg]; congr 1
      calc PowerSeries.C (-4 : WeiMod17.K) * (WeiMod17.A ^ 8 * WeiMod17.B ^ 8) -
            PowerSeries.C (-4 : WeiMod17.K) * (WeiMod17.A ^ 4 * WeiMod17.B ^ 12) +
            1 * WeiMod17.B ^ 16
          = PowerSeries.C (-4 : WeiMod17.K) * (WeiMod17.A ^ 8 * WeiMod17.B ^ 8) +
              (-PowerSeries.C (-4 : WeiMod17.K)) * (WeiMod17.A ^ 4 * WeiMod17.B ^ 12) +
              WeiMod17.B ^ 16 := by ring
        _ = PowerSeries.C (-4 : WeiMod17.K) * (WeiMod17.A ^ 8 * WeiMod17.B ^ 8) +
              PowerSeries.C (4 : WeiMod17.K) * (WeiMod17.A ^ 4 * WeiMod17.B ^ 12) +
              WeiMod17.B ^ 16 := by rw [hc4]
        _ = WeiMod17.B ^ 8 * (PowerSeries.C (-4 : WeiMod17.K) * WeiMod17.A ^ 8 +
              PowerSeries.C (4 : WeiMod17.K) * WeiMod17.A ^ 4 * WeiMod17.B ^ 4 + WeiMod17.B ^ 8) := by
            ring
    rw [← hrhs]
    simp [map_add]
  have hBmul := WeiMod17.B_mul_U17_overG
  rw [hU17_B16, show WeiMod17.B ^ 8 * (PowerSeries.C (-4 : WeiMod17.K) * WeiMod17.A ^ 8 +
      PowerSeries.C (4 : WeiMod17.K) * WeiMod17.A ^ 4 * WeiMod17.B ^ 4 + WeiMod17.B ^ 8) =
    WeiMod17.B * (WeiMod17.B ^ 7 * (PowerSeries.C (-4 : WeiMod17.K) * WeiMod17.A ^ 8 +
      PowerSeries.C (4 : WeiMod17.K) * WeiMod17.A ^ 4 * WeiMod17.B ^ 4 + WeiMod17.B ^ 8)) by ring] at hBmul
  exact WeiMod17.isUnit_B.mul_left_cancel hBmul

end

/-! ### Block 5: `G₁₁`, `T₁₁,χ * F₁₇` modularity (`B_TF₁₇`), `q`-expansion, and Sturm bound -/

private def bp121List : List (Fin 121) :=
  [0, 97, 54, 84, 107, 6, 68, 67, 0, 82, 15, 11, 20, 87, 117, 30, 17, 2, 45, 0, 60, 70, 22, 64,
   120, 29, 74, 28, 57, 23, 0, 38, 4, 33, 108, 32, 62, 118, 39, 112, 1, 0, 16, 59, 44, 31, 65, 95,
   41, 50, 46, 100, 0, 115, 114, 55, 75, 98, 7, 85, 61, 101, 78, 0, 93, 48, 66, 119, 10, 40, 8, 72,
   35, 56, 0, 71, 103, 77, 42, 43, 73, 52, 83, 90, 34, 0, 49, 37, 88, 86, 76, 106, 96, 94, 24, 12,
   0, 27, 92, 99, 9, 109, 18, 19, 105, 79, 111, 0, 5, 26, 110, 53, 21, 51, 63, 116, 13, 89, 0, 104, 81]

private def bp121 (b : Fin 121) : Fin 121 := bp121List.getD b.val 0

private def bp121InvList : List (Fin 121) :=
  [0, 40, 17, 0, 32, 108, 5, 58, 70, 100, 68, 11, 95, 116, 0, 10, 42, 16, 102, 103, 12, 112, 22, 29, 94,
   0, 109, 97, 27, 25, 15, 45, 35, 33, 84, 72, 0, 87, 31, 38, 69, 48, 78, 79, 44, 18, 50, 0, 65, 86,
   49, 113, 81, 111, 2, 55, 73, 28, 0, 43, 20, 60, 36, 114, 23, 46, 66, 7, 6, 0, 21, 75, 71, 80, 26,
   56, 90, 77, 62, 105, 0, 120, 9, 82, 3, 59, 89, 13, 88, 117, 83, 0, 98, 64, 93, 47, 92, 1, 57, 99,
   51, 61, 0, 76, 119, 104, 91, 4, 34, 101, 110, 106, 39, 0, 54, 53, 115, 14, 37, 67, 24]

private def bp121Inv (b' : Fin 121) : Fin 121 := bp121InvList.getD b'.val 0

private lemma bp121_ne91 : ∀ b : Fin 121, (4 * b.val + 1) % 11 ≠ 0 → bp121 b ≠ 91 := by decide
private lemma bp121_mod11_ne : ∀ b : Fin 121, (4 * b.val + 1) % 11 ≠ 0 → (1 - 4 * ((bp121 b).val : ℤ)) % 11 ≠ 0 := by decide
private lemma bp121_left_inv : ∀ b : Fin 121, (4 * b.val + 1) % 11 ≠ 0 → bp121Inv (bp121 b) = b := by decide
private lemma bp121_right_inv : ∀ b' : Fin 121, (1 - 4 * (b'.val : ℤ)) % 11 ≠ 0 →
    (4 * (bp121Inv b').val + 1) % 11 ≠ 0 ∧ bp121 (bp121Inv b') = b' := by decide

private lemma bp121_inj (b₁ b₂ : Fin 121) (h₁ : (4 * b₁.val + 1) % 11 ≠ 0)
    (h₂ : (4 * b₂.val + 1) % 11 ≠ 0) (heq : bp121 b₁ = bp121 b₂) : b₁ = b₂ := by
  rw [← bp121_left_inv b₁ h₁, ← bp121_left_inv b₂ h₂, heq]

private lemma bp121_surj (b' : Fin 121) (h : (1 - 4 * (b'.val : ℤ)) % 11 ≠ 0) :
    ∃ b : Fin 121, (4 * b.val + 1) % 11 ≠ 0 ∧ bp121 b = b' :=
  ⟨bp121Inv b', bp121_right_inv b' h⟩

private lemma bp121_mod121 : ∀ b : Fin 121, (4 * b.val + 1) % 11 ≠ 0 →
    ((4 * (b.val : ℤ) + 1) * ((bp121 b).val : ℤ) - (b.val : ℤ)) % 121 = 0 := by decide

private def aOfBList : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0]

private def aOfB (b : Fin 121) : ℕ := aOfBList.getD b.val 0

private def bOfAList : List (Fin 121) := [0, 52, 41, 118, 96, 107, 74, 85, 63, 19, 8]
private def bOfA (a : ℕ) : Fin 121 := bOfAList.getD a 0

private def bpOfAList : List (Fin 121) := [0, 113, 102, 58, 36, 47, 14, 25, 3, 80, 69]

private def bpOfA (a : ℕ) : Fin 121 := bpOfAList.getD a 0

private lemma aOfB_range : ∀ b : Fin 121, (4 * b.val + 1) % 11 = 0 → b ≠ 30 →
    1 ≤ aOfB b ∧ aOfB b < 11 := by decide
private lemma aOfB_left_inv : ∀ b : Fin 121, (4 * b.val + 1) % 11 = 0 → b ≠ 30 →
    bOfA (aOfB b) = b := by decide
private lemma aOfB_right_inv : ∀ a ∈ Finset.Ico (1 : ℕ) 11,
    ((4 * (bOfA a).val + 1) % 11 = 0 ∧ bOfA a ≠ 30) ∧ aOfB (bOfA a) = a := by decide
private lemma aOfB_inj (b₁ b₂ : Fin 121)
    (h₁ : (4 * b₁.val + 1) % 11 = 0 ∧ b₁ ≠ 30) (h₂ : (4 * b₂.val + 1) % 11 = 0 ∧ b₂ ≠ 30)
    (heq : aOfB b₁ = aOfB b₂) : b₁ = b₂ := by
  rw [← aOfB_left_inv b₁ h₁.1 h₁.2, ← aOfB_left_inv b₂ h₂.1 h₂.2, heq]
private lemma aOfB_surj (a : ℕ) (ha : a ∈ Finset.Ico (1 : ℕ) 11) :
    ∃ b : Fin 121, ((4 * b.val + 1) % 11 = 0 ∧ b ≠ 30) ∧ aOfB b = a :=
  ⟨bOfA a, aOfB_right_inv a ha⟩
private lemma aOfB_congr : ∀ b : Fin 121, (4 * b.val + 1) % 11 = 0 → b ≠ 30 →
    ((b.val : ℤ) - ((4 * (b.val : ℤ) + 1) / 11) * (aOfB b : ℤ)) % 11 = 0 := by decide

private lemma bpOfA_mod11 : ∀ a ∈ Finset.Ico (1 : ℕ) 11,
    (1 - 4 * ((bpOfA a).val : ℤ)) % 11 = 0 ∧ bpOfA a ≠ 91 := by decide
private lemma bpOfA_inj : ∀ a₁ ∈ Finset.Ico (1 : ℕ) 11, ∀ a₂ ∈ Finset.Ico (1 : ℕ) 11,
    bpOfA a₁ = bpOfA a₂ → a₁ = a₂ := by decide
private lemma bpOfA_surj : ∀ b' : Fin 121, (1 - 4 * (b'.val : ℤ)) % 11 = 0 → b' ≠ 91 →
    ∃ a ∈ Finset.Ico (1 : ℕ) 11, bpOfA a = b' := by decide
private lemma bpOfA_mod121 : ∀ a ∈ Finset.Ico (1 : ℕ) 11,
    ((a : ℤ) - (11 + 4 * (a : ℤ)) * ((bpOfA a).val : ℤ)) % 121 = 0 := by decide
private lemma bpOfA_d_neg : ∀ a ∈ Finset.Ico (1 : ℕ) 11,
    (1 - 4 * ((bpOfA a).val : ℤ)) / 11 < 0 := by decide

noncomputable section

/-! #### Gauss sum `G₁₁` and Jacobi symbol mod 11 -/

private lemma jacobiSym_sq_11 {k : ℤ} (hk : ¬ (11 : ℤ) ∣ k) :
    jacobiSym (k ^ 2) 11 = 1 := by
  rw [pow_two, jacobiSym.mul_left]
  have h1 : jacobiSym k 11 = 1 ∨ jacobiSym k 11 = -1 := by
    refine jacobiSym.eq_one_or_neg_one ?_
    have hp : Nat.Prime 11 := by decide
    refine hp.coprime_iff_not_dvd.mpr (fun hd => hk (Int.natCast_dvd.mpr hd)) |>.symm
  rcases h1 with h | h <;> rw [h] <;> norm_num

private lemma jacobiSym_11_eval (a : ℤ) :
    jacobiSym a 11 = if a % 11 = 0 then 0 else
      if a % 11 = 1 ∨ a % 11 = 3 ∨ a % 11 = 4 ∨ a % 11 = 5 ∨ a % 11 = 9 then 1 else -1 := by
  have hmod : jacobiSym a 11 = jacobiSym (a % 11) 11 := jacobiSym.mod_left a 11
  have hr : a % 11 = 0 ∨ a % 11 = 1 ∨ a % 11 = 2 ∨ a % 11 = 3 ∨ a % 11 = 4 ∨ a % 11 = 5 ∨
      a % 11 = 6 ∨ a % 11 = 7 ∨ a % 11 = 8 ∨ a % 11 = 9 ∨ a % 11 = 10 := by omega
  have h2 : jacobiSym (2 : ℤ) 11 = -1 := by
    rw [jacobiSym.at_two (by decide : Odd 11)]
    have hz : ((11 : ℕ) : ZMod 8) = 3 := by decide
    rw [hz]; decide
  have h1 : jacobiSym (1 : ℤ) 11 = 1 := by simp [jacobiSym.one_left]
  have h4 : jacobiSym (4 : ℤ) 11 = 1 := by
    rw [show (4 : ℤ) = (2 : ℤ) ^ 2 by ring]
    exact jacobiSym_sq_11 (k := 2) (by omega)
  have h9 : jacobiSym (9 : ℤ) 11 = 1 := by
    rw [show (9 : ℤ) = (3 : ℤ) ^ 2 by ring]
    exact jacobiSym_sq_11 (k := 3) (by omega)
  have h5 : jacobiSym (5 : ℤ) 11 = 1 := by
    rw [jacobiSym.mod_left (5 : ℤ) 11,
      show (5 : ℤ) % ((11 : ℕ) : ℤ) = (4 ^ 2 : ℤ) % ((11 : ℕ) : ℤ) by norm_num,
      ← jacobiSym.mod_left (4 ^ 2) 11]
    exact jacobiSym_sq_11 (k := 4) (by omega)
  have h3 : jacobiSym (3 : ℤ) 11 = 1 := by
    rw [jacobiSym.mod_left (3 : ℤ) 11,
      show (3 : ℤ) % ((11 : ℕ) : ℤ) = (5 ^ 2 : ℤ) % ((11 : ℕ) : ℤ) by norm_num,
      ← jacobiSym.mod_left (5 ^ 2) 11]
    exact jacobiSym_sq_11 (k := 5) (by omega)
  have h6 : jacobiSym (6 : ℤ) 11 = -1 := by
    rw [show (6 : ℤ) = 2 * 3 by ring, jacobiSym.mul_left, h2, h3]; norm_num
  have h7 : jacobiSym (7 : ℤ) 11 = -1 := by
    rw [jacobiSym.mod_left (7 : ℤ) 11,
      show (7 : ℤ) % ((11 : ℕ) : ℤ) = (2 * 9 : ℤ) % ((11 : ℕ) : ℤ) by norm_num,
      ← jacobiSym.mod_left (2 * 9) 11, jacobiSym.mul_left, h2, h9]; norm_num
  have h8 : jacobiSym (8 : ℤ) 11 = -1 := by
    rw [show (8 : ℤ) = 2 * 4 by ring, jacobiSym.mul_left, h2, h4]; norm_num
  have h10 : jacobiSym (10 : ℤ) 11 = -1 := by
    rw [show (10 : ℤ) = 2 * 5 by ring, jacobiSym.mul_left, h2, h5]; norm_num
  rw [hmod]
  rcases hr with h | h | h | h | h | h | h | h | h | h | h <;> rw [h]
  · simp [jacobiSym.zero_left (by decide : 1 < 11)]
  · simp [h1]
  · simp [h2]
  · simp [h3]
  · simp [h4]
  · simp [h5]
  · simp [h6]
  · simp [h7]
  · simp [h8]
  · simp [h9]
  · simp [h10]

private lemma jacobiSym_11_sum_zero :
    (∑ a ∈ Finset.Ico (1 : ℕ) 11, jacobiSym (a : ℤ) 11) = 0 := by
  have hterm : ∀ a ∈ Finset.Ico (1 : ℕ) 11, jacobiSym (a : ℤ) 11 =
      if (a : ℤ) % 11 = 0 then 0 else
        if (a : ℤ) % 11 = 1 ∨ (a : ℤ) % 11 = 3 ∨ (a : ℤ) % 11 = 4 ∨
          (a : ℤ) % 11 = 5 ∨ (a : ℤ) % 11 = 9 then 1 else -1 :=
    fun a _ => jacobiSym_11_eval a
  rw [Finset.sum_congr rfl hterm]
  decide

private lemma jacobiSym_11_neg (a : ℤ) :
    jacobiSym (-a) 11 = -jacobiSym a 11 := by
  rw [show -a = (-1 : ℤ) * a by ring, jacobiSym.mul_left,
    jacobiSym.at_neg_one (by decide : Odd 11)]
  have hz : ((11 : ℕ) : ZMod 4) = 3 := by decide
  rw [hz]; norm_num

private def G11 : ℂ :=
  ∑ a ∈ Finset.Ico (1 : ℕ) 11,
    (jacobiSym (a : ℤ) 11 : ℂ) * Complex.exp (2 * ↑Real.pi * Complex.I * (a : ℂ) / 11)

private lemma G11_mul_orth (n : ℕ) :
    (∑ a ∈ Finset.Ico (1 : ℕ) 11, (jacobiSym (a : ℤ) 11 : ℂ) *
        Complex.exp (2 * ↑Real.pi * Complex.I * ((a * n : ℕ) : ℂ) / 11)) =
      (jacobiSym (n : ℤ) 11 : ℂ) * G11 := by
  by_cases h11 : 11 ∣ n
  · obtain ⟨k, rfl⟩ := h11
    have hjac0 : jacobiSym ((11 * k : ℕ) : ℤ) 11 = 0 := by
      rw [jacobiSym_11_eval]; simp [Int.mul_emod_right]
    rw [hjac0, Int.cast_zero, zero_mul]
    have hexp1 : ∀ a ∈ Finset.Ico (1 : ℕ) 11,
        Complex.exp (2 * ↑Real.pi * Complex.I * ((a * (11 * k) : ℕ) : ℂ) / 11) = 1 := by
      intro a _
      rw [show (2 * ↑Real.pi * Complex.I * ((a * (11 * k) : ℕ) : ℂ) / 11 : ℂ) =
          ↑(a * k) * (2 * ↑Real.pi * Complex.I) by push_cast; ring]
      exact Complex.exp_nat_mul_two_pi_mul_I (a * k)
    rw [Finset.sum_congr rfl fun a ha => by rw [hexp1 a ha, mul_one], ← Int.cast_sum,
      jacobiSym_11_sum_zero, Int.cast_zero]
  · have hn_sq : (jacobiSym (n : ℤ) 11 : ℂ) * (jacobiSym (n : ℤ) 11 : ℂ) = 1 := by
      rw [← Int.cast_mul, ← jacobiSym.mul_left, ← pow_two,
        jacobiSym_sq_11 (k := n) (fun h => h11 (Int.natCast_dvd_natCast.mp h)), Int.cast_one]
    let f : ℕ → ℕ := fun a => (a * n) % 11
    have hbij : ∀ a ∈ Finset.Ico (1 : ℕ) 11, f a ∈ Finset.Ico (1 : ℕ) 11 := by
      intro a ha
      rw [Finset.mem_Ico] at ha ⊢
      refine ⟨Nat.pos_of_ne_zero fun h0 => ?_, Nat.mod_lt _ (by decide)⟩
      have h11a : 11 ∣ a * n := Nat.dvd_of_mod_eq_zero h0
      have h11p : Nat.Prime 11 := by decide
      rcases h11p.dvd_mul.mp h11a with h | h
      · omega
      · exact h11 h
    have hinj : ∀ a₁ ∈ Finset.Ico (1 : ℕ) 11, ∀ a₂ ∈ Finset.Ico (1 : ℕ) 11, f a₁ = f a₂ → a₁ = a₂ := by
      intro a₁ ha₁ a₂ ha₂ heq
      rw [Finset.mem_Ico] at ha₁ ha₂
      have h11_dvd : (11 : ℤ) ∣ ((a₁ : ℤ) - (a₂ : ℤ)) * (n : ℤ) := by
        dsimp [f] at heq
        have hm : ((a₁ * n : ℕ) : ℤ) % 11 = ((a₂ * n : ℕ) : ℤ) % 11 := by exact_mod_cast heq
        have heq2 : ((a₁ : ℤ) - (a₂ : ℤ)) * (n : ℤ) = (a₁ * n : ℕ) - (a₂ * n : ℕ) := by push_cast; ring
        exact Int.dvd_iff_emod_eq_zero.mpr (heq2 ▸ (by omega : (((a₁ * n : ℕ) : ℤ) - ((a₂ * n : ℕ) : ℤ)) % 11 = 0))
      have hp : Prime (11 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
      rcases hp.dvd_or_dvd h11_dvd with h | h
      · omega
      · exfalso; exact h11 (Int.natCast_dvd_natCast.mp h)
    have hsurj : ∀ b ∈ Finset.Ico (1 : ℕ) 11, ∃ a ∈ Finset.Ico (1 : ℕ) 11, f a = b := by
      have hcard : ((Finset.Ico (1 : ℕ) 11).image f).card = (Finset.Ico (1 : ℕ) 11).card :=
        Finset.card_image_of_injOn fun a₁ ha₁ a₂ ha₂ h => hinj a₁ ha₁ a₂ ha₂ h
      have hsub : (Finset.Ico (1 : ℕ) 11).image f = Finset.Ico (1 : ℕ) 11 :=
        Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hbij) hcard.ge
      intro b hb
      rw [← hsub, Finset.mem_image] at hb
      exact hb
    have hsum_eq : G11 = ∑ a ∈ Finset.Ico (1 : ℕ) 11, (jacobiSym (f a : ℤ) 11 : ℂ) *
        Complex.exp (2 * ↑Real.pi * Complex.I * (f a : ℂ) / 11) := by
      dsimp only [G11]
      symm
      refine Finset.sum_bij (fun a _ => f a) hbij hinj
        (fun b hb => by obtain ⟨a, ha, rfl⟩ := hsurj b hb; exact ⟨a, ha, rfl⟩) (fun _ _ => rfl)
    rw [hsum_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hexp_eq : Complex.exp (2 * ↑Real.pi * Complex.I * (f a : ℂ) / 11) =
        Complex.exp (2 * ↑Real.pi * Complex.I * ((a * n : ℕ) : ℂ) / 11) := by
      dsimp only [f]
      have hdiv : (a * n : ℕ) = 11 * ((a * n) / 11) + (a * n) % 11 := (Nat.div_add_mod _ _).symm
      have hcast : ((a * n : ℕ) : ℂ) = 11 * ((a * n / 11 : ℕ) : ℂ) + ((a * n % 11 : ℕ) : ℂ) := by
        exact_mod_cast hdiv
      rw [show (2 * ↑Real.pi * Complex.I * ((a * n : ℕ) : ℂ) / 11 : ℂ) =
          2 * ↑Real.pi * Complex.I * ((a * n % 11 : ℕ) : ℂ) / 11 +
          ↑((a * n) / 11) * (2 * ↑Real.pi * Complex.I) by
        linear_combination (2 * ↑Real.pi * Complex.I / 11) * hcast,
        Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
    have hjac_eq : (jacobiSym (n : ℤ) 11 : ℂ) * (jacobiSym (f a : ℤ) 11 : ℂ) =
        (jacobiSym (a : ℤ) 11 : ℂ) := by
      have hm : jacobiSym (f a : ℤ) 11 = jacobiSym (a : ℤ) 11 * jacobiSym (n : ℤ) 11 := by
        dsimp only [f]
        rw [Int.natCast_emod, Nat.cast_mul, ← jacobiSym.mod_left ((a : ℤ) * (n : ℤ)) 11]
        exact jacobiSym.mul_left a n 11
      rw [hm, Int.cast_mul]
      calc (jacobiSym (n : ℤ) 11 : ℂ) * ((jacobiSym (a : ℤ) 11 : ℂ) * (jacobiSym (n : ℤ) 11 : ℂ))
          = ((jacobiSym (n : ℤ) 11 : ℂ) * (jacobiSym (n : ℤ) 11 : ℂ)) * (jacobiSym (a : ℤ) 11 : ℂ) := by ring
        _ = (jacobiSym (a : ℤ) 11 : ℂ) := by rw [hn_sq, one_mul]
    rw [hexp_eq, ← mul_assoc, hjac_eq]

private lemma G11_re : G11.re = 0 := by
  dsimp only [G11]
  rw [Complex.re_sum]
  have hterm : ∀ a ∈ Finset.Ico (1 : ℕ) 11,
      ((jacobiSym (a : ℤ) 11 : ℂ) * Complex.exp (2 * ↑Real.pi * Complex.I * (a : ℂ) / 11)).re =
      (jacobiSym (a : ℤ) 11 : ℝ) * Real.cos (2 * Real.pi * (a : ℝ) / 11) := by
    intro a _
    rw [show (2 * ↑Real.pi * Complex.I * (a : ℂ) / 11 : ℂ) =
        ↑(2 * Real.pi * (a : ℝ) / 11) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_intCast, Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [Finset.sum_congr rfl hterm]
  have hrev : ∑ a ∈ Finset.Ico (1 : ℕ) 11, (jacobiSym (a : ℤ) 11 : ℝ) * Real.cos (2 * Real.pi * (a : ℝ) / 11) =
      ∑ a ∈ Finset.Ico (1 : ℕ) 11, (jacobiSym ((11 - a : ℕ) : ℤ) 11 : ℝ) * Real.cos (2 * Real.pi * ((11 - a : ℕ) : ℝ) / 11) := by
    symm
    refine Finset.sum_bij (fun a _ => 11 - a) (fun a ha => by rw [Finset.mem_Ico] at ha ⊢; omega)
      (fun a₁ ha₁ a₂ ha₂ h => by rw [Finset.mem_Ico] at ha₁ ha₂; omega)
      (fun b hb => ⟨11 - b, by rw [Finset.mem_Ico] at hb ⊢; omega, by rw [Finset.mem_Ico] at hb; omega⟩)
      (fun _ _ => rfl)
  have hpair : ∑ a ∈ Finset.Ico (1 : ℕ) 11, (jacobiSym ((11 - a : ℕ) : ℤ) 11 : ℝ) *
        Real.cos (2 * Real.pi * ((11 - a : ℕ) : ℝ) / 11) =
      -(∑ a ∈ Finset.Ico (1 : ℕ) 11, (jacobiSym (a : ℤ) 11 : ℝ) * Real.cos (2 * Real.pi * (a : ℝ) / 11)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mem_Ico] at ha
    have hcos : Real.cos (2 * Real.pi * ((11 - a : ℕ) : ℝ) / 11) = Real.cos (2 * Real.pi * (a : ℝ) / 11) := by
      have hcast : ((11 - a : ℕ) : ℝ) = 11 - (a : ℝ) := by
        rw [Nat.cast_sub (by omega : a ≤ 11)]; norm_num
      rw [hcast, show 2 * Real.pi * (11 - (a : ℝ)) / 11 = 2 * Real.pi - 2 * Real.pi * (a : ℝ) / 11 by ring,
        Real.cos_two_pi_sub]
    have hjac : jacobiSym ((11 - a : ℕ) : ℤ) 11 = -jacobiSym (a : ℤ) 11 := by
      have hcast : ((11 - a : ℕ) : ℤ) = 11 - (a : ℤ) := by omega
      rw [hcast, jacobiSym.mod_left (11 - (a : ℤ)) 11,
        show (11 - (a : ℤ)) % ((11 : ℕ) : ℤ) = (-a) % ((11 : ℕ) : ℤ) by omega,
        ← jacobiSym.mod_left (-a) 11, jacobiSym_11_neg]
    rw [hcos, hjac, Int.cast_neg]
    ring
  linarith

private lemma G11_sq : G11 ^ 2 = -11 := by
  rw [pow_two]
  have hG : G11 * G11 = ∑ a ∈ Finset.Ico (1 : ℕ) 11, ∑ b ∈ Finset.Ico (1 : ℕ) 11,
      (jacobiSym (a : ℤ) 11 : ℂ) * (jacobiSym (b : ℤ) 11 : ℂ) *
        Complex.exp (2 * ↑Real.pi * Complex.I * ((a + b : ℕ) : ℂ) / 11) := by
    dsimp only [G11]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [show (2 * ↑Real.pi * Complex.I * ((a + b : ℕ) : ℂ) / 11 : ℂ) =
        2 * ↑Real.pi * Complex.I * (a : ℂ) / 11 + 2 * ↑Real.pi * Complex.I * (b : ℂ) / 11 by
      push_cast; ring, Complex.exp_add]
    ring
  rw [hG]
  have hinner : ∀ a ∈ Finset.Ico (1 : ℕ) 11,
      (∑ b ∈ Finset.Ico (1 : ℕ) 11, (jacobiSym (a : ℤ) 11 : ℂ) * (jacobiSym (b : ℤ) 11 : ℂ) *
        Complex.exp (2 * ↑Real.pi * Complex.I * ((a + b : ℕ) : ℂ) / 11)) =
      ∑ u ∈ Finset.Ico (1 : ℕ) 11, (jacobiSym (u : ℤ) 11 : ℂ) *
        Complex.exp (2 * ↑Real.pi * Complex.I * ((a * (1 + u) : ℕ) : ℂ) / 11) := by
    intro a ha
    rw [Finset.mem_Ico] at ha
    have ha11 : ¬ 11 ∣ a := fun h => by have := Nat.le_of_dvd ha.1 h; omega
    let g : ℕ → ℕ := fun u => (a * u) % 11
    have hbij : ∀ u ∈ Finset.Ico (1 : ℕ) 11, g u ∈ Finset.Ico (1 : ℕ) 11 := by
      intro u hu
      rw [Finset.mem_Ico] at hu ⊢
      refine ⟨Nat.pos_of_ne_zero fun h0 => ?_, Nat.mod_lt _ (by decide)⟩
      have h11p : Nat.Prime 11 := by decide
      rcases h11p.dvd_mul.mp (Nat.dvd_of_mod_eq_zero h0) with h | h
      · exact ha11 h
      · have := Nat.le_of_dvd hu.1 h; omega
    have hinj : ∀ u₁ ∈ Finset.Ico (1 : ℕ) 11, ∀ u₂ ∈ Finset.Ico (1 : ℕ) 11, g u₁ = g u₂ → u₁ = u₂ := by
      intro u₁ hu₁ u₂ hu₂ heq
      rw [Finset.mem_Ico] at hu₁ hu₂
      have h11_dvd : (11 : ℤ) ∣ (a : ℤ) * ((u₁ : ℤ) - (u₂ : ℤ)) := by
        dsimp [g] at heq
        have hm : ((a * u₁ : ℕ) : ℤ) % 11 = ((a * u₂ : ℕ) : ℤ) % 11 := by exact_mod_cast heq
        have heq2 : (a : ℤ) * ((u₁ : ℤ) - (u₂ : ℤ)) = (a * u₁ : ℕ) - (a * u₂ : ℕ) := by push_cast; ring
        exact Int.dvd_iff_emod_eq_zero.mpr (heq2 ▸ (by omega : (((a * u₁ : ℕ) : ℤ) - ((a * u₂ : ℕ) : ℤ)) % 11 = 0))
      have hp : Prime (11 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
      rcases hp.dvd_or_dvd h11_dvd with h | h
      · exfalso; exact ha11 (Int.natCast_dvd_natCast.mp h)
      · omega
    have hsurj : ∀ b ∈ Finset.Ico (1 : ℕ) 11, ∃ u ∈ Finset.Ico (1 : ℕ) 11, g u = b := by
      have hcard : ((Finset.Ico (1 : ℕ) 11).image g).card = (Finset.Ico (1 : ℕ) 11).card :=
        Finset.card_image_of_injOn fun u₁ hu₁ u₂ hu₂ h => hinj u₁ hu₁ u₂ hu₂ h
      have hsub : (Finset.Ico (1 : ℕ) 11).image g = Finset.Ico (1 : ℕ) 11 :=
        Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hbij) hcard.ge
      intro b hb
      rw [← hsub, Finset.mem_image] at hb
      exact hb
    symm
    refine Finset.sum_bij (fun u _ => g u) hbij hinj
      (fun b hb => by obtain ⟨u, hu, rfl⟩ := hsurj b hb; exact ⟨u, hu, rfl⟩) fun u _ => ?_
    have hexp : Complex.exp (2 * ↑Real.pi * Complex.I * ((a + g u : ℕ) : ℂ) / 11) =
        Complex.exp (2 * ↑Real.pi * Complex.I * ((a * (1 + u) : ℕ) : ℂ) / 11) := by
      dsimp only [g]
      have hdiv : a * u = 11 * ((a * u) / 11) + (a * u) % 11 := (Nat.div_add_mod _ _).symm
      have hcast : (a : ℂ) * (u : ℂ) = 11 * ((a * u / 11 : ℕ) : ℂ) + ((a * u % 11 : ℕ) : ℂ) := by
        have := congrArg (Nat.cast : ℕ → ℂ) hdiv
        push_cast at this
        exact this
      rw [show (2 * ↑Real.pi * Complex.I * ((a * (1 + u) : ℕ) : ℂ) / 11 : ℂ) =
          2 * ↑Real.pi * Complex.I * ((a + (a * u) % 11 : ℕ) : ℂ) / 11 +
          ↑((a * u) / 11) * (2 * ↑Real.pi * Complex.I) by
        push_cast
        linear_combination (2 * ↑Real.pi * Complex.I / 11) * hcast,
        Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
    have hjac : (jacobiSym (a : ℤ) 11 : ℂ) * (jacobiSym (g u : ℤ) 11 : ℂ) = (jacobiSym (u : ℤ) 11 : ℂ) := by
      have ha_sq : (jacobiSym (a : ℤ) 11 : ℂ) * (jacobiSym (a : ℤ) 11 : ℂ) = 1 := by
        rw [← Int.cast_mul, ← jacobiSym.mul_left, ← pow_two,
          jacobiSym_sq_11 (k := a) (fun h => ha11 (Int.natCast_dvd_natCast.mp h)), Int.cast_one]
      have hm : jacobiSym (g u : ℤ) 11 = jacobiSym (a : ℤ) 11 * jacobiSym (u : ℤ) 11 := by
        dsimp only [g]
        rw [Int.natCast_emod, Nat.cast_mul, ← jacobiSym.mod_left ((a : ℤ) * (u : ℤ)) 11]
        exact jacobiSym.mul_left a u 11
      rw [hm, Int.cast_mul]
      calc (jacobiSym (a : ℤ) 11 : ℂ) * ((jacobiSym (a : ℤ) 11 : ℂ) * (jacobiSym (u : ℤ) 11 : ℂ))
          = ((jacobiSym (a : ℤ) 11 : ℂ) * (jacobiSym (a : ℤ) 11 : ℂ)) * (jacobiSym (u : ℤ) 11 : ℂ) := by ring
        _ = (jacobiSym (u : ℤ) 11 : ℂ) := by rw [ha_sq, one_mul]
    rw [hexp, hjac]
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  have hsum_a : ∀ u ∈ Finset.Ico (1 : ℕ) 11,
      (∑ a ∈ Finset.Ico (1 : ℕ) 11, (jacobiSym (u : ℤ) 11 : ℂ) *
        Complex.exp (2 * ↑Real.pi * Complex.I * ((a * (1 + u) : ℕ) : ℂ) / 11)) =
      (jacobiSym (u : ℤ) 11 : ℂ) * ((if 11 ∣ (1 + u) then (11 : ℂ) else 0) - 1) := by
    intro u _
    rw [← Finset.mul_sum]
    congr 1
    let ω := Complex.exp (2 * ↑Real.pi * Complex.I / 11)
    have hadd : (∑ a ∈ Finset.Ico (1 : ℕ) 11, Complex.exp (2 * ↑Real.pi * Complex.I * ((a * (1 + u) : ℕ) : ℂ) / 11)) + 1 =
        ∑ a : Fin 11, ω ^ (a.val * (1 + u)) := by
      have h0 : ∑ a : Fin 11, ω ^ (a.val * (1 + u)) =
          1 + ∑ a ∈ Finset.Ico (1 : ℕ) 11, ω ^ (a * (1 + u)) := by
        rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => ω ^ (k * (1 + u))) 11,
          ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (by decide : 0 < 11)]
        simp
      have he : ∀ a ∈ Finset.Ico (1 : ℕ) 11,
          Complex.exp (2 * ↑Real.pi * Complex.I * ((a * (1 + u) : ℕ) : ℂ) / 11) = ω ^ (a * (1 + u)) := by
        intro a _
        dsimp only [ω]
        rw [← Complex.exp_nat_mul]
        congr 1; push_cast; ring
      rw [h0, Finset.sum_congr rfl he]
      ring
    have hω : ∑ a : Fin 11, ω ^ (a.val * (1 + u)) = if 11 ∣ (1 + u) then (11 : ℂ) else 0 := by
      dsimp only [ω]
      rw [show (11 : ℂ) = ((11 : ℕ) : ℂ) by norm_num, roots_of_unity_sum 11 (by decide) (1 + u)]
    linear_combination hadd + hω
  rw [Finset.sum_congr rfl hsum_a]
  have hev : ∀ u ∈ Finset.Ico (1 : ℕ) 11, (11 ∣ (1 + u)) ↔ u = 10 := by
    intro u hu; rw [Finset.mem_Ico] at hu; constructor <;> intro h <;> [omega; (subst h; decide)]
  have hsplit : ∑ u ∈ Finset.Ico (1 : ℕ) 11,
      (jacobiSym (u : ℤ) 11 : ℂ) * ((if 11 ∣ (1 + u) then (11 : ℂ) else 0) - 1) =
      (∑ u ∈ Finset.Ico (1 : ℕ) 11, if u = 10 then (jacobiSym (10 : ℤ) 11 : ℂ) * 11 else 0) -
        ∑ u ∈ Finset.Ico (1 : ℕ) 11, (jacobiSym (u : ℤ) 11 : ℂ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u hu => ?_
    simp only [hev u hu]
    split_ifs with hu10
    · subst hu10; ring
    · ring
  have h10 : ∑ u ∈ Finset.Ico (1 : ℕ) 11, (if u = 10 then (jacobiSym (10 : ℤ) 11 : ℂ) * 11 else 0) =
      (jacobiSym (10 : ℤ) 11 : ℂ) * 11 := by
    rw [Finset.sum_ite_eq', if_pos (by simp)]
  have hj10 : jacobiSym (10 : ℤ) 11 = -1 := by rw [jacobiSym_11_eval]; decide
  have hsum0 : ∑ u ∈ Finset.Ico (1 : ℕ) 11, (jacobiSym (u : ℤ) 11 : ℂ) = 0 := by
    rw [← Int.cast_sum, jacobiSym_11_sum_zero, Int.cast_zero]
  rw [hsplit, h10, hj10, hsum0]
  norm_num

private lemma G11_im_pos : 0 < G11.im := by
  dsimp only [G11]
  rw [Complex.im_sum]
  have hterm : ∀ a ∈ Finset.Ico (1 : ℕ) 11,
      ((jacobiSym (a : ℤ) 11 : ℂ) * Complex.exp (2 * ↑Real.pi * Complex.I * (a : ℂ) / 11)).im =
      (jacobiSym (a : ℤ) 11 : ℝ) * Real.sin (2 * Real.pi * (a : ℝ) / 11) := by
    intro a _
    rw [show (2 * ↑Real.pi * Complex.I * (a : ℂ) / 11 : ℂ) =
        ↑(2 * Real.pi * (a : ℝ) / 11) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_intCast, Complex.im_ofReal_mul, Complex.add_im, Complex.ofReal_im,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [Finset.sum_congr rfl hterm]
  have h110 : jacobiSym (1 : ℤ) 11 = 1 ∧ jacobiSym (2 : ℤ) 11 = -1 ∧ jacobiSym (3 : ℤ) 11 = 1 ∧
      jacobiSym (4 : ℤ) 11 = 1 ∧ jacobiSym (5 : ℤ) 11 = 1 ∧ jacobiSym (6 : ℤ) 11 = -1 ∧
      jacobiSym (7 : ℤ) 11 = -1 ∧ jacobiSym (8 : ℤ) 11 = -1 ∧ jacobiSym (9 : ℤ) 11 = 1 ∧
      jacobiSym (10 : ℤ) 11 = -1 := by
    simp only [jacobiSym_11_eval]; decide
  have hexpand : ∑ a ∈ Finset.Ico (1 : ℕ) 11, (jacobiSym (a : ℤ) 11 : ℝ) * Real.sin (2 * Real.pi * (a : ℝ) / 11) =
      2 * (Real.sin (2 * Real.pi / 11) + Real.sin (6 * Real.pi / 11) +
        Real.sin (8 * Real.pi / 11) + Real.sin (10 * Real.pi / 11) - Real.sin (4 * Real.pi / 11)) := by
    have hIco : Finset.Ico (1 : ℕ) 11 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10} := by decide
    rw [hIco]
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.sum_insert, Finset.sum_singleton,
      Nat.reduceEqDiff, or_self, not_false_eq_true]
    push_cast
    simp only [h110]
    have hs1 : Real.sin (2 * Real.pi * (10 : ℝ) / 11) = -Real.sin (2 * Real.pi / 11) := by
      rw [show 2 * Real.pi * (10 : ℝ) / 11 = 2 * Real.pi - 2 * Real.pi / 11 by ring,
        Real.sin_two_pi_sub]
    have hs2 : Real.sin (2 * Real.pi * (9 : ℝ) / 11) = -Real.sin (4 * Real.pi / 11) := by
      rw [show 2 * Real.pi * (9 : ℝ) / 11 = 2 * Real.pi - 4 * Real.pi / 11 by ring,
        Real.sin_two_pi_sub]
    have hs3 : Real.sin (2 * Real.pi * (8 : ℝ) / 11) = -Real.sin (6 * Real.pi / 11) := by
      rw [show 2 * Real.pi * (8 : ℝ) / 11 = 2 * Real.pi - 6 * Real.pi / 11 by ring,
        Real.sin_two_pi_sub]
    have hs4 : Real.sin (2 * Real.pi * (7 : ℝ) / 11) = -Real.sin (8 * Real.pi / 11) := by
      rw [show 2 * Real.pi * (7 : ℝ) / 11 = 2 * Real.pi - 8 * Real.pi / 11 by ring,
        Real.sin_two_pi_sub]
    have hs5 : Real.sin (2 * Real.pi * (6 : ℝ) / 11) = -Real.sin (10 * Real.pi / 11) := by
      rw [show 2 * Real.pi * (6 : ℝ) / 11 = 2 * Real.pi - 10 * Real.pi / 11 by ring,
        Real.sin_two_pi_sub]
    rw [hs1, hs2, hs3, hs4, hs5]
    ring_nf
  rw [hexpand]
  have hs_2 : 0 < Real.sin (2 * Real.pi / 11) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hs_8 : 0 < Real.sin (8 * Real.pi / 11) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hs_10 : 0 < Real.sin (10 * Real.pi / 11) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hs_6_4 : Real.sin (4 * Real.pi / 11) < Real.sin (6 * Real.pi / 11) := by
    rw [show 6 * Real.pi / 11 = Real.pi - 5 * Real.pi / 11 by ring, Real.sin_pi_sub]
    refine Real.strictMonoOn_sin ?_ ?_ (by linarith [Real.pi_pos])
    · exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    · exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  linarith

private lemma G11_eq : G11 = Complex.I * (Real.sqrt 11 : ℂ) := by
  have hG_re : G11 = Complex.I * (G11.im : ℂ) := by
    apply Complex.ext <;> simp [G11_re]
  have hsq : G11.im ^ 2 = 11 := by
    have h1 := congrArg Complex.re G11_sq
    rw [hG_re, pow_two] at h1
    simp [Complex.mul_re] at h1
    linarith
  have him : G11.im = Real.sqrt 11 := by
    rw [← Real.sqrt_sq G11_im_pos.le, hsq]
  rw [hG_re, him]

private lemma G11_ne_zero : G11 ≠ 0 := by
  rw [G11_eq]
  refine mul_ne_zero Complex.I_ne_zero ?_
  exact Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))

/-! #### `F_fun`, weight-`15/2` multiplier, and 5-piece `V_mat`-invariance of `B_TF₁₇` -/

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

private lemma j_B_pow4 (γ : CongruenceSubgroup.Gamma0 4) (τ : ℍ) :
    j_B γ τ ^ 4 = (((γ : SL(2, ℤ)) 1 0 : ℂ) * (τ : ℂ) + ((γ : SL(2, ℤ)) 1 1 : ℂ)) ^ 2 := by
  unfold j_B j_theta
  have hI4 : ((-Complex.I) ^ (phi4 γ).val) ^ 4 = 1 := by
    have h4 : (-Complex.I) ^ 4 = 1 := by
      calc (-Complex.I) ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
        _ = (-1) ^ 2 := by rw [Complex.I_sq]
        _ = 1 := by norm_num
    rw [← pow_mul, mul_comm, pow_mul, h4, one_pow]
  have heps4 : ((eps4 (j_theta_d γ))⁻¹) ^ 4 = 1 := by
    unfold eps4
    split_ifs <;> [norm_num; (rw [show (Complex.I : ℂ)⁻¹ = -Complex.I by simp]; calc (-Complex.I) ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [Complex.I_sq]
      _ = 1 := by norm_num)]
  have hjac4 : (jacobiSym (j_theta_c γ) (j_theta_d γ).toNat : ℂ) ^ 4 = 1 := by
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
    have hcop : c.natAbs.Coprime d.toNat := by
      rw [Nat.coprime_iff_gcd_eq_one]
      let g := Nat.gcd c.natAbs d.toNat
      have hg_c : (g : ℤ) ∣ c := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
      have hg_d : (g : ℤ) ∣ d := by
        have hdn : (d.toNat : ℤ) = d := Int.toNat_of_nonneg (j_theta_d_pos γ).le
        rw [← hdn]
        exact Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
      have hg1 : (g : ℤ) ∣ 1 := by
        rw [← hdet]
        exact dvd_sub (dvd_mul_of_dvd_right hg_d _) (dvd_mul_of_dvd_right hg_c _)
      have hg_le : g ≤ 1 := Int.natCast_dvd_natCast.mp (by simpa using hg1) |> Nat.le_of_dvd (by decide)
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ (Int.lt_toNat.mpr (j_theta_d_pos γ))
      omega
    rcases jacobiSym.eq_one_or_neg_one (a := c) (b := d.toNat) hcop with h | h
    · change jacobiSym c d.toNat = 1 at h; rw [h]; norm_num
    · change jacobiSym c d.toNat = -1 at h; rw [h]; norm_num
  have hcpow4 : (((j_theta_c γ : ℂ) * (τ : ℂ) + (j_theta_d γ : ℂ)) ^ (1 / 2 : ℂ)) ^ 4 =
      (((γ : SL(2, ℤ)) 1 0 : ℂ) * (τ : ℂ) + ((γ : SL(2, ℤ)) 1 1 : ℂ)) ^ 2 := by
    have hcd_eq : (j_theta_c γ : ℂ) * (τ : ℂ) + (j_theta_d γ : ℂ) =
        (j_theta_sign γ : ℂ) * (((γ : SL(2, ℤ)) 1 0 : ℂ) * (τ : ℂ) + ((γ : SL(2, ℤ)) 1 1 : ℂ)) := by
      unfold j_theta_c j_theta_d; push_cast; ring
    have hden0 : (j_theta_c γ : ℂ) * (τ : ℂ) + (j_theta_d γ : ℂ) ≠ 0 := by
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
    have hsq : (((j_theta_c γ : ℂ) * (τ : ℂ) + (j_theta_d γ : ℂ)) ^ (1 / 2 : ℂ)) ^ 2 =
        (j_theta_c γ : ℂ) * (τ : ℂ) + (j_theta_d γ : ℂ) := cpow_half_sq hden0
    have hs2 : (j_theta_sign γ : ℂ) ^ 2 = 1 := by
      unfold j_theta_sign; split_ifs <;> norm_num
    calc (((j_theta_c γ : ℂ) * (τ : ℂ) + (j_theta_d γ : ℂ)) ^ (1 / 2 : ℂ)) ^ 4
        = ((((j_theta_c γ : ℂ) * (τ : ℂ) + (j_theta_d γ : ℂ)) ^ (1 / 2 : ℂ)) ^ 2) ^ 2 := by ring
      _ = ((j_theta_c γ : ℂ) * (τ : ℂ) + (j_theta_d γ : ℂ)) ^ 2 := by rw [hsq]
      _ = ((j_theta_sign γ : ℂ) ^ 2) *
            (((γ : SL(2, ℤ)) 1 0 : ℂ) * (τ : ℂ) + ((γ : SL(2, ℤ)) 1 1 : ℂ)) ^ 2 := by
          rw [hcd_eq, mul_pow]
      _ = (((γ : SL(2, ℤ)) 1 0 : ℂ) * (τ : ℂ) + ((γ : SL(2, ℤ)) 1 1 : ℂ)) ^ 2 := by
          rw [hs2, one_mul]
  rw [mul_pow, mul_pow, mul_pow, hI4, heps4, hjac4, one_mul, one_mul, one_mul, hcpow4]

private lemma j_B_pow15_eq (γ : CongruenceSubgroup.Gamma0 4) (w : ℍ) :
    j_B γ w ^ 15 =
      (-Complex.I) ^ (15 * (phi4 γ).val) * eps4 (j_theta_d γ) *
        (jacobiSym (j_theta_c γ) (j_theta_d γ).toNat : ℂ) *
        (((j_theta_c γ : ℂ) * (w : ℂ) + (j_theta_d γ : ℂ)) ^ (1 / 2 : ℂ)) ^ 15 := by
  unfold j_B j_theta
  have heps15 : ((eps4 (j_theta_d γ))⁻¹) ^ 15 = eps4 (j_theta_d γ) := by
    unfold eps4
    split_ifs
    · norm_num
    · rw [show (Complex.I : ℂ)⁻¹ = -Complex.I by simp]
      calc (-Complex.I) ^ 15 = ((-Complex.I) ^ 4) ^ 3 * (-Complex.I) ^ 3 := by ring
        _ = (1 : ℂ) ^ 3 * Complex.I := by
            have h4 : (-Complex.I) ^ 4 = 1 := by
              calc (-Complex.I) ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
                _ = (-1) ^ 2 := by rw [Complex.I_sq]
                _ = 1 := by norm_num
            have h3 : (-Complex.I) ^ 3 = Complex.I := by
              calc (-Complex.I) ^ 3 = -(Complex.I ^ 2 * Complex.I) := by ring
                _ = -((-1) * Complex.I) := by rw [Complex.I_sq]
                _ = Complex.I := by ring
            rw [h4, h3]
        _ = Complex.I := by ring
  have hjac15 : (jacobiSym (j_theta_c γ) (j_theta_d γ).toNat : ℂ) ^ 15 =
      (jacobiSym (j_theta_c γ) (j_theta_d γ).toNat : ℂ) := by
    have hne := jacobiSym_gamma_ne_zero γ
    have hsq : jacobiSym (j_theta_c γ) (j_theta_d γ).toNat ^ 2 = 1 := by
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
      have hcop : c.natAbs.Coprime d.toNat := by
        rw [Nat.coprime_iff_gcd_eq_one]
        let g := Nat.gcd c.natAbs d.toNat
        have hg_c : (g : ℤ) ∣ c := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
        have hg_d : (g : ℤ) ∣ d := by
          have hdn : (d.toNat : ℤ) = d := Int.toNat_of_nonneg (j_theta_d_pos γ).le
          rw [← hdn]; exact Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
        have hg1 : (g : ℤ) ∣ 1 := by
          rw [← hdet]; exact dvd_sub (dvd_mul_of_dvd_right hg_d _) (dvd_mul_of_dvd_right hg_c _)
        have hg_le : g ≤ 1 := Int.natCast_dvd_natCast.mp (by simpa using hg1) |> Nat.le_of_dvd (by decide)
        have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ (Int.lt_toNat.mpr (j_theta_d_pos γ))
        omega
      rcases jacobiSym.eq_one_or_neg_one hcop with h | h
      · change jacobiSym c d.toNat = 1 at h; rw [h]; norm_num
      · change jacobiSym c d.toNat = -1 at h; rw [h]; norm_num
    have h1 : ((jacobiSym (j_theta_c γ) (j_theta_d γ).toNat : ℂ) ^ 2) = 1 := by exact_mod_cast hsq
    calc (jacobiSym (j_theta_c γ) (j_theta_d γ).toNat : ℂ) ^ 15
        = ((jacobiSym (j_theta_c γ) (j_theta_d γ).toNat : ℂ) ^ 2) ^ 7 *
            (jacobiSym (j_theta_c γ) (j_theta_d γ).toNat : ℂ) := by ring
      _ = (jacobiSym (j_theta_c γ) (j_theta_d γ).toNat : ℂ) := by rw [h1]; ring
  rw [mul_pow, mul_pow, mul_pow, ← pow_mul, mul_comm (phi4 γ).val 15, heps15, hjac15]
  ring

private def F_fun (τ : ℍ) : ℂ :=
  B_fun τ ^ 7 * (-4 * A_fun τ ^ 8 + 4 * A_fun τ ^ 4 * B_fun τ ^ 4 + B_fun τ ^ 8)

private lemma F_fun_T (τ : ℍ) : F_fun (ModularGroup.T • τ) = F_fun τ := by
  simp only [F_fun, A_fun_T, B_fun_T]

private lemma F_fun_add_nat (τ : ℍ) (n : ℕ) :
    F_fun ⟨(τ : ℂ) + (n : ℂ), by simp [τ.im_pos]⟩ = F_fun τ := by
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
    rw [hstep, F_fun_T]
    exact ih

private lemma mdiff_F_fun : MDiff F_fun := by
  intro τ
  have hB := (mdiff_B_fun τ)
  have hA := (mdiff_A_fun τ)
  refine (hB.pow 7).mul ?_
  exact (((mdifferentiableAt_const.mul (hA.pow 8)).add
    ((mdifferentiableAt_const.mul (hA.pow 4)).mul (hB.pow 4))).add (hB.pow 8))

private lemma F_fun_Gamma0_4 (γ : CongruenceSubgroup.Gamma0 4) (τ : ℍ) :
    F_fun ((γ : SL(2, ℤ)) • τ) = j_B γ τ ^ 15 * F_fun τ := by
  unfold F_fun
  have hB1 : B_fun ((γ : SL(2, ℤ)) • τ) = j_B γ τ * B_fun τ := B_fun_Gamma0_4 γ τ
  have hA8 : A_fun ((γ : SL(2, ℤ)) • τ) ^ 8 = (j_B γ τ ^ 8) * A_fun τ ^ 8 := by
    calc A_fun ((γ : SL(2, ℤ)) • τ) ^ 8
        = (A_fun ((γ : SL(2, ℤ)) • τ) ^ 4) ^ 2 := by ring
      _ = ((((γ : SL(2, ℤ)) 1 0 : ℂ) * (τ : ℂ) + ((γ : SL(2, ℤ)) 1 1 : ℂ)) ^ 2 * A_fun τ ^ 4) ^ 2 := by
          rw [A_fun_pow4_Gamma0_4 γ τ]
      _ = (j_B γ τ ^ 4 * A_fun τ ^ 4) ^ 2 := by rw [← j_B_pow4 γ τ]
      _ = (j_B γ τ ^ 8) * A_fun τ ^ 8 := by ring
  have hA4 : A_fun ((γ : SL(2, ℤ)) • τ) ^ 4 = j_B γ τ ^ 4 * A_fun τ ^ 4 := by
    rw [A_fun_pow4_Gamma0_4 γ τ, ← j_B_pow4 γ τ]
  rw [hB1, hA8, hA4]
  ring

private def mat121Shift (b : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, b; 0, 121]
private def mat11Shift (a : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![11, a; 0, 11]
private def mat121Mul : Matrix (Fin 2) (Fin 2) ℤ := !![121, 0; 0, 1]

private lemma det_mat121Shift (b : ℤ) : 0 < (mat121Shift b).det := by
  rw [Matrix.det_fin_two]; simp [mat121Shift]
private lemma det_mat11Shift (a : ℤ) : 0 < (mat11Shift a).det := by
  rw [Matrix.det_fin_two]; simp [mat11Shift]
private lemma det_mat121Mul : 0 < mat121Mul.det := by decide

private lemma mat121Shift_00 (b : ℤ) : 0 < (mat121Shift b) 0 0 := by simp [mat121Shift]
private lemma mat121Shift_11 (b : ℤ) : 0 < (mat121Shift b) 1 1 := by simp [mat121Shift]
private lemma mat121Shift_10 (b : ℤ) : (mat121Shift b) 1 0 = 0 := by simp [mat121Shift]

private lemma mat11Shift_00 (a : ℤ) : 0 < (mat11Shift a) 0 0 := by simp [mat11Shift]
private lemma mat11Shift_11 (a : ℤ) : 0 < (mat11Shift a) 1 1 := by simp [mat11Shift]
private lemma mat11Shift_10 (a : ℤ) : (mat11Shift a) 1 0 = 0 := by simp [mat11Shift]

private lemma matAct_mat121Shift_coe (b : ℤ) (τ : ℍ) :
    (matAct (mat121Shift b) (det_mat121Shift b) τ : ℂ) = ((τ : ℂ) + (b : ℂ)) / 121 := by
  simp [matAct, mat121Shift]

private lemma matAct_mat11Shift_coe (a : ℤ) (τ : ℍ) :
    (matAct (mat11Shift a) (det_mat11Shift a) τ : ℂ) = (τ : ℂ) + (a : ℂ) / 11 := by
  simp [matAct, mat11Shift]
  ring

private lemma matAct_mat121Mul_coe (τ : ℍ) :
    (matAct mat121Mul det_mat121Mul τ : ℂ) = 121 * (τ : ℂ) := by
  simp [matAct, mat121Mul]

private def TF_fun (τ : ℍ) : ℂ :=
  (1 / 121 : ℂ) * ∑ b : Fin 121, F_fun (matAct (mat121Shift b.val) (det_mat121Shift b.val) τ) +
    (-((11 : ℂ) ^ 6) / G11) * ∑ a ∈ Finset.Ico (1 : ℕ) 11,
      (jacobiSym (a : ℤ) 11 : ℂ) * F_fun (matAct (mat11Shift a) (det_mat11Shift a) τ) +
    (11 : ℂ) ^ 13 * F_fun (matAct mat121Mul det_mat121Mul τ)

private def B_TF17_fun (τ : ℍ) : ℂ := B_fun τ * TF_fun τ

private lemma B_TF17_fun_T (τ : ℍ) :
    B_TF17_fun (ModularGroup.T • τ) = B_TF17_fun τ := by
  unfold B_TF17_fun TF_fun
  rw [B_fun_T]
  have h121_T : F_fun (matAct mat121Mul det_mat121Mul (ModularGroup.T • τ)) =
      F_fun (matAct mat121Mul det_mat121Mul τ) := by
    have heq : matAct mat121Mul det_mat121Mul (ModularGroup.T • τ) =
        ⟨(matAct mat121Mul det_mat121Mul τ : ℂ) + ((121 : ℕ) : ℂ),
          by simp [(matAct mat121Mul det_mat121Mul τ).im_pos]⟩ := by
      ext
      simp only [matAct_mat121Mul_coe, modular_T_smul, UpperHalfPlane.coe_vadd, ofReal_one]
      norm_num; ring
    rw [heq, F_fun_add_nat]
  have h11_T : ∀ a ∈ Finset.Ico (1 : ℕ) 11,
      F_fun (matAct (mat11Shift a) (det_mat11Shift a) (ModularGroup.T • τ)) =
        F_fun (matAct (mat11Shift a) (det_mat11Shift a) τ) := by
    intro a _
    have heq : matAct (mat11Shift a) (det_mat11Shift a) (ModularGroup.T • τ) =
        ModularGroup.T • matAct (mat11Shift a) (det_mat11Shift a) τ := by
      ext
      simp only [matAct_mat11Shift_coe, modular_T_smul, UpperHalfPlane.coe_vadd, ofReal_one]
      ring
    rw [heq, F_fun_T]
  have hsum_T : ∑ b : Fin 121, F_fun (matAct (mat121Shift b.val) (det_mat121Shift b.val) (ModularGroup.T • τ)) =
      ∑ b : Fin 121, F_fun (matAct (mat121Shift b.val) (det_mat121Shift b.val) τ) := by
    let f : Fin 121 → Fin 121 := fun b => ⟨(b.val + 1) % 121, Nat.mod_lt _ (by decide)⟩
    have hf_bij : Function.Bijective f := by
      refine ⟨fun b₁ b₂ h => ?_, fun b => ?_⟩
      · have hv := congrArg Fin.val h; dsimp [f] at hv; ext; omega
      · refine ⟨⟨(b.val + 120) % 121, Nat.mod_lt _ (by decide)⟩, ?_⟩
        ext; dsimp [f]; omega
    refine Fintype.sum_equiv (Equiv.ofBijective f hf_bij) _ _ fun b => ?_
    change F_fun (matAct (mat121Shift b.val) (det_mat121Shift b.val) (ModularGroup.T • τ)) =
      F_fun (matAct (mat121Shift (f b).val) (det_mat121Shift (f b).val) τ)
    by_cases hb120 : b.val = 120
    · have hf0 : f b = 0 := by ext; dsimp [f]; omega
      have hact : matAct (mat121Shift b.val) (det_mat121Shift b.val) (ModularGroup.T • τ) =
          ModularGroup.T • matAct (mat121Shift (f b).val) (det_mat121Shift (f b).val) τ := by
        ext
        rw [matAct_mat121Shift_coe, modular_T_smul, UpperHalfPlane.coe_vadd, ofReal_one,
          modular_T_smul, UpperHalfPlane.coe_vadd, ofReal_one, matAct_mat121Shift_coe, hb120, hf0]
        norm_num; ring
      rw [hact, F_fun_T]
    · have hfs : (f b).val = b.val + 1 := by dsimp [f]; omega
      have hact : matAct (mat121Shift b.val) (det_mat121Shift b.val) (ModularGroup.T • τ) =
          matAct (mat121Shift (f b).val) (det_mat121Shift (f b).val) τ := by
        ext
        rw [matAct_mat121Shift_coe, modular_T_smul, UpperHalfPlane.coe_vadd, ofReal_one,
          matAct_mat121Shift_coe, hfs]
        push_cast; ring
      rw [hact]
  have h11_sum : ∑ a ∈ Finset.Ico (1 : ℕ) 11, (jacobiSym (a : ℤ) 11 : ℂ) *
        F_fun (matAct (mat11Shift a) (det_mat11Shift a) (ModularGroup.T • τ)) =
      ∑ a ∈ Finset.Ico (1 : ℕ) 11, (jacobiSym (a : ℤ) 11 : ℂ) *
        F_fun (matAct (mat11Shift a) (det_mat11Shift a) τ) :=
    Finset.sum_congr rfl fun a ha => by rw [h11_T a ha]
  rw [h121_T, hsum_T, h11_sum]

private lemma jacobiSym_44_eq {k : ℕ} (hk_odd : Odd k) (hk11 : ¬ 11 ∣ k) :
    jacobiSym (44 : ℤ) k = (if k % 4 = 1 then 1 else -1) * jacobiSym (k : ℤ) 11 := by
  rw [show (44 : ℤ) = (2 : ℤ) ^ 2 * ((11 : ℕ) : ℤ) by ring, jacobiSym.mul_left, jacobiSym.pow_left]
  have h2sq : jacobiSym (2 : ℤ) k ^ 2 = 1 := by
    rw [jacobiSym.at_two hk_odd]
    have hm : k % 8 = 1 ∨ k % 8 = 3 ∨ k % 8 = 5 ∨ k % 8 = 7 := by rcases hk_odd with ⟨m, rfl⟩; omega
    have hz : (k : ZMod 8) = 1 ∨ (k : ZMod 8) = 3 ∨ (k : ZMod 8) = 5 ∨ (k : ZMod 8) = 7 := by
      rcases hm with h | h | h | h
      · left; exact natCast_zmod_eq_of_mod h
      · right; left; exact natCast_zmod_eq_of_mod h
      · right; right; left; exact natCast_zmod_eq_of_mod h
      · right; right; right; exact natCast_zmod_eq_of_mod h
    rcases hz with h | h | h | h <;> rw [h] <;> decide
  rw [h2sq, one_mul, jacobiSym.quadratic_reciprocity (by decide : Odd 11) hk_odd]
  have hm4 : k % 4 = 1 ∨ k % 4 = 3 := by rcases hk_odd with ⟨m, rfl⟩; omega
  rcases hm4 with h | h
  · have hev : (-1 : ℤ) ^ (11 / 2 * (k / 2)) = 1 := by
      rw [show 11 / 2 * (k / 2) = 2 * (5 * (k / 4)) by omega, pow_mul]; norm_num
    rw [if_pos h, hev, one_mul]
  · have hne : k % 4 ≠ 1 := by omega
    have hodd : (-1 : ℤ) ^ (11 / 2 * (k / 2)) = -1 := by
      rw [show 11 / 2 * (k / 2) = 2 * (5 * (k / 4) + 2) + 1 by omega, pow_add, pow_mul]; norm_num
    rw [if_neg hne, hodd]

private lemma jacobiSym_neg44_eq {k : ℕ} (hk_odd : Odd k) (hk11 : ¬ 11 ∣ k) :
    jacobiSym (-44 : ℤ) k = jacobiSym (k : ℤ) 11 := by
  rw [show (-44 : ℤ) = (-1 : ℤ) * 44 by ring, jacobiSym.mul_left, jacobiSym_44_eq hk_odd hk11,
    jacobiSym.at_neg_one hk_odd]
  have hm4 : k % 4 = 1 ∨ k % 4 = 3 := by rcases hk_odd with ⟨m, rfl⟩; omega
  rcases hm4 with h | h
  · have hz := natCast_zmod_eq_of_mod h
    have hchi : ZMod.χ₄ (k : ZMod 4) = 1 := by rw [hz]; decide
    rw [if_pos h, hchi]; ring
  · have hne : k % 4 ≠ 1 := by omega
    have hz := natCast_zmod_eq_of_mod h
    have hchi : ZMod.χ₄ (k : ZMod 4) = -1 := by rw [hz]; decide
    rw [if_neg hne, hchi]; ring

private lemma neg_I_pow15 : (-Complex.I) ^ 15 = Complex.I := by
  calc (-Complex.I) ^ 15 = ((-Complex.I) ^ 4) ^ 3 * (-Complex.I) ^ 3 := by ring
    _ = Complex.I := by
      have h4 : (-Complex.I) ^ 4 = 1 := by
        calc (-Complex.I) ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
          _ = (-1) ^ 2 := by rw [Complex.I_sq]
          _ = 1 := by norm_num
      have h3 : (-Complex.I) ^ 3 = Complex.I := by
        calc (-Complex.I) ^ 3 = -(Complex.I ^ 2 * Complex.I) := by ring
          _ = -((-1) * Complex.I) := by rw [Complex.I_sq]
          _ = Complex.I := by ring
      rw [h4, h3]; ring

private lemma neg_I_pow15_phi1 : (-Complex.I) ^ (15 * (1 : ZMod 4).val) = Complex.I := by
  have hv : (1 : ZMod 4).val = 1 := rfl
  rw [hv, mul_one]
  exact neg_I_pow15

private lemma TF_fun_V_P2 (τ : ℍ) :
    (1 / 121 : ℂ) * F_fun (matAct (mat121Shift 30) (det_mat121Shift 30) (V_mat • τ)) =
      (Complex.I * ((4 * (τ : ℂ) + 1) ^ (1 / 2 : ℂ)) ^ 15) *
        ((11 : ℂ) ^ 13 * F_fun (matAct mat121Mul det_mat121Mul τ)) := by
  have h4pos : 0 < (4 * (τ : ℂ) + 1).im := by simp; linarith [τ.im_pos]
  let M2 : Matrix (Fin 2) (Fin 2) ℤ := !![1, 30; 4, 121]
  have hM2det : M2.det = 1 := by decide
  have hM2mem : (⟨M2, hM2det⟩ : SL(2, ℤ)) ∈ CongruenceSubgroup.Gamma0 4 := by
    change (((M2 1 0 : ℤ) : ZMod 4)) = 0; decide
  let γ2 : CongruenceSubgroup.Gamma0 4 := ⟨⟨M2, hM2det⟩, hM2mem⟩
  have hγ2_coe : ((γ2 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = M2 := rfl
  have hmat : mat121Shift 30 * (V_mat : Matrix (Fin 2) (Fin 2) ℤ) =
      ((γ2 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * mat121Mul := by
    rw [hγ2_coe]; ext i j; fin_cases i <;> fin_cases j <;> decide
  have hact : matAct (mat121Shift 30) (det_mat121Shift 30) (V_mat • τ) =
      (γ2 : SL(2, ℤ)) • matAct mat121Mul det_mat121Mul τ := by
    rw [← matAct_SL2Z V_mat τ, ← matAct_mul _ _ (det_mat121Shift 30) (by rw [V_mat.det_coe]; norm_num),
      ← matAct_SL2Z (γ2 : SL(2, ℤ)),
      ← matAct_mul _ _ (by rw [(γ2 : SL(2, ℤ)).det_coe]; norm_num) det_mat121Mul]
    ext; simp only [matAct, hmat]
  have hsg : j_theta_sign γ2 = 1 := if_pos (by decide : (0 : ℤ) < M2 1 1)
  have hcg : j_theta_c γ2 = 4 := by unfold j_theta_c; rw [hsg, hγ2_coe]; decide
  have hdg : j_theta_d γ2 = 121 := by unfold j_theta_d; rw [hsg, hγ2_coe]; decide
  have hphi : phi4 γ2 = 1 := by unfold phi4; rw [hγ2_coe]; decide
  have heps : eps4 121 = 1 := by unfold eps4; norm_num
  have hjac : jacobiSym (4 : ℤ) 121 = 1 := by
    rw [show (4 : ℤ) = (2 : ℤ) ^ 2 by ring, jacobiSym.pow_left]
    have hsq : jacobiSym (2 : ℤ) 121 = 1 ∨ jacobiSym (2 : ℤ) 121 = -1 := by
      rw [jacobiSym.at_two (by decide : Odd 121)]; decide
    rcases hsq with h | h <;> rw [h] <;> norm_num
  have harg : (4 : ℂ) * (matAct mat121Mul det_mat121Mul τ : ℂ) + 121 =
      ((121 : ℝ) : ℂ) * (4 * (τ : ℂ) + 1) := by
    rw [matAct_mat121Mul_coe]; norm_num; ring
  have hcp : (((4 : ℂ) * (matAct mat121Mul det_mat121Mul τ : ℂ) + 121) ^ (1 / 2 : ℂ)) ^ 15 =
      ((11 : ℂ) ^ 15) * ((4 * (τ : ℂ) + 1) ^ (1 / 2 : ℂ)) ^ 15 := by
    rw [harg, mul_pos_real_cpow_half (by norm_num) h4pos,
      show Real.sqrt 121 = 11 by rw [show (121 : ℝ) = 11 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      mul_pow]
    push_cast; ring
  rw [hact, F_fun_Gamma0_4 γ2 _, j_B_pow15_eq, hphi, hcg, hdg, heps,
    show (121 : ℤ).toNat = 121 from rfl, hjac, neg_I_pow15_phi1]
  push_cast
  rw [hcp]
  ring

private lemma TF_fun_V_P3 (τ : ℍ) :
    (11 : ℂ) ^ 13 * F_fun (matAct mat121Mul det_mat121Mul (V_mat • τ)) =
      (Complex.I * ((4 * (τ : ℂ) + 1) ^ (1 / 2 : ℂ)) ^ 15) *
        ((1 / 121 : ℂ) * F_fun (matAct (mat121Shift 91) (det_mat121Shift 91) τ)) := by
  have h4pos : 0 < (4 * (τ : ℂ) + 1).im := by simp; linarith [τ.im_pos]
  let M3 : Matrix (Fin 2) (Fin 2) ℤ := !![121, -91; 4, -3]
  have hM3det : M3.det = 1 := by decide
  have hM3mem : (⟨M3, hM3det⟩ : SL(2, ℤ)) ∈ CongruenceSubgroup.Gamma0 4 := by
    change (((M3 1 0 : ℤ) : ZMod 4)) = 0; decide
  let γ3 : CongruenceSubgroup.Gamma0 4 := ⟨⟨M3, hM3det⟩, hM3mem⟩
  have hγ3_coe : ((γ3 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = M3 := rfl
  have hmat : mat121Mul * (V_mat : Matrix (Fin 2) (Fin 2) ℤ) =
      ((γ3 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * mat121Shift 91 := by
    rw [hγ3_coe]; ext i j; fin_cases i <;> fin_cases j <;> decide
  have hact : matAct mat121Mul det_mat121Mul (V_mat • τ) =
      (γ3 : SL(2, ℤ)) • matAct (mat121Shift 91) (det_mat121Shift 91) τ := by
    rw [← matAct_SL2Z V_mat τ, ← matAct_mul _ _ det_mat121Mul (by rw [V_mat.det_coe]; norm_num),
      ← matAct_SL2Z (γ3 : SL(2, ℤ)),
      ← matAct_mul _ _ (by rw [(γ3 : SL(2, ℤ)).det_coe]; norm_num) (det_mat121Shift 91)]
    ext; simp only [matAct, hmat]
  have hsg : j_theta_sign γ3 = -1 := if_neg (by decide : ¬ (0 : ℤ) < M3 1 1)
  have hcg : j_theta_c γ3 = -4 := by unfold j_theta_c; rw [hsg, hγ3_coe]; decide
  have hdg : j_theta_d γ3 = 3 := by unfold j_theta_d; rw [hsg, hγ3_coe]; decide
  have hphi : phi4 γ3 = 1 := by unfold phi4; rw [hγ3_coe]; decide
  have heps : eps4 3 = Complex.I := by unfold eps4; norm_num
  have hjac : jacobiSym (-4 : ℤ) 3 = -1 := by
    rw [show (-4 : ℤ) = (-1 : ℤ) * 2 ^ 2 by ring, jacobiSym.mul_left, jacobiSym.pow_left,
      jacobiSym.at_neg_one (by decide : Odd 3), jacobiSym.at_two (by decide : Odd 3)]
    decide
  have harg : ((-4 : ℤ) : ℂ) * (matAct (mat121Shift 91) (det_mat121Shift 91) τ : ℂ) + ((3 : ℤ) : ℂ) =
      -(((1 / 121 : ℝ) : ℂ) * (4 * (τ : ℂ) + 1)) := by
    rw [matAct_mat121Shift_coe]; norm_num; ring
  have h121_im : 0 < (((1 / 121 : ℝ) : ℂ) * (4 * (τ : ℂ) + 1)).im := by
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact mul_pos (by norm_num) h4pos
  have hcp : ((((-4 : ℤ) : ℂ) * (matAct (mat121Shift 91) (det_mat121Shift 91) τ : ℂ) + ((3 : ℤ) : ℂ)) ^
        (1 / 2 : ℂ)) ^ 15 =
      Complex.I * ((1 / 11 : ℂ) ^ 15) * ((4 * (τ : ℂ) + 1) ^ (1 / 2 : ℂ)) ^ 15 := by
    rw [harg, neg_cpow_half_eq_neg_I_mul_of_im_pos h121_im,
      mul_pos_real_cpow_half (by norm_num) h4pos,
      show Real.sqrt (1 / 121) = 1 / 11 by rw [show (1 / 121 : ℝ) = (1 / 11) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      mul_pow, mul_pow, neg_I_pow15]
    push_cast; ring
  rw [hact, F_fun_Gamma0_4 γ3 (matAct (mat121Shift 91) (det_mat121Shift 91) τ), j_B_pow15_eq,
    hphi, hcg, hdg, heps, show (3 : ℤ).toNat = 3 from rfl, hjac, neg_I_pow15_phi1]
  push_cast at hcp ⊢
  rw [hcp]
  have hI2 : Complex.I * Complex.I = -1 := by rw [← pow_two, Complex.I_sq]
  rw [show (11 : ℂ) ^ 13 * (Complex.I * Complex.I * -1 *
        (Complex.I * (1 / 11 : ℂ) ^ 15 * ((4 * (τ : ℂ) + 1) ^ (1 / 2 : ℂ)) ^ 15) *
        F_fun (matAct (mat121Shift 91) (det_mat121Shift 91) τ)) =
      (Complex.I * Complex.I) * -1 * Complex.I *
        ((11 : ℂ) ^ 13 * (1 / 11 : ℂ) ^ 15) * ((4 * (τ : ℂ) + 1) ^ (1 / 2 : ℂ)) ^ 15 *
        F_fun (matAct (mat121Shift 91) (det_mat121Shift 91) τ) by ring, hI2]
  norm_num; ring

private lemma TF_fun_V_P1_term (b b' : Fin 121) (_hb11 : (4 * b.val + 1) % 11 ≠ 0)
    (hb'11 : (1 - 4 * (b'.val : ℤ)) % 11 ≠ 0) (hb0' : b = 0 → b' = 0)
    (hbne0' : b ≠ 0 → b' ≠ 0) (m : ℤ)
    (hm_eq : 121 * m = (4 * (b.val : ℤ) + 1) * (b'.val : ℤ) - (b.val : ℤ)) (τ : ℍ) :
    (1 / 121 : ℂ) * F_fun (matAct (mat121Shift b.val) (det_mat121Shift b.val) (V_mat • τ)) =
      (Complex.I * ((4 * (τ : ℂ) + 1) ^ (1 / 2 : ℂ)) ^ 15) *
        ((1 / 121 : ℂ) * F_fun (matAct (mat121Shift b'.val) (det_mat121Shift b'.val) τ)) := by
  have h4pos : 0 < (4 * (τ : ℂ) + 1).im := by simp; linarith [τ.im_pos]
  let Mb : Matrix (Fin 2) (Fin 2) ℤ := !![4 * (b.val : ℤ) + 1, -m; 484, 1 - 4 * (b'.val : ℤ)]
  have hMbdet : Mb.det = 1 := by
    rw [Matrix.det_fin_two]
    simp only [Mb, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  have hMbmem : (⟨Mb, hMbdet⟩ : SL(2, ℤ)) ∈ CongruenceSubgroup.Gamma0 4 := by
    change (((484 : ℤ) : ZMod 4)) = 0; decide
  let γb : CongruenceSubgroup.Gamma0 4 := ⟨⟨Mb, hMbdet⟩, hMbmem⟩
  have hγb_coe : ((γb : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = Mb := rfl
  have hmat : mat121Shift b.val * (V_mat : Matrix (Fin 2) (Fin 2) ℤ) =
      ((γb : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * mat121Shift b'.val := by
    rw [hγb_coe]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [mat121Shift, V_mat, Mb, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
  have hact : matAct (mat121Shift b.val) (det_mat121Shift b.val) (V_mat • τ) =
      (γb : SL(2, ℤ)) • matAct (mat121Shift b'.val) (det_mat121Shift b'.val) τ := by
    rw [← matAct_SL2Z V_mat τ, ← matAct_mul _ _ (det_mat121Shift b.val) (by rw [V_mat.det_coe]; norm_num),
      ← matAct_SL2Z (γb : SL(2, ℤ)),
      ← matAct_mul _ _ (by rw [(γb : SL(2, ℤ)).det_coe]; norm_num) (det_mat121Shift b'.val)]
    ext; simp only [matAct, hmat]
  have hphi : phi4 γb = 1 := by
    unfold phi4
    rw [hγb_coe]
    change ((((484 / 4 : ℤ) * (1 - 4 * (b'.val : ℤ)) : ℤ)) : ZMod 4) = 1
    rw [show (484 / 4 : ℤ) = 121 by decide]
    push_cast
    rw [show (121 : ZMod 4) = 1 by decide, show (4 : ZMod 4) = 0 by decide]
    simp
  have hjB15 : j_B γb (matAct (mat121Shift b'.val) (det_mat121Shift b'.val) τ) ^ 15 =
      Complex.I * ((4 * (τ : ℂ) + 1) ^ (1 / 2 : ℂ)) ^ 15 := by
    rw [j_B_pow15_eq, hphi, neg_I_pow15_phi1]
    by_cases hb0 : b = 0
    · have hb'0 : b' = 0 := hb0' hb0
      have hsg : j_theta_sign γb = 1 := by
        unfold j_theta_sign; rw [hγb_coe]; simp [Mb, hb'0]
      have hcg : j_theta_c γb = 484 := by
        unfold j_theta_c; rw [hsg, hγb_coe]; simp [Mb]
      have hdg : j_theta_d γb = 1 := by
        unfold j_theta_d; rw [hsg, hγb_coe]; simp [Mb, hb'0]
      have heps : eps4 1 = 1 := eps4_one
      have hjac : jacobiSym (484 : ℤ) 1 = 1 := jacobiSym.one_right _
      have harg : (484 : ℂ) * (matAct (mat121Shift b'.val) (det_mat121Shift b'.val) τ : ℂ) + 1 =
          4 * (τ : ℂ) + 1 := by
        rw [matAct_mat121Shift_coe, hb'0]; simp; ring
      rw [hcg, hdg, heps, show (1 : ℤ).toNat = 1 from rfl, hjac]
      push_cast
      rw [harg]
      ring
    · have hb'ne0 : b' ≠ 0 := hbne0' hb0
      have hb'pos : 0 < b'.val := Nat.pos_of_ne_zero (fun h => hb'ne0 (Fin.ext h))
      have hdl0 : Mb 1 1 < 0 := by dsimp [Mb]; omega
      have hsg : j_theta_sign γb = -1 := by
        unfold j_theta_sign; rw [hγb_coe]; exact if_neg (not_lt.mpr hdl0.le)
      have hcg : j_theta_c γb = -484 := by
        unfold j_theta_c; rw [hsg, hγb_coe]; simp [Mb]
      have hdg : j_theta_d γb = 4 * (b'.val : ℤ) - 1 := by
        unfold j_theta_d; rw [hsg, hγb_coe]; simp [Mb]
      have heps : eps4 (4 * (b'.val : ℤ) - 1) = Complex.I := by
        unfold eps4
        rw [if_neg (by omega : (4 * (b'.val : ℤ) - 1) % 4 ≠ 1)]
      have hjac : jacobiSym (-484 : ℤ) (4 * (b'.val : ℤ) - 1).toNat = -1 := by
        let ds : ℕ := (4 * (b'.val : ℤ) - 1).toNat
        have hds_eq : (ds : ℤ) = 4 * (b'.val : ℤ) - 1 := Int.toNat_of_nonneg (by omega)
        have hds_odd : Odd ds := ⟨2 * b'.val - 1, by omega⟩
        have hds_11 : ¬ 11 ∣ ds := by
          intro hdvd
          have hdvd_z : (11 : ℤ) ∣ 4 * (b'.val : ℤ) - 1 := hds_eq ▸ Int.natCast_dvd.mpr hdvd
          have hbad : (1 - 4 * (b'.val : ℤ)) % 11 = 0 := by
            rw [show 1 - 4 * (b'.val : ℤ) = -(4 * (b'.val : ℤ) - 1) by ring]
            exact Int.emod_eq_zero_of_dvd (dvd_neg.mpr hdvd_z)
          exact hb'11 hbad
        have h22_cop : Nat.Coprime 22 ds := by
          rw [show 22 = 2 * 11 by decide]
          refine Nat.Coprime.mul_left ?_ ?_
          · exact Nat.coprime_two_left.mpr hds_odd
          · exact (by decide : Nat.Prime 11).coprime_iff_not_dvd.mpr hds_11
        have h22_sq : jacobiSym (22 : ℤ) ds ^ 2 = 1 := by
          rcases jacobiSym.eq_one_or_neg_one (a := (22 : ℤ)) (b := ds)
            (by simpa using h22_cop : (22 : ℤ).natAbs.Coprime ds) with h | h <;> rw [h] <;> norm_num
        have hneg1 : jacobiSym (-1 : ℤ) ds = -1 := by
          rw [jacobiSym.at_neg_one hds_odd]
          have hz : (ds : ZMod 4) = 3 := natCast_zmod_eq_of_mod (by omega : ds % 4 = 3)
          rw [hz]; decide
        rw [show (-484 : ℤ) = (-1 : ℤ) * (22 : ℤ) ^ 2 by ring, jacobiSym.mul_left,
          jacobiSym.pow_left, hneg1, h22_sq]
        norm_num
      have harg : (-484 : ℂ) * (matAct (mat121Shift b'.val) (det_mat121Shift b'.val) τ : ℂ) +
          (4 * (b'.val : ℂ) - 1) = -(4 * (τ : ℂ) + 1) := by
        rw [matAct_mat121Shift_coe]; push_cast; ring
      rw [hcg, hdg, heps, hjac]
      push_cast
      rw [harg, neg_cpow_half_eq_neg_I_mul_of_im_pos h4pos, mul_pow, neg_I_pow15]
      have hI2 : Complex.I * Complex.I = -1 := by rw [← pow_two, Complex.I_sq]
      rw [show Complex.I * Complex.I * -1 * (Complex.I * ((4 * (τ : ℂ) + 1) ^ (1 / 2 : ℂ)) ^ 15) =
          -(Complex.I * Complex.I) * (Complex.I * ((4 * (τ : ℂ) + 1) ^ (1 / 2 : ℂ)) ^ 15) by ring, hI2]
      ring
  rw [hact, F_fun_Gamma0_4 γb (matAct (mat121Shift b'.val) (det_mat121Shift b'.val) τ), hjB15]
  ring

private lemma TF_fun_V_P1 (τ : ℍ) :
    (1 / 121 : ℂ) * ∑ b ∈ Finset.univ.filter (fun b : Fin 121 => (4 * b.val + 1) % 11 ≠ 0),
        F_fun (matAct (mat121Shift b.val) (det_mat121Shift b.val) (V_mat • τ)) =
      (Complex.I * ((4 * (τ : ℂ) + 1) ^ (1 / 2 : ℂ)) ^ 15) * ((1 / 121 : ℂ) *
        ∑ b' ∈ Finset.univ.filter (fun b' : Fin 121 => (1 - 4 * (b'.val : ℤ)) % 11 ≠ 0),
          F_fun (matAct (mat121Shift b'.val) (det_mat121Shift b'.val) τ)) := by
  have bp121_ne0 : ∀ b : Fin 121, b ≠ 0 → (4 * b.val + 1) % 11 ≠ 0 → bp121 b ≠ 0 := by decide
  have bp121_0 : bp121 0 = 0 := by decide
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_bij (fun b _ => bp121 b) ?_ ?_ ?_ ?_
  · intro b hb
    rw [Finset.mem_filter] at hb ⊢
    exact ⟨Finset.mem_univ _, bp121_mod11_ne b hb.2⟩
  · intro b₁ hb₁ b₂ hb₂ heq
    rw [Finset.mem_filter] at hb₁ hb₂
    exact bp121_inj b₁ b₂ hb₁.2 hb₂.2 heq
  · intro b' hb'
    rw [Finset.mem_filter] at hb'
    obtain ⟨b, hb11, rfl⟩ := bp121_surj b' hb'.2
    exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb11⟩, rfl⟩
  · intro b hb
    rw [Finset.mem_filter] at hb
    exact TF_fun_V_P1_term b (bp121 b) hb.2 (bp121_mod11_ne b hb.2)
      (fun h => h ▸ bp121_0) (fun h => bp121_ne0 b h hb.2)
      (((4 * (b.val : ℤ) + 1) * ((bp121 b).val : ℤ) - (b.val : ℤ)) / 121)
      (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero (bp121_mod121 b hb.2))) τ
private lemma TF_fun_V_P4_term (b : Fin 121) (a : ℕ) (ha_r : 1 ≤ a ∧ a < 11)
    (u m : ℤ) (hu_eq : 11 * u = 4 * (b.val : ℤ) + 1)
    (hm_eq : 11 * m = (b.val : ℤ) - u * (a : ℤ)) (τ : ℍ) :
    (1 / 121 : ℂ) * F_fun (matAct (mat121Shift b.val) (det_mat121Shift b.val) (V_mat • τ)) =
      (Complex.I * ((4 * (τ : ℂ) + 1) ^ (1 / 2 : ℂ)) ^ 15) *
        ((-((11 : ℂ) ^ 6) / G11) * ((jacobiSym (a : ℤ) 11 : ℂ) * F_fun (matAct (mat11Shift a) (det_mat11Shift a) τ))) := by
  have h4pos : 0 < (4 * (τ : ℂ) + 1).im := by simp; linarith [τ.im_pos]
  let M4 : Matrix (Fin 2) (Fin 2) ℤ := !![u, m; 44, 11 - 4 * (a : ℤ)]
  have hM4det : M4.det = 1 := by
    rw [Matrix.det_fin_two]
    simp only [M4, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    have h11d : 11 * (u * (11 - 4 * (a : ℤ)) - m * 44) = 11 * 1 := by
      calc 11 * (u * (11 - 4 * (a : ℤ)) - m * 44)
          = 11 * u * (11 - 4 * (a : ℤ)) - 44 * (11 * m) := by ring
        _ = (4 * (b.val : ℤ) + 1) * (11 - 4 * (a : ℤ)) - 44 * ((b.val : ℤ) - u * (a : ℤ)) := by
            rw [hu_eq, hm_eq]
        _ = 11 * (4 * (b.val : ℤ) + 1) - 4 * (a : ℤ) * (4 * (b.val : ℤ) + 1 - 11 * u) - 44 * (b.val : ℤ) := by
            ring
        _ = 11 * (4 * (b.val : ℤ) + 1) - 4 * (a : ℤ) * 0 - 44 * (b.val : ℤ) := by rw [hu_eq, sub_self]
        _ = 11 * 1 := by ring
    exact Int.eq_of_mul_eq_mul_left (by decide : (11 : ℤ) ≠ 0) h11d
  have hM4mem : (⟨M4, hM4det⟩ : SL(2, ℤ)) ∈ CongruenceSubgroup.Gamma0 4 := by
    change (((44 : ℤ) : ZMod 4)) = 0; decide
  let γ4 : CongruenceSubgroup.Gamma0 4 := ⟨⟨M4, hM4det⟩, hM4mem⟩
  have hγ4_coe : ((γ4 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = M4 := rfl
  have hmat : mat121Shift b.val * (V_mat : Matrix (Fin 2) (Fin 2) ℤ) =
      ((γ4 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * mat11Shift a := by
    rw [hγ4_coe]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [mat121Shift, mat11Shift, V_mat, M4, Matrix.mul_apply, Fin.sum_univ_two]
    · rw [mul_comm u 11, hu_eq]; ring
    · rw [mul_comm u (a : ℤ), mul_comm m 11, hm_eq]; ring
    · ring
  have hact : matAct (mat121Shift b.val) (det_mat121Shift b.val) (V_mat • τ) =
      (γ4 : SL(2, ℤ)) • matAct (mat11Shift a) (det_mat11Shift a) τ := by
    rw [← matAct_SL2Z V_mat τ, ← matAct_mul _ _ (det_mat121Shift b.val) (by rw [V_mat.det_coe]; norm_num),
      ← matAct_SL2Z (γ4 : SL(2, ℤ)),
      ← matAct_mul _ _ (by rw [(γ4 : SL(2, ℤ)).det_coe]; norm_num) (det_mat11Shift a)]
    ext; simp only [matAct, hmat]
  have hphi : phi4 γ4 = 1 := by
    unfold phi4; rw [hγ4_coe]
    change (((44 / 4 : ℤ) * (11 - 4 * (a : ℤ)) : ℤ) : ZMod 4) = 1
    rw [show (44 / 4 : ℤ) = 11 by decide]; push_cast
    rw [show (11 : ZMod 4) = 3 by decide, show (4 : ZMod 4) = 0 by decide]
    simp only [zero_mul, sub_zero]
    decide
  have hI2 : Complex.I * Complex.I = -1 := by rw [← pow_two, Complex.I_sq]
  have hjB15 : j_B γ4 (matAct (mat11Shift a) (det_mat11Shift a) τ) ^ 15 =
      -((11 : ℂ) ^ 7 * (Real.sqrt 11 : ℂ)) * (jacobiSym (a : ℤ) 11 : ℂ) *
        ((4 * (τ : ℂ) + 1) ^ (1 / 2 : ℂ)) ^ 15 := by
    rw [j_B_pow15_eq, hphi, neg_I_pow15_phi1]
    have hs11_15 : ((Real.sqrt 11 : ℂ)) ^ 15 = (11 : ℂ) ^ 7 * (Real.sqrt 11 : ℂ) := by
      have hs2 : (Real.sqrt 11 : ℂ) ^ 2 = 11 := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
      calc (Real.sqrt 11 : ℂ) ^ 15 = ((Real.sqrt 11 : ℂ) ^ 2) ^ 7 * (Real.sqrt 11 : ℂ) := by ring
        _ = (11 : ℂ) ^ 7 * (Real.sqrt 11 : ℂ) := by rw [hs2]
    by_cases ha2 : a ≤ 2
    · have hdl : 0 < M4 1 1 := by dsimp [M4]; omega
      have hsg : j_theta_sign γ4 = 1 := if_pos (by simpa [hγ4_coe] using hdl)
      have hcg : j_theta_c γ4 = 44 := by unfold j_theta_c; rw [hsg, hγ4_coe]; simp [M4]
      have hdg : j_theta_d γ4 = 11 - 4 * (a : ℤ) := by unfold j_theta_d; rw [hsg, hγ4_coe]; simp [M4]
      have heps : eps4 (11 - 4 * (a : ℤ)) = Complex.I := by
        unfold eps4; rw [if_neg (by omega : (11 - 4 * (a : ℤ)) % 4 ≠ 1)]
      have hjac : jacobiSym (44 : ℤ) (11 - 4 * (a : ℤ)).toNat = jacobiSym (a : ℤ) 11 := by
        let ds : ℕ := (11 - 4 * (a : ℤ)).toNat
        have hds_eq : (ds : ℤ) = 11 - 4 * (a : ℤ) := Int.toNat_of_nonneg (by omega)
        have hds_odd : Odd ds := ⟨5 - 2 * a, by omega⟩
        have hds11 : ¬ 11 ∣ ds := by intro hd; omega
        rw [jacobiSym_44_eq hds_odd hds11, if_neg (by omega : ds % 4 ≠ 1), hds_eq,
          jacobiSym.mod_left (11 - 4 * (a : ℤ)) 11,
          show (11 - 4 * (a : ℤ)) % ((11 : ℕ) : ℤ) = (-4 * (a : ℤ)) % ((11 : ℕ) : ℤ) by omega,
          ← jacobiSym.mod_left (-4 * (a : ℤ)) 11,
          show (-4 : ℤ) * (a : ℤ) = (-1 : ℤ) * (2 : ℤ) ^ 2 * (a : ℤ) by ring,
          jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.pow_left, jacobiSym_11_neg 1,
          jacobiSym.one_left]
        have h2s : jacobiSym (2 : ℤ) 11 ^ 2 = 1 := by
          rw [jacobiSym_11_eval]; decide
        rw [h2s]; ring
      have harg : (44 : ℂ) * (matAct (mat11Shift a) (det_mat11Shift a) τ : ℂ) +
          (11 - 4 * (a : ℂ)) = ((11 : ℝ) : ℂ) * (4 * (τ : ℂ) + 1) := by
        rw [matAct_mat11Shift_coe]; push_cast; ring
      rw [hcg, hdg, heps, hjac]
      push_cast
      rw [harg, mul_pos_real_cpow_half (by norm_num) h4pos, mul_pow, hs11_15]
      rw [show Complex.I * Complex.I * (jacobiSym (a : ℤ) 11 : ℂ) *
            ((11 ^ 7 * (Real.sqrt 11 : ℂ)) * ((4 * (τ : ℂ) + 1) ^ (1 / 2 : ℂ)) ^ 15) =
          (Complex.I * Complex.I) * (11 ^ 7 * (Real.sqrt 11 : ℂ)) * (jacobiSym (a : ℤ) 11 : ℂ) *
            ((4 * (τ : ℂ) + 1) ^ (1 / 2 : ℂ)) ^ 15 by ring, hI2]
      ring
    · have hdl : M4 1 1 < 0 := by dsimp [M4]; omega
      have hsg : j_theta_sign γ4 = -1 := if_neg (by rw [hγ4_coe]; exact not_lt.mpr hdl.le)
      have hcg : j_theta_c γ4 = -44 := by unfold j_theta_c; rw [hsg, hγ4_coe]; simp [M4]
      have hdg : j_theta_d γ4 = 4 * (a : ℤ) - 11 := by
        unfold j_theta_d; rw [hsg, hγ4_coe]; simp [M4]
      have heps : eps4 (4 * (a : ℤ) - 11) = 1 := by
        unfold eps4; rw [if_pos (by omega : (4 * (a : ℤ) - 11) % 4 = 1)]
      have hjac : jacobiSym (-44 : ℤ) (4 * (a : ℤ) - 11).toNat = jacobiSym (a : ℤ) 11 := by
        let ds : ℕ := (4 * (a : ℤ) - 11).toNat
        have hds_eq : (ds : ℤ) = 4 * (a : ℤ) - 11 := Int.toNat_of_nonneg (by omega)
        have hds_odd : Odd ds := ⟨2 * a - 6, by omega⟩
        have hds11 : ¬ 11 ∣ ds := by intro hd; omega
        rw [jacobiSym_neg44_eq hds_odd hds11, hds_eq,
          jacobiSym.mod_left (4 * (a : ℤ) - 11) 11,
          show (4 * (a : ℤ) - 11) % ((11 : ℕ) : ℤ) = ((2 : ℤ) ^ 2 * (a : ℤ)) % ((11 : ℕ) : ℤ) by omega,
          ← jacobiSym.mod_left ((2 : ℤ) ^ 2 * (a : ℤ)) 11,
          jacobiSym.mul_left, jacobiSym.pow_left]
        have h2s : jacobiSym (2 : ℤ) 11 ^ 2 = 1 := by rw [jacobiSym_11_eval]; decide
        rw [h2s, one_mul]
      have harg : (-44 : ℂ) * (matAct (mat11Shift a) (det_mat11Shift a) τ : ℂ) +
          (4 * (a : ℂ) - 11) = -(((11 : ℝ) : ℂ) * (4 * (τ : ℂ) + 1)) := by
        rw [matAct_mat11Shift_coe]; push_cast; ring
      have h11_im : 0 < (((11 : ℝ) : ℂ) * (4 * (τ : ℂ) + 1)).im := by
        rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        exact mul_pos (by norm_num) h4pos
      rw [hcg, hdg, heps, hjac]
      push_cast
      rw [harg, neg_cpow_half_eq_neg_I_mul_of_im_pos h11_im,
        mul_pos_real_cpow_half (by norm_num) h4pos, mul_pow, mul_pow, neg_I_pow15, hs11_15]
      rw [show Complex.I * 1 * (jacobiSym (a : ℤ) 11 : ℂ) *
            (Complex.I * ((11 ^ 7 * (Real.sqrt 11 : ℂ)) * ((4 * (τ : ℂ) + 1) ^ (1 / 2 : ℂ)) ^ 15)) =
          (Complex.I * Complex.I) * (11 ^ 7 * (Real.sqrt 11 : ℂ)) * (jacobiSym (a : ℤ) 11 : ℂ) *
            ((4 * (τ : ℂ) + 1) ^ (1 / 2 : ℂ)) ^ 15 by ring, hI2]
      ring
  rw [hact, F_fun_Gamma0_4 γ4 (matAct (mat11Shift a) (det_mat11Shift a) τ), hjB15, G11_eq]
  have hs11_ne : (Real.sqrt 11 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hs11_sq : (Real.sqrt 11 : ℂ) * (Real.sqrt 11 : ℂ) = 11 := by
    rw [← pow_two, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  field_simp [hs11_ne, Complex.I_ne_zero]
  have hs11_p2 : (Real.sqrt 11 : ℂ) ^ 2 = 11 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [hs11_p2]
  ring

private lemma TF_fun_V_P4 (τ : ℍ) :
    (1 / 121 : ℂ) * ∑ b ∈ (Finset.univ.filter (fun b : Fin 121 => (4 * b.val + 1) % 11 = 0)).erase 30,
        F_fun (matAct (mat121Shift b.val) (det_mat121Shift b.val) (V_mat • τ)) =
      (Complex.I * ((4 * (τ : ℂ) + 1) ^ (1 / 2 : ℂ)) ^ 15) * ((-((11 : ℂ) ^ 6) / G11) *
        ∑ a ∈ Finset.Ico (1 : ℕ) 11,
          (jacobiSym (a : ℤ) 11 : ℂ) * F_fun (matAct (mat11Shift a) (det_mat11Shift a) τ)) := by
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_bij (fun b _ => aOfB b) ?_ ?_ ?_ ?_
  · intro b hb
    rw [Finset.mem_erase, Finset.mem_filter] at hb
    rw [Finset.mem_Ico]
    exact aOfB_range b hb.2.2 hb.1
  · intro b₁ hb₁ b₂ hb₂ heq
    rw [Finset.mem_erase, Finset.mem_filter] at hb₁ hb₂
    exact aOfB_inj b₁ b₂ ⟨hb₁.2.2, hb₁.1⟩ ⟨hb₂.2.2, hb₂.1⟩ heq
  · intro a ha
    obtain ⟨b, ⟨hb11, hb30⟩, rfl⟩ := aOfB_surj a ha
    exact ⟨b, Finset.mem_erase.mpr ⟨hb30, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb11⟩⟩, rfl⟩
  · intro b hb
    rw [Finset.mem_erase, Finset.mem_filter] at hb
    have h11b : (11 : ℤ) ∣ 4 * (b.val : ℤ) + 1 := Int.dvd_of_emod_eq_zero (by exact_mod_cast hb.2.2)
    have hm11 := aOfB_congr b hb.2.2 hb.1
    exact TF_fun_V_P4_term b (aOfB b) (aOfB_range b hb.2.2 hb.1)
      ((4 * (b.val : ℤ) + 1) / 11)
      (((b.val : ℤ) - ((4 * (b.val : ℤ) + 1) / 11) * (aOfB b : ℤ)) / 11)
      (Int.mul_ediv_cancel' h11b)
      (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hm11)) τ

private lemma TF_fun_V_P5_term (a : ℕ) (ha : 1 ≤ a ∧ a < 11) (b' : Fin 121)
    (m d : ℤ) (hm_eq : 121 * m = (a : ℤ) - (11 + 4 * (a : ℤ)) * (b'.val : ℤ))
    (hd_eq : 11 * d = 1 - 4 * (b'.val : ℤ)) (hd_neg : d < 0) (τ : ℍ) :
    (-((11 : ℂ) ^ 6) / G11) *
        ((jacobiSym (a : ℤ) 11 : ℂ) * F_fun (matAct (mat11Shift a) (det_mat11Shift a) (V_mat • τ))) =
      (Complex.I * ((4 * (τ : ℂ) + 1) ^ (1 / 2 : ℂ)) ^ 15) *
        ((1 / 121 : ℂ) * F_fun (matAct (mat121Shift b'.val) (det_mat121Shift b'.val) τ)) := by
  have h4pos : 0 < (4 * (τ : ℂ) + 1).im := by simp; linarith [τ.im_pos]
  let M5 : Matrix (Fin 2) (Fin 2) ℤ := !![11 + 4 * (a : ℤ), m; 44, d]
  have hM5det : M5.det = 1 := by
    rw [Matrix.det_fin_two]
    simp only [M5, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    have h11d : 11 * ((11 + 4 * (a : ℤ)) * d - m * 44) = 11 * 1 := by
      calc 11 * ((11 + 4 * (a : ℤ)) * d - m * 44)
          = (11 + 4 * (a : ℤ)) * (11 * d) - 4 * (121 * m) := by ring
        _ = (11 + 4 * (a : ℤ)) * (1 - 4 * (b'.val : ℤ)) - 4 * ((a : ℤ) - (11 + 4 * (a : ℤ)) * (b'.val : ℤ)) := by
            rw [hd_eq, hm_eq]
        _ = 11 * 1 := by ring
    exact Int.eq_of_mul_eq_mul_left (by decide : (11 : ℤ) ≠ 0) h11d
  have hM5mem : (⟨M5, hM5det⟩ : SL(2, ℤ)) ∈ CongruenceSubgroup.Gamma0 4 := by
    change (((44 : ℤ) : ZMod 4)) = 0; decide
  let γ5 : CongruenceSubgroup.Gamma0 4 := ⟨⟨M5, hM5det⟩, hM5mem⟩
  have hγ5_coe : ((γ5 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = M5 := rfl
  have hmat : mat11Shift a * (V_mat : Matrix (Fin 2) (Fin 2) ℤ) =
      ((γ5 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * mat121Shift b'.val := by
    rw [hγ5_coe]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [mat11Shift, mat121Shift, V_mat, M5, Matrix.mul_apply, Fin.sum_univ_two]
    · ring
    · rw [mul_comm m 121, hm_eq]; ring
    · rw [show d * 121 = 11 * (11 * d) by ring, hd_eq]; ring
  have hact : matAct (mat11Shift a) (det_mat11Shift a) (V_mat • τ) =
      (γ5 : SL(2, ℤ)) • matAct (mat121Shift b'.val) (det_mat121Shift b'.val) τ := by
    rw [← matAct_SL2Z V_mat τ, ← matAct_mul _ _ (det_mat11Shift a) (by rw [V_mat.det_coe]; norm_num),
      ← matAct_SL2Z (γ5 : SL(2, ℤ)),
      ← matAct_mul _ _ (by rw [(γ5 : SL(2, ℤ)).det_coe]; norm_num) (det_mat121Shift b'.val)]
    ext; simp only [matAct, hmat]
  have hphi : phi4 γ5 = 1 := by
    unfold phi4; rw [hγ5_coe]
    change (((44 / 4 : ℤ) * d : ℤ) : ZMod 4) = 1
    rw [show (44 / 4 : ℤ) = 11 by decide]
    have hdz : (d : ZMod 4) = 3 := by
      have : d = 4 * (d / 4) + 3 := by omega
      conv_lhs => rw [this]
      push_cast; rw [show (4 : ZMod 4) = 0 by decide, zero_mul, zero_add]
    push_cast; rw [show (11 : ZMod 4) = 3 by decide, hdz]; decide
  have hdl : M5 1 1 < 0 := hd_neg
  have hsg : j_theta_sign γ5 = -1 := if_neg (by rw [hγ5_coe]; exact not_lt.mpr hdl.le)
  have hcg : j_theta_c γ5 = -44 := by unfold j_theta_c; rw [hsg, hγ5_coe]; simp [M5]
  have hdg : j_theta_d γ5 = -d := by unfold j_theta_d; rw [hsg, hγ5_coe]; simp [M5]
  have heps : eps4 (-d) = 1 := by unfold eps4; rw [if_pos (by omega : (-d) % 4 = 1)]
  have hjac : jacobiSym (-44 : ℤ) (-d).toNat = -jacobiSym (a : ℤ) 11 := by
    let ds : ℕ := (-d).toNat
    have hds_eq : (ds : ℤ) = -d := Int.toNat_of_nonneg (by omega)
    have hds_odd : Odd ds := by
      have : (-d) % 2 = 1 := by omega
      exact ⟨ds / 2, by omega⟩
    have h11_rel : (11 : ℤ) ∣ 4 * (a : ℤ) * (ds : ℤ) + 1 := by
      have h121_4 : (121 : ℤ) ∣ 11 * (4 * (a : ℤ) * (ds : ℤ) + 1) := by
        refine ⟨-(ds : ℤ) - 4 * m, ?_⟩
        have h11ds : 11 * (ds : ℤ) = 4 * (b'.val : ℤ) - 1 := by omega
        linear_combination (4 * (a : ℤ) + 11) * h11ds + 4 * hm_eq
      rcases h121_4 with ⟨k, hk⟩
      exact ⟨k, by linarith⟩
    have hds11 : ¬ 11 ∣ ds := by
      intro hdvd
      have hz : (11 : ℤ) ∣ (ds : ℤ) := Int.natCast_dvd.mpr hdvd
      have h1 : (11 : ℤ) ∣ 1 := by
        have := dvd_sub h11_rel (dvd_mul_of_dvd_right hz (4 * (a : ℤ)))
        simp at this
      omega
    have ha11 : ¬ (11 : ℤ) ∣ (a : ℤ) := by omega
    have hds_a : jacobiSym (ds : ℤ) 11 * jacobiSym (a : ℤ) 11 = -1 := by
      rw [← jacobiSym.mul_left, jacobiSym.mod_left (ds * a : ℤ) 11]
      have hm8 : ((ds : ℤ) * (a : ℤ)) % ((11 : ℕ) : ℤ) = (8 : ℤ) % ((11 : ℕ) : ℤ) := by
        rcases h11_rel with ⟨k, hk⟩
        have h4 : 4 * (ds * (a : ℤ)) = 11 * k - 1 := by linarith
        omega
      rw [hm8, ← jacobiSym.mod_left 8 11, jacobiSym_11_eval]
      decide
    have ha_sq : jacobiSym (a : ℤ) 11 ^ 2 = 1 := by
      rw [pow_two, ← jacobiSym.mul_left, ← pow_two]
      exact jacobiSym_sq_11 ha11
    rw [jacobiSym_neg44_eq hds_odd hds11]
    linear_combination hds_a * jacobiSym (a : ℤ) 11 - jacobiSym (ds : ℤ) 11 * ha_sq
  have harg : (-44 : ℂ) * (matAct (mat121Shift b'.val) (det_mat121Shift b'.val) τ : ℂ) +
      (-d : ℂ) = -(((1 / 11 : ℝ) : ℂ) * (4 * (τ : ℂ) + 1)) := by
    have hact_c : (matAct (mat121Shift b'.val) (det_mat121Shift b'.val) τ : ℂ) =
        ((τ : ℂ) + (b'.val : ℂ)) / 121 := by
      rw [matAct_mat121Shift_coe]; push_cast; ring
    have h11ds : ((11 : ℂ) * (-d : ℂ)) = 4 * (b'.val : ℂ) - 1 := by
      exact_mod_cast (by omega : 11 * (-d) = 4 * (b'.val : ℤ) - 1)
    rw [hact_c]
    calc (-44 : ℂ) * (((τ : ℂ) + (b'.val : ℂ)) / 121) + (-d : ℂ)
        = (-4 * (τ : ℂ) - 4 * (b'.val : ℂ) + 11 * (-d : ℂ)) / 11 := by ring
      _ = (-4 * (τ : ℂ) - 1) / 11 := by rw [h11ds]; ring
      _ = -(((1 / 11 : ℝ) : ℂ) * (4 * (τ : ℂ) + 1)) := by rw [Complex.ofReal_div, Complex.ofReal_one]; norm_num; ring
  have h11_im : 0 < (((1 / 11 : ℝ) : ℂ) * (4 * (τ : ℂ) + 1)).im := by
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact mul_pos (by norm_num) h4pos
  have hs11_15 : ((Real.sqrt (1 / 11) : ℂ)) ^ 15 = 1 / ((11 : ℂ) ^ 7 * (Real.sqrt 11 : ℂ)) := by
    have hs11 : Real.sqrt (1 / 11) = 1 / Real.sqrt 11 := by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
    have hs2 : (Real.sqrt 11 : ℂ) ^ 2 = 11 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [hs11]
    push_cast
    calc (1 / (Real.sqrt 11 : ℂ)) ^ 15
        = 1 / (((Real.sqrt 11 : ℂ) ^ 2) ^ 7 * (Real.sqrt 11 : ℂ)) := by ring
      _ = 1 / ((11 : ℂ) ^ 7 * (Real.sqrt 11 : ℂ)) := by rw [hs2]
  have hI2 : Complex.I * Complex.I = -1 := by rw [← pow_two, Complex.I_sq]
  have hjB15 : j_B γ5 (matAct (mat121Shift b'.val) (det_mat121Shift b'.val) τ) ^ 15 =
      (jacobiSym (a : ℤ) 11 : ℂ) / ((11 : ℂ) ^ 7 * (Real.sqrt 11 : ℂ)) *
        ((4 * (τ : ℂ) + 1) ^ (1 / 2 : ℂ)) ^ 15 := by
    rw [j_B_pow15_eq, hphi, neg_I_pow15_phi1, hcg, hdg, heps, hjac]
    push_cast
    rw [harg, neg_cpow_half_eq_neg_I_mul_of_im_pos h11_im,
      mul_pos_real_cpow_half (by norm_num) h4pos, mul_pow, mul_pow, neg_I_pow15, hs11_15]
    rw [show Complex.I * 1 * -(jacobiSym (a : ℤ) 11 : ℂ) *
          (Complex.I * ((1 / ((11 : ℂ) ^ 7 * (Real.sqrt 11 : ℂ))) * ((4 * (τ : ℂ) + 1) ^ (1 / 2 : ℂ)) ^ 15)) =
        -(Complex.I * Complex.I) * (jacobiSym (a : ℤ) 11 : ℂ) / ((11 : ℂ) ^ 7 * (Real.sqrt 11 : ℂ)) *
          ((4 * (τ : ℂ) + 1) ^ (1 / 2 : ℂ)) ^ 15 by ring, hI2]
    ring
  have ha11 : ¬ (11 : ℤ) ∣ (a : ℤ) := by omega
  have ha_sq : (jacobiSym (a : ℤ) 11 : ℂ) * (jacobiSym (a : ℤ) 11 : ℂ) = 1 := by
    have : jacobiSym (a : ℤ) 11 ^ 2 = 1 := by
      rw [pow_two, ← jacobiSym.mul_left, ← pow_two]
      exact jacobiSym_sq_11 ha11
    exact_mod_cast (by simpa [pow_two] using this)
  rw [hact, F_fun_Gamma0_4 γ5 (matAct (mat121Shift b'.val) (det_mat121Shift b'.val) τ), hjB15, G11_eq]
  have hs11_ne : (Real.sqrt 11 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hs11_sq : (Real.sqrt 11 : ℂ) * (Real.sqrt 11 : ℂ) = 11 := by
    rw [← pow_two, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hIinv : (1 : ℂ) / Complex.I = -Complex.I := by rw [one_div, Complex.inv_I]
  rw [show (-((11 : ℂ) ^ 6) / (Complex.I * (Real.sqrt 11 : ℂ))) *
        ((jacobiSym (a : ℤ) 11 : ℂ) *
          (((jacobiSym (a : ℤ) 11 : ℂ) / ((11 : ℂ) ^ 7 * (Real.sqrt 11 : ℂ)) *
            ((4 * (τ : ℂ) + 1) ^ (1 / 2 : ℂ)) ^ 15) *
            F_fun (matAct (mat121Shift b'.val) (det_mat121Shift b'.val) τ))) =
      -((jacobiSym (a : ℤ) 11 : ℂ) * (jacobiSym (a : ℤ) 11 : ℂ)) *
        ((11 : ℂ) ^ 6 / (Complex.I * (11 : ℂ) ^ 7 * ((Real.sqrt 11 : ℂ) * (Real.sqrt 11 : ℂ)))) *
        ((4 * (τ : ℂ) + 1) ^ (1 / 2 : ℂ)) ^ 15 *
        F_fun (matAct (mat121Shift b'.val) (det_mat121Shift b'.val) τ) by ring,
    ha_sq, hs11_sq]
  rw [show -1 * ((11 : ℂ) ^ 6 / (Complex.I * (11 : ℂ) ^ 7 * 11)) *
        ((4 * (τ : ℂ) + 1) ^ (1 / 2 : ℂ)) ^ 15 *
        F_fun (matAct (mat121Shift b'.val) (det_mat121Shift b'.val) τ) =
      (-(1 / Complex.I) / 121) * ((4 * (τ : ℂ) + 1) ^ (1 / 2 : ℂ)) ^ 15 *
        F_fun (matAct (mat121Shift b'.val) (det_mat121Shift b'.val) τ) by ring, hIinv]
  ring

private lemma TF_fun_V_P5 (τ : ℍ) :
    (-((11 : ℂ) ^ 6) / G11) * ∑ a ∈ Finset.Ico (1 : ℕ) 11,
        (jacobiSym (a : ℤ) 11 : ℂ) * F_fun (matAct (mat11Shift a) (det_mat11Shift a) (V_mat • τ)) =
      (Complex.I * ((4 * (τ : ℂ) + 1) ^ (1 / 2 : ℂ)) ^ 15) * ((1 / 121 : ℂ) *
        ∑ b' ∈ (Finset.univ.filter (fun b' : Fin 121 => (1 - 4 * (b'.val : ℤ)) % 11 = 0)).erase 91,
          F_fun (matAct (mat121Shift b'.val) (det_mat121Shift b'.val) τ)) := by
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_bij (fun a _ => bpOfA a) ?_ ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_erase, Finset.mem_filter]
    exact ⟨(bpOfA_mod11 a ha).2, Finset.mem_univ _, (bpOfA_mod11 a ha).1⟩
  · intro a₁ ha₁ a₂ ha₂ heq
    exact bpOfA_inj a₁ ha₁ a₂ ha₂ heq
  · intro b' hb'
    rw [Finset.mem_erase, Finset.mem_filter] at hb'
    obtain ⟨a, ha, rfl⟩ := bpOfA_surj b' hb'.2.2 hb'.1
    exact ⟨a, ha, rfl⟩
  · intro a ha
    exact TF_fun_V_P5_term a (Finset.mem_Ico.mp ha) (bpOfA a)
      (((a : ℤ) - (11 + 4 * (a : ℤ)) * ((bpOfA a).val : ℤ)) / 121)
      ((1 - 4 * ((bpOfA a).val : ℤ)) / 11)
      (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero (bpOfA_mod121 a ha)))
      (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero (bpOfA_mod11 a ha).1))
      (bpOfA_d_neg a ha) τ

private lemma TF_fun_V (τ : ℍ) :
    TF_fun (V_mat • τ) = Complex.I * ((4 * (τ : ℂ) + 1) ^ (1 / 2 : ℂ)) ^ 15 * TF_fun τ := by
  let termV : Fin 121 → ℂ := fun b =>
    F_fun (matAct (mat121Shift b.val) (det_mat121Shift b.val) (V_mat • τ))
  let term0 : Fin 121 → ℂ := fun b =>
    F_fun (matAct (mat121Shift b.val) (det_mat121Shift b.val) τ)
  have h121_L : ∑ b : Fin 121, termV b =
      (∑ b ∈ Finset.univ.filter (fun b : Fin 121 => (4 * b.val + 1) % 11 ≠ 0), termV b) +
      (termV 30 + ∑ b ∈ (Finset.univ.filter (fun b : Fin 121 => (4 * b.val + 1) % 11 = 0)).erase 30, termV b) := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin 121)))
      (p := fun b : Fin 121 => (4 * b.val + 1) % 11 = 0) (f := termV)
    have h30 : (30 : Fin 121) ∈ Finset.univ.filter (fun b : Fin 121 => (4 * b.val + 1) % 11 = 0) := by
      rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by decide⟩
    rw [← hsplit, ← Finset.add_sum_erase _ termV h30]
    ring
  have h121_R : ∑ b' : Fin 121, term0 b' =
      (∑ b' ∈ Finset.univ.filter (fun b' : Fin 121 => (1 - 4 * (b'.val : ℤ)) % 11 ≠ 0), term0 b') +
      (term0 91 + ∑ b' ∈ (Finset.univ.filter (fun b' : Fin 121 => (1 - 4 * (b'.val : ℤ)) % 11 = 0)).erase 91, term0 b') := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin 121)))
      (p := fun b' : Fin 121 => (1 - 4 * (b'.val : ℤ)) % 11 = 0) (f := term0)
    have h91 : (91 : Fin 121) ∈ Finset.univ.filter (fun b' : Fin 121 => (1 - 4 * (b'.val : ℤ)) % 11 = 0) := by
      rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by decide⟩
    rw [← hsplit, ← Finset.add_sum_erase _ term0 h91]
    ring
  dsimp only [TF_fun]
  rw [show ∑ b : Fin 121, F_fun (matAct (mat121Shift b.val) (det_mat121Shift b.val) (V_mat • τ)) =
      ∑ b : Fin 121, termV b from rfl,
    show ∑ b : Fin 121, F_fun (matAct (mat121Shift b.val) (det_mat121Shift b.val) τ) =
      ∑ b : Fin 121, term0 b from rfl,
    h121_L, h121_R]
  have hL :
      (1 / 121 : ℂ) *
          ((∑ b ∈ Finset.univ.filter (fun b : Fin 121 => (4 * b.val + 1) % 11 ≠ 0), termV b) +
            (termV 30 + ∑ b ∈ (Finset.univ.filter (fun b : Fin 121 => (4 * b.val + 1) % 11 = 0)).erase 30, termV b)) +
        (-((11 : ℂ) ^ 6) / G11) * ∑ a ∈ Finset.Ico (1 : ℕ) 11,
          (jacobiSym (a : ℤ) 11 : ℂ) * F_fun (matAct (mat11Shift a) (det_mat11Shift a) (V_mat • τ)) +
        (11 : ℂ) ^ 13 * F_fun (matAct mat121Mul det_mat121Mul (V_mat • τ)) =
      ((1 / 121 : ℂ) * ∑ b ∈ Finset.univ.filter (fun b : Fin 121 => (4 * b.val + 1) % 11 ≠ 0), termV b) +
        ((1 / 121 : ℂ) * termV 30) +
        ((11 : ℂ) ^ 13 * F_fun (matAct mat121Mul det_mat121Mul (V_mat • τ))) +
        ((1 / 121 : ℂ) * ∑ b ∈ (Finset.univ.filter (fun b : Fin 121 => (4 * b.val + 1) % 11 = 0)).erase 30, termV b) +
        ((-((11 : ℂ) ^ 6) / G11) * ∑ a ∈ Finset.Ico (1 : ℕ) 11,
          (jacobiSym (a : ℤ) 11 : ℂ) * F_fun (matAct (mat11Shift a) (det_mat11Shift a) (V_mat • τ))) := by
    ring
  dsimp only [termV, term0] at hL ⊢
  rw [show ((30 : Fin 121).val : ℤ) = 30 from rfl] at hL ⊢
  rw [show ((91 : Fin 121).val : ℤ) = 91 from rfl]
  rw [hL, TF_fun_V_P1 τ, TF_fun_V_P2 τ, TF_fun_V_P3 τ, TF_fun_V_P4 τ, TF_fun_V_P5 τ]
  ring

private lemma B_TF17_fun_V (τ : ℍ) :
    B_TF17_fun (V_mat • τ) = (4 * (τ : ℂ) + 1) ^ (8 : ℤ) * B_TF17_fun τ := by
  unfold B_TF17_fun
  rw [B_fun_V, TF_fun_V]
  have h4ne : (4 * (τ : ℂ) + 1) ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp at him
    linarith [τ.im_pos]
  have hsq : ((4 * (τ : ℂ) + 1) ^ (1 / 2 : ℂ)) ^ 2 = 4 * (τ : ℂ) + 1 := cpow_half_sq h4ne
  have hpow16 : (4 * (τ : ℂ) + 1) ^ (1 / 2 : ℂ) * ((4 * (τ : ℂ) + 1) ^ (1 / 2 : ℂ)) ^ 15 =
      (4 * (τ : ℂ) + 1) ^ (8 : ℤ) := by
    calc (4 * (τ : ℂ) + 1) ^ (1 / 2 : ℂ) * ((4 * (τ : ℂ) + 1) ^ (1 / 2 : ℂ)) ^ 15
        = (((4 * (τ : ℂ) + 1) ^ (1 / 2 : ℂ)) ^ 2) ^ 8 := by ring
      _ = (4 * (τ : ℂ) + 1) ^ (8 : ℤ) := by rw [hsq]; norm_cast
  calc (-Complex.I * (4 * (τ : ℂ) + 1) ^ (1 / 2 : ℂ) * B_fun τ) *
        (Complex.I * ((4 * (τ : ℂ) + 1) ^ (1 / 2 : ℂ)) ^ 15 * TF_fun τ)
      = -(Complex.I ^ 2) *
          ((4 * (τ : ℂ) + 1) ^ (1 / 2 : ℂ) * ((4 * (τ : ℂ) + 1) ^ (1 / 2 : ℂ)) ^ 15) *
          (B_fun τ * TF_fun τ) := by ring
    _ = (4 * (τ : ℂ) + 1) ^ (8 : ℤ) * (B_fun τ * TF_fun τ) := by
        rw [Complex.I_sq, hpow16]; ring

private lemma mdiff_B_TF17_fun : MDiff B_TF17_fun := by
  intro τ
  have hB : MDiffAt B_fun τ := mdiff_B_fun τ
  have hTF : MDiffAt TF_fun τ := by
    have h1 : MDiffAt (fun w : ℍ =>
        ∑ b : Fin 121, F_fun (matAct (mat121Shift b.val) (det_mat121Shift b.val) w)) τ :=
      mdiff_sum Finset.univ _ (fun b _ =>
        mdiff_comp_matAct_upper mdiff_F_fun _ (mat121Shift_00 b.val) (mat121Shift_11 b.val)
          (mat121Shift_10 b.val)) τ
    have h2 : MDiffAt (fun w : ℍ =>
        ∑ a ∈ Finset.Ico (1 : ℕ) 11, (jacobiSym (a : ℤ) 11 : ℂ) *
          F_fun (matAct (mat11Shift a) (det_mat11Shift a) w)) τ :=
      mdiff_sum (Finset.Ico (1 : ℕ) 11) _ (fun a _ => fun w =>
        mdifferentiableAt_const.mul
          (mdiff_comp_matAct_upper mdiff_F_fun _ (mat11Shift_00 a) (mat11Shift_11 a)
            (mat11Shift_10 a) w)) τ
    have h3 : MDiffAt (fun w : ℍ => F_fun (matAct mat121Mul det_mat121Mul w)) τ :=
      mdiff_comp_matAct_upper mdiff_F_fun _ (by decide) (by decide) (by decide) τ
    exact ((mdifferentiableAt_const.mul h1).add (mdifferentiableAt_const.mul h2)).add
      (mdifferentiableAt_const.mul h3)
  exact hB.mul hTF

private lemma isBoundedAtImInfty_B_mul_F_matAct (M : Matrix (Fin 2) (Fin 2) ℤ)
    (hM0 : 0 < M 0 0) (hMd : 0 < M 1 1) (hMc : M 1 0 = 0) (γ : SL(2, ℤ)) :
    IsBoundedAtImInfty
      ((fun τ : ℍ => B_fun τ * F_fun (matAct M (by rw [Matrix.det_fin_two, hMc]; simp; exact mul_pos hM0 hMd) τ)) ∣[(8 : ℤ)] γ) := by
  let hMdet : 0 < M.det := by rw [Matrix.det_fin_two, hMc]; simp; exact mul_pos hM0 hMd
  have h10 : (0 : ℤ) < (1 : Matrix (Fin 2) (Fin 2) ℤ) 0 0 := by simp
  have h1d : (0 : ℤ) < (1 : Matrix (Fin 2) (Fin 2) ℤ) 1 1 := by simp
  have h1c : (1 : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 := by simp
  obtain ⟨C0, A0, hC0, hA0, hbdd0⟩ := upper_tri_factor_bound 1 h10 h1d h1c true γ
  obtain ⟨CB, AB, hCB, hAB, hbddB⟩ := upper_tri_factor_bound M hM0 hMd hMc true γ
  obtain ⟨CA, AA, hCA, hAA, hbddA⟩ := upper_tri_factor_bound M hM0 hMd hMc false γ
  let C : ℝ := C0 * CB ^ 7 * (4 * CA ^ 8 + 4 * CA ^ 4 * CB ^ 4 + CB ^ 8)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine isBoundedAtImInfty_slash_of_bound hC (C := C) (A := max A0 (max AB AA)) (fun τ hτ => ?_)
  have hτ0 : A0 ≤ τ.im := le_trans (le_max_left _ _) hτ
  have hτB : AB ≤ τ.im := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hτ
  have hτA : AA ≤ τ.im := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hτ
  have hB0_eq : matAct (1 : Matrix (Fin 2) (Fin 2) ℤ)
      (by rw [Matrix.det_fin_two, h1c]; simp) (γ • τ) = γ • τ := by
    ext; simp [matAct]
  have h0' : ‖B_fun (γ • τ)‖ ≤ C0 * ‖(γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)‖ ^ (1 / 2 : ℝ) := by
    have hb := hbdd0 τ hτ0
    change ‖B_fun (matAct 1 (by rw [Matrix.det_fin_two, h1c]; simp) (γ • τ))‖ ≤
      C0 * ‖(γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)‖ ^ (1 / 2 : ℝ) at hb
    rw [hB0_eq] at hb
    exact hb
  have hB' : ‖B_fun (matAct M hMdet (γ • τ))‖ ≤ CB * ‖(γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)‖ ^ (1 / 2 : ℝ) :=
    hbddB τ hτB
  have hA' : ‖A_fun (matAct M hMdet (γ • τ))‖ ≤ CA * ‖(γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)‖ ^ (1 / 2 : ℝ) :=
    hbddA τ hτA
  set z : ℝ := ‖(γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)‖
  have hz_nn : 0 ≤ z := norm_nonneg _
  have hz16 : (z ^ (1 / 2 : ℝ)) ^ 16 = z ^ ((8 : ℤ) : ℝ) := by
    rw [← Real.rpow_natCast]
    rw [← Real.rpow_mul hz_nn]
    norm_num
  have h8 : ‖A_fun (matAct M hMdet (γ • τ))‖ ^ 8 ≤ (CA * z ^ (1 / 2 : ℝ)) ^ 8 :=
    pow_le_pow_left₀ (norm_nonneg _) hA' 8
  have h4A : ‖A_fun (matAct M hMdet (γ • τ))‖ ^ 4 ≤ (CA * z ^ (1 / 2 : ℝ)) ^ 4 :=
    pow_le_pow_left₀ (norm_nonneg _) hA' 4
  have h4B : ‖B_fun (matAct M hMdet (γ • τ))‖ ^ 4 ≤ (CB * z ^ (1 / 2 : ℝ)) ^ 4 :=
    pow_le_pow_left₀ (norm_nonneg _) hB' 4
  have h7B : ‖B_fun (matAct M hMdet (γ • τ))‖ ^ 7 ≤ (CB * z ^ (1 / 2 : ℝ)) ^ 7 :=
    pow_le_pow_left₀ (norm_nonneg _) hB' 7
  have h8B : ‖B_fun (matAct M hMdet (γ • τ))‖ ^ 8 ≤ (CB * z ^ (1 / 2 : ℝ)) ^ 8 :=
    pow_le_pow_left₀ (norm_nonneg _) hB' 8
  have hmid_norm : ‖-4 * A_fun (matAct M hMdet (γ • τ)) ^ 8 +
      4 * A_fun (matAct M hMdet (γ • τ)) ^ 4 * B_fun (matAct M hMdet (γ • τ)) ^ 4 +
      B_fun (matAct M hMdet (γ • τ)) ^ 8‖ ≤
      (4 * CA ^ 8 + 4 * CA ^ 4 * CB ^ 4 + CB ^ 8) * (z ^ (1 / 2 : ℝ)) ^ 8 := by
    calc ‖-4 * A_fun (matAct M hMdet (γ • τ)) ^ 8 +
          4 * A_fun (matAct M hMdet (γ • τ)) ^ 4 * B_fun (matAct M hMdet (γ • τ)) ^ 4 +
          B_fun (matAct M hMdet (γ • τ)) ^ 8‖
        ≤ ‖-4 * A_fun (matAct M hMdet (γ • τ)) ^ 8 +
            4 * A_fun (matAct M hMdet (γ • τ)) ^ 4 * B_fun (matAct M hMdet (γ • τ)) ^ 4‖ +
          ‖B_fun (matAct M hMdet (γ • τ)) ^ 8‖ := norm_add_le _ _
      _ ≤ (‖-4 * A_fun (matAct M hMdet (γ • τ)) ^ 8‖ +
            ‖4 * A_fun (matAct M hMdet (γ • τ)) ^ 4 * B_fun (matAct M hMdet (γ • τ)) ^ 4‖) +
          ‖B_fun (matAct M hMdet (γ • τ))‖ ^ 8 := by
            gcongr
            · exact norm_add_le _ _
            · rw [norm_pow]
      _ = 4 * ‖A_fun (matAct M hMdet (γ • τ))‖ ^ 8 +
            4 * ‖A_fun (matAct M hMdet (γ • τ))‖ ^ 4 * ‖B_fun (matAct M hMdet (γ • τ))‖ ^ 4 +
            ‖B_fun (matAct M hMdet (γ • τ))‖ ^ 8 := by
            simp only [norm_mul, norm_pow, norm_neg, show ‖(4 : ℂ)‖ = 4 by norm_num]
      _ ≤ 4 * (CA * z ^ (1 / 2 : ℝ)) ^ 8 +
            4 * (CA * z ^ (1 / 2 : ℝ)) ^ 4 * (CB * z ^ (1 / 2 : ℝ)) ^ 4 +
            (CB * z ^ (1 / 2 : ℝ)) ^ 8 := by gcongr
      _ = (4 * CA ^ 8 + 4 * CA ^ 4 * CB ^ 4 + CB ^ 8) * (z ^ (1 / 2 : ℝ)) ^ 8 := by ring
  calc ‖B_fun (γ • τ) * F_fun (matAct M hMdet (γ • τ))‖
      = ‖B_fun (γ • τ)‖ * (‖B_fun (matAct M hMdet (γ • τ))‖ ^ 7 *
          ‖-4 * A_fun (matAct M hMdet (γ • τ)) ^ 8 +
            4 * A_fun (matAct M hMdet (γ • τ)) ^ 4 * B_fun (matAct M hMdet (γ • τ)) ^ 4 +
            B_fun (matAct M hMdet (γ • τ)) ^ 8‖) := by
          simp only [F_fun, norm_mul, norm_pow]
    _ ≤ (C0 * z ^ (1 / 2 : ℝ)) * ((CB * z ^ (1 / 2 : ℝ)) ^ 7 *
          ((4 * CA ^ 8 + 4 * CA ^ 4 * CB ^ 4 + CB ^ 8) * (z ^ (1 / 2 : ℝ)) ^ 8)) := by
          gcongr
    _ = C * (z ^ (1 / 2 : ℝ)) ^ 16 := by dsimp [C]; ring
    _ = C * z ^ ((8 : ℤ) : ℝ) := by rw [hz16]

private lemma isBoundedAtImInfty_B_TF17_fun_slash (γ : SL(2, ℤ)) :
    IsBoundedAtImInfty (B_TF17_fun ∣[(8 : ℤ)] γ) := by
  have hfun : B_TF17_fun =
      ((1 / 121 : ℂ) • ∑ b : Fin 121,
          (fun τ : ℍ => B_fun τ * F_fun (matAct (mat121Shift b.val) (det_mat121Shift b.val) τ))) +
        ((-((11 : ℂ) ^ 6) / G11) • ∑ a ∈ Finset.Ico (1 : ℕ) 11,
          (jacobiSym (a : ℤ) 11 : ℂ) •
            (fun τ : ℍ => B_fun τ * F_fun (matAct (mat11Shift a) (det_mat11Shift a) τ))) +
        ((11 : ℂ) ^ 13 • (fun τ : ℍ => B_fun τ * F_fun (matAct mat121Mul det_mat121Mul τ))) := by
    ext τ
    simp only [B_TF17_fun, TF_fun, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
      mul_add, Finset.mul_sum]
    ring
  rw [hfun, slash_SL2Z_add, slash_SL2Z_add, slash_SL2Z_smul, slash_SL2Z_smul, slash_SL2Z_smul,
    slash_SL2Z_sum, slash_SL2Z_sum]
  refine isBoundedAtImInfty_add (isBoundedAtImInfty_add ?_ ?_) ?_
  · refine isBoundedAtImInfty_smul _ (isBoundedAtImInfty_sum Finset.univ _ fun b _ => ?_)
    exact isBoundedAtImInfty_B_mul_F_matAct (mat121Shift b.val)
      (mat121Shift_00 b.val) (mat121Shift_11 b.val) (mat121Shift_10 b.val) γ
  · refine isBoundedAtImInfty_smul _ (isBoundedAtImInfty_sum (Finset.Ico (1 : ℕ) 11) _ fun a _ => ?_)
    rw [slash_SL2Z_smul]
    exact isBoundedAtImInfty_smul _ (isBoundedAtImInfty_B_mul_F_matAct (mat11Shift a)
      (mat11Shift_00 a) (mat11Shift_11 a) (mat11Shift_10 a) γ)
  · exact isBoundedAtImInfty_smul _ (isBoundedAtImInfty_B_mul_F_matAct mat121Mul
      (by decide) (by decide) (by decide) γ)

private def B_TF17 : ModularForm Γ₀4 8 :=
  mkModularForm_Gamma04 ⟨4, rfl⟩ B_TF17_fun B_TF17_fun_T B_TF17_fun_V
    mdiff_B_TF17_fun isBoundedAtImInfty_B_TF17_fun_slash

private def f17Z (n : ℕ) : ℤ :=
  -4 * intCauchyMul (aPow 8) (bPow 7) n + 4 * intCauchyMul (aPow 4) (bPow 11) n + bPow 15 n

private def tf17Z (n : ℕ) : ℤ :=
  f17Z (121 * n) - 11 ^ 6 * jacobiSym (n : ℤ) 11 * f17Z n +
    if 121 ∣ n then 11 ^ 13 * f17Z (n / 121) else 0

private def btf17Z (n : ℕ) : ℤ := intCauchyMul bZ tf17Z n

private lemma hasSum_aPow_and_norm (m : ℕ) (τ : ℍ) :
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

private lemma hasSum_bPow_and_norm (m : ℕ) (τ : ℍ) :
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

private lemma hasSum_F_fun_and_norm (τ : ℍ) :
    HasSum (fun n : ℕ => ((f17Z n : ℤ) : ℂ) • Function.Periodic.qParam (1 : ℝ) (τ : ℂ) ^ n)
        (F_fun τ) ∧
      Summable (fun n : ℕ => ‖((f17Z n : ℤ) : ℂ) * Function.Periodic.qParam (1 : ℝ) (τ : ℂ) ^ n‖) := by
  obtain ⟨ha8, hna8⟩ := hasSum_aPow_and_norm 8 τ
  obtain ⟨hb7, hnb7⟩ := hasSum_bPow_and_norm 7 τ
  obtain ⟨ha4, hna4⟩ := hasSum_aPow_and_norm 4 τ
  obtain ⟨hb11, hnb11⟩ := hasSum_bPow_and_norm 11 τ
  obtain ⟨hb15, hnb15⟩ := hasSum_bPow_and_norm 15 τ
  obtain ⟨h87, hn87⟩ := hasSum_intCauchyMul ha8 hb7 hna8 hnb7
  obtain ⟨h411, hn411⟩ := hasSum_intCauchyMul ha4 hb11 hna4 hnb11
  have h1 := h87.const_smul (-4 : ℂ)
  have h2 := h411.const_smul (4 : ℂ)
  have hF : F_fun τ =
      (-4 : ℂ) • (A_fun τ ^ 8 * B_fun τ ^ 7) + (4 : ℂ) • (A_fun τ ^ 4 * B_fun τ ^ 11) + B_fun τ ^ 15 := by
    simp only [F_fun, smul_eq_mul]; ring
  refine ⟨?_, ?_⟩
  · rw [hF]
    refine ((h1.add h2).add hb15).congr_fun fun n => ?_
    simp only [f17Z, smul_eq_mul]
    push_cast; ring
  · have hbound : Summable (fun n : ℕ =>
        4 * ‖((intCauchyMul (aPow 8) (bPow 7) n : ℤ) : ℂ) * Function.Periodic.qParam (1 : ℝ) (τ : ℂ) ^ n‖ +
        4 * ‖((intCauchyMul (aPow 4) (bPow 11) n : ℤ) : ℂ) * Function.Periodic.qParam (1 : ℝ) (τ : ℂ) ^ n‖ +
        ‖((bPow 15 n : ℤ) : ℂ) * Function.Periodic.qParam (1 : ℝ) (τ : ℂ) ^ n‖) :=
      ((hn87.mul_left 4).add (hn411.mul_left 4)).add hnb15
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hbound
    have hsplit : ((f17Z n : ℤ) : ℂ) * Function.Periodic.qParam (1 : ℝ) (τ : ℂ) ^ n =
        (-4 : ℂ) * (((intCauchyMul (aPow 8) (bPow 7) n : ℤ) : ℂ) * Function.Periodic.qParam (1 : ℝ) (τ : ℂ) ^ n) +
        (4 : ℂ) * (((intCauchyMul (aPow 4) (bPow 11) n : ℤ) : ℂ) * Function.Periodic.qParam (1 : ℝ) (τ : ℂ) ^ n) +
        (((bPow 15 n : ℤ) : ℂ) * Function.Periodic.qParam (1 : ℝ) (τ : ℂ) ^ n) := by
      simp only [f17Z]; push_cast; ring
    rw [hsplit]
    calc ‖(-4 : ℂ) * _ + (4 : ℂ) * _ + _‖
        ≤ ‖(-4 : ℂ) * _ + (4 : ℂ) * _‖ + ‖_‖ := norm_add_le _ _
      _ ≤ (‖(-4 : ℂ) * _‖ + ‖(4 : ℂ) * _‖) + ‖_‖ := by gcongr; exact norm_add_le _ _
      _ = 4 * ‖((intCauchyMul (aPow 8) (bPow 7) n : ℤ) : ℂ) * Function.Periodic.qParam (1 : ℝ) (τ : ℂ) ^ n‖ +
          4 * ‖((intCauchyMul (aPow 4) (bPow 11) n : ℤ) : ℂ) * Function.Periodic.qParam (1 : ℝ) (τ : ℂ) ^ n‖ +
          ‖((bPow 15 n : ℤ) : ℂ) * Function.Periodic.qParam (1 : ℝ) (τ : ℂ) ^ n‖ := by
          simp only [norm_mul, norm_neg, show ‖(4 : ℂ)‖ = 4 by norm_num]

private lemma hasSum_TF_fun_and_norm (τ : ℍ) :
    HasSum (fun n : ℕ => ((tf17Z n : ℤ) : ℂ) • Function.Periodic.qParam (1 : ℝ) (τ : ℂ) ^ n)
        (TF_fun τ) ∧
      Summable (fun n : ℕ => ‖((tf17Z n : ℤ) : ℂ) * Function.Periodic.qParam (1 : ℝ) (τ : ℂ) ^ n‖) := by
  let x := Function.Periodic.qParam (1 : ℝ) (τ : ℂ)
  let τd : ℍ := ⟨(τ : ℂ) / 121, by simp; positivity⟩
  let r := Function.Periodic.qParam (1 : ℝ) (τd : ℂ)
  let ω := Complex.exp (2 * ↑Real.pi * Complex.I / 121)
  have hr121 : r ^ 121 = x := by
    simp only [r, τd, x, Function.Periodic.qParam, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have h121inj : Function.Injective (fun k : ℕ => 121 * k) :=
    fun _ _ h => Nat.mul_left_cancel (by norm_num : 0 < 121) h
  -- Term 1: (1/121) * ∑ b : Fin 121, F_fun ((τ + b) / 121)
  have hb_sum : ∀ b : Fin 121,
      HasSum (fun m : ℕ => ((f17Z m : ℤ) : ℂ) * (ω ^ (b.val * m) * r ^ m))
        (F_fun (matAct (mat121Shift b.val) (det_mat121Shift b.val) τ)) := by
    intro b
    have hq : Function.Periodic.qParam (1 : ℝ)
        (matAct (mat121Shift b.val) (det_mat121Shift b.val) τ : ℂ) = ω ^ b.val * r := by
      simp only [ω, r, τd, Function.Periodic.qParam, Complex.ofReal_one, div_one,
        matAct_mat121Shift_coe, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1; push_cast; ring
    refine (hasSum_F_fun_and_norm (matAct (mat121Shift b.val) (det_mat121Shift b.val) τ)).1.congr_fun
      fun m => ?_
    rw [hq, smul_eq_mul, mul_pow, ← pow_mul]
  have hT1 : HasSum (fun n : ℕ => ((f17Z (121 * n) : ℤ) : ℂ) • x ^ n)
      ((1 / 121 : ℂ) * ∑ b : Fin 121,
        F_fun (matAct (mat121Shift b.val) (det_mat121Shift b.val) τ)) := by
    have hsum1 := (hasSum_sum fun b (_ : b ∈ (Finset.univ : Finset (Fin 121))) => hb_sum b).const_smul
      (1 / 121 : ℂ)
    have hsum2 : HasSum (fun m : ℕ =>
        (if 121 ∣ m then (1 : ℂ) else 0) * ((f17Z m : ℤ) : ℂ) * r ^ m)
        ((1 / 121 : ℂ) * ∑ b : Fin 121,
          F_fun (matAct (mat121Shift b.val) (det_mat121Shift b.val) τ)) := by
      refine hsum1.congr_fun fun m => ?_
      simp only [smul_eq_mul]
      have hfa : (∑ b : Fin 121, ((f17Z m : ℤ) : ℂ) * (ω ^ (b.val * m) * r ^ m)) =
          (((f17Z m : ℤ) : ℂ) * r ^ m) * ∑ b : Fin 121, ω ^ (b.val * m) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        ring
      have hrt : (∑ b : Fin 121, ω ^ (b.val * m)) = if 121 ∣ m then (121 : ℂ) else 0 := by
        dsimp only [ω]
        simpa using roots_of_unity_sum 121 (by decide) m
      rw [hfa, hrt]
      split_ifs
      · ring
      · simp
    have hsupp : ∀ m ∉ Set.range (fun k : ℕ => 121 * k),
        (if 121 ∣ m then (1 : ℂ) else 0) * ((f17Z m : ℤ) : ℂ) * r ^ m = 0 := by
      intro m hm
      rw [if_neg (fun h => hm (by rcases h with ⟨k, rfl⟩; exact ⟨k, rfl⟩))]
      simp
    rw [← h121inj.hasSum_iff hsupp] at hsum2
    refine hsum2.congr_fun fun k => ?_
    rw [Function.comp_apply, if_pos (dvd_mul_right 121 k), one_mul, pow_mul, hr121, smul_eq_mul]
  have hT1_norm : Summable (fun n : ℕ => ‖((f17Z (121 * n) : ℤ) : ℂ) * x ^ n‖) := by
    have hn_r := (hasSum_F_fun_and_norm τd).2.comp_injective h121inj
    refine hn_r.congr fun k => ?_
    change ‖((f17Z (121 * k) : ℤ) : ℂ) * r ^ (121 * k)‖ = _
    rw [pow_mul, hr121]
  -- Term 2: (-11^6 / G11) * ∑ a ∈ Ico 1 11, (a/11) * F_fun (τ + a / 11)
  have ha_sum : ∀ a ∈ Finset.Ico (1 : ℕ) 11,
      HasSum (fun n : ℕ => ((f17Z n : ℤ) : ℂ) * ((jacobiSym (a : ℤ) 11 : ℂ) *
          Complex.exp (2 * ↑Real.pi * Complex.I * ((a * n : ℕ) : ℂ) / 11)) * x ^ n)
        ((jacobiSym (a : ℤ) 11 : ℂ) *
          F_fun (matAct (mat11Shift a) (det_mat11Shift a) τ)) := by
    intro a _
    have hq : Function.Periodic.qParam (1 : ℝ)
        (matAct (mat11Shift a) (det_mat11Shift a) τ : ℂ) =
        Complex.exp (2 * ↑Real.pi * Complex.I * (a : ℂ) / 11) * x := by
      simp only [x, Function.Periodic.qParam, Complex.ofReal_one, div_one,
        matAct_mat11Shift_coe, ← Complex.exp_add]
      congr 1; push_cast; ring
    have h1 := ((hasSum_F_fun_and_norm (matAct (mat11Shift a) (det_mat11Shift a) τ)).1.const_smul
      (jacobiSym (a : ℤ) 11 : ℂ))
    refine h1.congr_fun fun n => ?_
    rw [smul_eq_mul, smul_eq_mul, hq, mul_pow, ← Complex.exp_nat_mul]
    have hex : (n : ℂ) * (2 * ↑Real.pi * Complex.I * (a : ℂ) / 11) =
        2 * ↑Real.pi * Complex.I * ((a * n : ℕ) : ℂ) / 11 := by push_cast; ring
    rw [hex]; ring
  have hT2 : HasSum (fun n : ℕ => ((-11 ^ 6 * jacobiSym (n : ℤ) 11 * f17Z n : ℤ) : ℂ) • x ^ n)
      ((-((11 : ℂ) ^ 6) / G11) * ∑ a ∈ Finset.Ico (1 : ℕ) 11,
        (jacobiSym (a : ℤ) 11 : ℂ) * F_fun (matAct (mat11Shift a) (det_mat11Shift a) τ)) := by
    have hsum1 := (hasSum_sum ha_sum).const_smul (-((11 : ℂ) ^ 6) / G11)
    refine hsum1.congr_fun fun n => ?_
    simp only [smul_eq_mul]
    have hfact : ∑ a ∈ Finset.Ico (1 : ℕ) 11, ((f17Z n : ℤ) : ℂ) * ((jacobiSym (a : ℤ) 11 : ℂ) *
          Complex.exp (2 * ↑Real.pi * Complex.I * ((a * n : ℕ) : ℂ) / 11)) * x ^ n =
        (((f17Z n : ℤ) : ℂ) * x ^ n) *
          ∑ a ∈ Finset.Ico (1 : ℕ) 11, (jacobiSym (a : ℤ) 11 : ℂ) *
            Complex.exp (2 * ↑Real.pi * Complex.I * ((a * n : ℕ) : ℂ) / 11) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [hfact, G11_mul_orth n]
    field_simp [G11_ne_zero]
    push_cast; ring
  have hT2_norm : Summable (fun n : ℕ =>
      ‖((-11 ^ 6 * jacobiSym (n : ℤ) 11 * f17Z n : ℤ) : ℂ) * x ^ n‖) := by
    have hn_x := (hasSum_F_fun_and_norm τ).2.mul_left ((11 : ℝ) ^ 6)
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hn_x
    have hjac_bd : ‖(jacobiSym (n : ℤ) 11 : ℂ)‖ ≤ 1 := by
      rw [jacobiSym_11_eval]; split_ifs <;> norm_num
    have hsplit : ((-11 ^ 6 * jacobiSym (n : ℤ) 11 * f17Z n : ℤ) : ℂ) * x ^ n =
        ((-11 ^ 6 : ℤ) : ℂ) * ((jacobiSym (n : ℤ) 11 : ℂ) * (((f17Z n : ℤ) : ℂ) * x ^ n)) := by
      push_cast; ring
    have hc11 : ‖((-11 ^ 6 : ℤ) : ℂ)‖ = (11 : ℝ) ^ 6 := by norm_num
    calc ‖((-11 ^ 6 * jacobiSym (n : ℤ) 11 * f17Z n : ℤ) : ℂ) * x ^ n‖
        = 11 ^ 6 * ‖(jacobiSym (n : ℤ) 11 : ℂ)‖ * ‖((f17Z n : ℤ) : ℂ) * x ^ n‖ := by
          rw [hsplit, norm_mul, norm_mul, hc11, mul_assoc]
      _ ≤ 11 ^ 6 * 1 * ‖((f17Z n : ℤ) : ℂ) * x ^ n‖ := by gcongr
      _ = 11 ^ 6 * ‖((f17Z n : ℤ) : ℂ) * x ^ n‖ := by ring
  -- Term 3: 11^13 * F_fun (121 * τ)
  let τ121 : ℍ := matAct mat121Mul det_mat121Mul τ
  have hq121 : Function.Periodic.qParam (1 : ℝ) (τ121 : ℂ) = x ^ 121 := by
    simp only [τ121, x, Function.Periodic.qParam, Complex.ofReal_one, div_one,
      matAct_mat121Mul_coe, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have hT3_k : HasSum (fun k : ℕ => ((11 ^ 13 * f17Z k : ℤ) : ℂ) • x ^ (121 * k))
      ((11 : ℂ) ^ 13 * F_fun τ121) := by
    have h1 := ((hasSum_F_fun_and_norm τ121).1.const_smul ((11 : ℂ) ^ 13))
    refine h1.congr_fun fun k => ?_
    rw [smul_eq_mul, smul_eq_mul, hq121, pow_mul]
    push_cast; ring
  have hT3 : HasSum (fun n : ℕ => ((if 121 ∣ n then 11 ^ 13 * f17Z (n / 121) else 0 : ℤ) : ℂ) • x ^ n)
      ((11 : ℂ) ^ 13 * F_fun τ121) := by
    have hsupp : ∀ n ∉ Set.range (fun k : ℕ => 121 * k),
        ((if 121 ∣ n then 11 ^ 13 * f17Z (n / 121) else 0 : ℤ) : ℂ) • x ^ n = 0 := by
      intro n hn
      rw [if_neg (fun h => hn (by rcases h with ⟨k, rfl⟩; exact ⟨k, rfl⟩))]
      simp
    rw [← h121inj.hasSum_iff hsupp]
    refine hT3_k.congr_fun fun k => ?_
    rw [Function.comp_apply, if_pos (dvd_mul_right 121 k), show 121 * k / 121 = k by omega]
  have hT3_norm : Summable (fun n : ℕ =>
      ‖((if 121 ∣ n then 11 ^ 13 * f17Z (n / 121) else 0 : ℤ) : ℂ) * x ^ n‖) := by
    have hsupp : ∀ n ∉ Set.range (fun k : ℕ => 121 * k),
        ‖((if 121 ∣ n then 11 ^ 13 * f17Z (n / 121) else 0 : ℤ) : ℂ) * x ^ n‖ = 0 := by
      intro n hn
      rw [if_neg (fun h => hn (by rcases h with ⟨k, rfl⟩; exact ⟨k, rfl⟩))]
      simp
    rw [← h121inj.summable_iff hsupp]
    have hsn := (hasSum_F_fun_and_norm τ121).2.mul_left ((11 : ℝ) ^ 13)
    refine hsn.congr fun k => ?_
    have hc13 : ‖((11 ^ 13 : ℤ) : ℂ)‖ = (11 : ℝ) ^ 13 := by norm_num
    rw [Function.comp_apply, if_pos (dvd_mul_right 121 k), show 121 * k / 121 = k by omega,
      hq121, pow_mul, Int.cast_mul, mul_assoc]
    simp only [norm_mul, hc13]
  refine ⟨?_, ?_⟩
  · dsimp only [TF_fun]
    refine ((hT1.add hT2).add hT3).congr_fun fun n => ?_
    simp only [tf17Z, smul_eq_mul]
    push_cast; ring
  · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      ((hT1_norm.add hT2_norm).add hT3_norm)
    have hsplit : ((tf17Z n : ℤ) : ℂ) * x ^ n =
        ((f17Z (121 * n) : ℤ) : ℂ) * x ^ n +
        ((-11 ^ 6 * jacobiSym (n : ℤ) 11 * f17Z n : ℤ) : ℂ) * x ^ n +
        ((if 121 ∣ n then 11 ^ 13 * f17Z (n / 121) else 0 : ℤ) : ℂ) * x ^ n := by
      simp only [tf17Z]; push_cast; ring
    rw [hsplit]
    calc ‖_ + _ + _‖ ≤ ‖_ + _‖ + ‖_‖ := norm_add_le _ _
      _ ≤ (‖_‖ + ‖_‖) + ‖_‖ := by gcongr; exact norm_add_le _ _

private lemma qExpansion_coeff_B_TF17 (n : ℕ) :
    PowerSeries.coeff n (qExpansion 1 B_TF17) = (btf17Z n : ℂ) := by
  symm
  refine ModularFormClass.qExpansion_coeff_unique (F := ModularForm Γ₀4 8)
    (c := fun k => (btf17Z k : ℂ)) (f := B_TF17)
    one_pos one_mem_strictPeriods_Gamma04 (fun τ => ?_) n
  obtain ⟨hTF, hTFn⟩ := hasSum_TF_fun_and_norm τ
  exact (hasSum_intCauchyMul (B_fun_hasSum τ) hTF
    (summable_norm_linear_qParam norm_bZ_le (norm_qParam_lt_one τ)) hTFn).1

end

private def a484_1_c : List (List ℤ) := [[1, 2, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0], [2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 2]]
private def a484_2_c : List (List ℤ) := [[1, 4, 4, 0, 4, 8, 0, 0, 4, 4, 8, 0, 0, 8, 0, 0], [4, 8, 4, 0, 8, 0, 0, 0, 0, 12, 8, 0, 0, 8, 0, 0], [4, 0, 8, 0, 4, 8, 0, 0, 8, 8, 0, 0, 0, 8, 0, 0], [0, 4, 12, 0, 8, 8, 0, 0, 0, 0, 8, 0, 0, 8, 0, 0], [4, 16, 0, 0, 8, 0, 0, 0, 4, 8, 8, 0, 0, 0, 0, 0], [8, 4, 8, 0, 0, 16, 0, 0, 0, 8, 8, 0, 0, 0, 0, 0], [0, 8, 4, 0, 12, 8, 0, 0, 8, 0, 8, 0, 0, 8, 0, 0], [0, 8, 0, 0, 8, 8, 0, 0, 0, 4, 8, 0, 0, 16, 0, 0], [4, 0, 16, 0, 0, 0, 0, 0, 8, 8, 0, 0, 0, 0, 0, 0], [4, 16, 8, 0, 8, 8, 0, 0, 0, 8, 0, 0, 0, 8, 0, 0], [8, 0, 4, 0, 8, 0, 0, 0, 0, 12, 16, 0, 0, 8, 0, 0], [0, 0, 8, 0, 8, 8, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0], [0, 8, 8, 0, 4, 8, 0, 0, 12, 0, 8, 0, 0, 16, 0, 0], [8, 0, 0, 0, 8, 0, 0, 0, 0, 0, 8, 0, 0, 16, 0, 0], [0, 12, 8, 0, 0, 8, 0, 0, 8, 8, 8, 0, 0, 0, 0, 0], [0, 8, 4, 0, 8, 8, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0], [4, 8, 0, 0, 16, 8, 0, 0, 0, 16, 0, 0, 0, 8, 0, 0], [8, 0, 8, 0, 0, 8, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0], [4, 12, 16, 0, 8, 8, 0, 0, 8, 0, 8, 0, 0, 0, 0, 0], [0, 16, 8, 0, 0, 0, 0, 0, 0, 8, 8, 0, 0, 8, 0, 0], [8, 0, 0, 0, 4, 24, 0, 0, 8, 0, 0, 0, 0, 8, 0, 0], [0, 8, 12, 0, 16, 0, 0, 0, 0, 0, 8, 0, 0, 8, 0, 0], [0, 8, 0, 0, 8, 0, 0, 0, 8, 4, 8, 0, 0, 16, 0, 0], [0, 8, 16, 0, 0, 8, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0], [0, 0, 8, 0, 8, 8, 0, 0, 4, 0, 8, 0, 0, 8, 0, 0], [12, 8, 0, 0, 8, 8, 0, 0, 0, 8, 16, 0, 0, 0, 0, 0], [8, 0, 0, 0, 0, 8, 0, 0, 8, 24, 0, 0, 0, 0, 0, 0], [0, 8, 0, 0, 8, 0, 0, 0, 0, 4, 16, 0, 0, 16, 0, 0], [0, 8, 12, 0, 8, 0, 0, 0, 0, 8, 8, 0, 0, 8, 0, 0], [8, 0, 8, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0], [0, 16, 8, 0, 4]]
private def a484_3_c : List (List ℤ) := [[1, 6, 12, 8, 6, 24, 24, 0, 12, 30, 24, 24, 8, 24, 48, 0], [6, 48, 36, 24, 24, 48, 24, 0, 24, 30, 72, 32, 0, 72, 48, 0], [12, 48, 48, 48, 30, 24, 72, 0, 24, 96, 48, 24, 24, 72, 48, 0], [8, 54, 84, 48, 24, 72, 96, 0, 48, 48, 24, 72, 0, 72, 96, 0], [6, 96, 96, 24, 48, 96, 48, 0, 36, 48, 120, 56, 24, 96, 48, 0], [24, 102, 48, 72, 48, 48, 120, 0, 24, 144, 120, 48, 0, 48, 96, 0], [24, 48, 108, 72, 30, 168, 48, 0, 72, 96, 72, 72, 32, 72, 144, 0], [0, 96, 96, 48, 72, 120, 72, 0, 48, 78, 120, 48, 0, 144, 144, 0], [12, 144, 48, 120, 48, 48, 168, 0, 48, 96, 96, 72, 48, 96, 48, 0], [30, 96, 192, 56, 24, 168, 120, 0, 72, 144, 96, 96, 0, 72, 96, 0], [24, 192, 108, 24, 96, 96, 120, 0, 48, 78, 144, 120, 24, 168, 144, 0], [24, 48, 96, 120, 72, 120, 144, 0, 48, 192, 144, 48, 0, 192, 48, 0], [8, 48, 240, 96, 54, 120, 120, 0, 84, 144, 72, 96, 48, 96, 240, 0], [24, 240, 96, 72, 72, 96, 72, 0, 96, 96, 120, 96, 0, 192, 144, 0], [48, 150, 96, 120, 48, 120, 240, 0, 24, 144, 216, 48, 72, 144, 96, 0], [0, 144, 132, 104, 72, 168, 144, 0, 96, 144, 144, 168, 0, 48, 192, 0], [6, 192, 96, 96, 96, 216, 72, 0, 96, 96, 240, 48, 24, 264, 192, 0], [48, 96, 144, 120, 96, 72, 168, 0, 48, 240, 96, 72, 0, 192, 144, 0], [36, 102, 240, 96, 48, 216, 168, 0, 120, 192, 72, 192, 56, 96, 144, 0], [24, 192, 240, 72, 96, 144, 96, 0, 48, 96, 312, 144, 0, 120, 144, 0], [24, 240, 96, 96, 102, 168, 264, 0, 48, 288, 96, 72, 72, 120, 144, 0], [48, 96, 180, 144, 48, 336, 216, 0, 120, 96, 120, 120, 0, 168, 240, 0], [24, 192, 192, 96, 144, 96, 72, 0, 120, 126, 216, 104, 48, 240, 144, 0], [0, 288, 144, 192, 48, 120, 336, 0, 96, 192, 192, 72, 0, 240, 96, 0], [24, 96, 240, 120, 48, 264, 192, 0, 108, 144, 120, 192, 72, 72, 240, 0], [30, 240, 192, 48, 168, 216, 192, 0, 48, 192, 192, 144, 0, 240, 240, 0], [72, 144, 96, 216, 96, 120, 120, 0, 72, 336, 288, 48, 72, 192, 144, 0], [32, 144, 288, 96, 72, 240, 96, 0, 144, 270, 96, 120, 0, 96, 384, 0], [0, 240, 252, 144, 96, 144, 168, 0, 96, 96, 312, 192, 48, 360, 96, 0], [72, 192, 96, 168, 120, 192, 240, 0, 72, 144, 240, 120, 0, 216, 96, 0], [48, 192, 240, 96, 78]]
private def a484_4_c : List (List ℤ) := [[1, 8, 24, 32, 24, 48, 96, 64, 24, 104, 144, 96, 96, 112, 192, 192], [24, 144, 312, 160, 144, 256, 288, 192, 96, 248, 336, 320, 192, 240, 576, 256], [24, 384, 432, 384, 312, 304, 480, 448, 144, 336, 768, 352, 288, 624, 576, 384], [96, 456, 744, 576, 336, 432, 960, 576, 192, 640, 720, 480, 576, 496, 768, 832], [24, 672, 1152, 544, 432, 768, 1152, 576, 312, 592, 912, 992, 480, 768, 1344, 640], [144, 968, 1008, 672, 768, 864, 1056, 960, 288, 720, 1872, 896, 576, 1024, 1152, 960], [96, 784, 1368, 1248, 744, 816, 1728, 832, 336, 1536, 1296, 864, 960, 880, 1728, 1216], [192, 912, 1920, 1152, 720, 1456, 1440, 1152, 576, 1064, 1488, 1344, 768, 1248, 2496, 1024], [24, 1408, 2016, 1056, 1152, 1280, 1632, 1920, 432, 1104, 2304, 1120, 1152, 1536, 1728, 1344], [312, 1440, 1776, 1824, 912, 1200, 2976, 1216, 480, 1872, 2304, 1536, 1344, 1264, 1920, 1728], [144, 1536, 2904, 1312, 1008, 2304, 2016, 1344, 768, 1464, 2592, 2080, 1056, 1392, 2880, 1984], [288, 1920, 2160, 1440, 1872, 1456, 2688, 1984, 576, 1824, 3072, 1728, 1152, 2560, 2880, 1536], [96, 1552, 2352, 2688, 1368, 1584, 3744, 1600, 744, 2176, 2448, 1920, 1728, 2016, 2496, 2496], [336, 1920, 4608, 1696, 1296, 2304, 2592, 2112, 960, 2048, 2640, 2368, 1728, 2016, 3648, 1792], [192, 3224, 2736, 1824, 1920, 1840, 3456, 3072, 720, 1872, 4368, 2304, 1440, 2560, 3456, 1920], [576, 1936, 3192, 2912, 1488, 2736, 4032, 2240, 768, 2688, 3744, 2016, 2496, 2304, 3072, 3456], [24, 2064, 4224, 2432, 2016, 3120, 3168, 2112, 1152, 2592, 3840, 2880, 1632, 2160, 5760, 2176], [432, 3584, 3312, 2976, 2304, 2224, 3360, 3328, 1152, 2256, 4608, 2272, 1728, 3840, 4032, 2688], [312, 2456, 4320, 3136, 1776, 2352, 5472, 2880, 912, 3840, 3600, 2688, 2976, 2816, 3648, 3264], [480, 2976, 5616, 2464, 2304, 3328, 4608, 2496, 1344, 2512, 3792, 4992, 1920, 2544, 5184, 2880], [144, 3456, 4608, 2880, 2904, 3472, 3936, 3520, 1008, 3072, 6912, 2656, 2016, 3952, 4032, 3264], [768, 2704, 4392, 3648, 2592, 3072, 6240, 3200, 1056, 4608, 4176, 2784, 2880, 2800, 5952, 4480], [288, 2832, 5760, 3456, 2160, 4608, 4320, 2880, 1872, 3048, 4368, 4256, 2688, 3552, 5952, 2944], [576, 4368, 5472, 3456, 3072, 2992, 5184, 4992, 1152, 3360, 7680, 3040, 2880, 4096, 4608, 3072], [96, 4608, 4656, 4576, 2352, 3120, 8064, 3456, 1368, 4224, 4752, 3840, 3744, 3184, 4800, 5120], [744, 3216, 6528, 3584, 2448, 5808, 5760, 3648, 1728, 3280, 6048, 4416, 2496, 3840, 7488, 4032], [336, 4480, 5760, 3360, 4608, 3376, 5088, 4992, 1296, 4464, 6912, 3968, 2592, 5376, 6336, 3456], [960, 3472, 6144, 5760, 2640, 3840, 7104, 3520, 1728, 5928, 6048, 3552, 3648, 4320, 5376, 4800], [192, 3600, 9672, 4032, 2736, 4864, 5472, 5376, 1920, 3664, 5520, 5760, 3456, 3696, 9216, 3712], [720, 6144, 5616, 3744, 4368, 4352, 6912, 5056, 1440, 4224, 7680, 4960, 3456, 5616, 5760, 3840], [576, 4256, 5808, 6144, 3192]]
private def a484_5_c : List (List ℤ) := [[1, 10, 40, 80, 90, 112, 240, 320, 200, 250, 560, 560, 400, 560, 800, 960], [730, 480, 1240, 1520, 752, 1120, 1840, 1600, 1200, 1210, 2000, 2240, 1600, 1680, 2720, 3200], [1480, 1440, 3680, 3040, 2250, 2800, 3280, 4160, 2800, 1920, 4320, 5040, 2800, 3472, 5920, 4480], [2960, 3370, 5240, 6240, 3760, 3920, 6720, 7360, 4000, 3360, 7920, 6800, 4800, 6160, 6720, 8000], [5850, 3840, 8960, 9840, 4320, 6720, 10720, 9280, 6200, 5280, 9840, 10480, 7600, 6720, 11040, 13440], [5872, 6730, 12960, 10320, 7520, 10080, 12400, 12480, 9200, 6240, 14000, 16480, 8000, 10080, 16960, 13760], [8880, 8160, 13480, 17360, 10890, 10640, 16480, 18240, 10000, 8640, 20880, 15760, 11200, 15120, 16480, 19520], [11840, 8640, 21120, 22240, 11280, 14000, 22160, 19840, 13600, 13210, 18480, 21600, 16000, 14112, 24800, 25600], [11720, 12000, 27680, 22320, 12960, 19040, 24080, 26880, 18400, 11520, 24640, 30480, 15200, 20160, 30240, 23360], [18250, 15360, 26560, 28080, 18800, 19600, 29040, 35520, 16400, 14880, 36160, 29120, 20800, 24080, 28480, 33600], [20720, 15360, 33640, 37360, 17280, 24640, 40240, 29120, 21600, 21850, 33440, 38000, 25200, 21840, 38240, 41920], [20720, 18720, 40960, 37680, 23312, 31920, 34080, 39360, 29600, 18240, 43680, 44000, 22400, 31360, 48800, 41600], [23440, 23520, 40160, 43200, 30330, 27440, 46000, 52800, 26200, 23520, 49680, 40640, 31200, 38080, 43680, 49600], [29360, 22560, 49600, 58960, 26320, 33600, 60560, 44480, 33600, 27840, 46640, 55360, 36800, 35840, 50400, 57600], [29600, 30250, 64960, 46000, 30240, 45360, 49760, 59520, 39600, 25440, 62000, 67680, 34000, 39200, 64320, 56960], [35520, 34080, 53720, 60560, 41360, 39312, 67360, 70080, 33600, 33120, 70560, 60240, 40000, 50400, 63360, 64000], [46810, 28800, 63360, 79040, 34560, 52080, 73040, 61120, 44800, 38400, 65120, 69600, 49200, 46480, 76160, 82560], [35040, 35520, 87520, 67760, 45120, 57680, 63440, 80000, 53600, 36000, 75200, 81680, 46400, 53760, 90080, 69120], [45880, 48970, 71840, 86080, 47520, 47600, 84240, 95040, 49200, 40320, 93200, 76160, 52400, 69440, 76640, 83520], [56240, 39360, 92000, 91600, 45120, 66080, 100800, 82880, 55200, 48000, 81840, 94240, 67200, 56560, 84960, 109760], [46832, 47520, 102720, 83520, 60570, 73360, 90960, 89280, 64800, 45120, 98880, 116880, 51600, 70000, 115040, 88640], [58720, 54720, 88440, 105120, 67680, 66080, 101680, 110080, 62000, 52800, 120240, 92400, 62400, 84560, 96800, 116480], [68080, 46080, 114240, 121280, 56160, 73920, 120400, 104640, 70000, 68410, 92720, 105680, 82400, 72800, 121440, 122240], [59200, 59520, 126560, 106880, 67680, 90160, 108320, 120960, 84800, 50880, 120960, 142480, 68800, 86240, 132160, 103040], [70320, 68160, 119520, 126000, 73440, 84560, 123520, 144000, 67400, 61920, 152560, 110720, 86800, 95760, 106400, 136960], [88330, 61920, 121920, 143840, 71440, 94192, 155520, 118720, 82400, 75840, 124800, 137760, 91200, 81760, 148000, 157120], [74000, 67680, 145920, 129520, 77760, 117040, 124720, 138880, 104400, 62880, 145600, 156000, 78800, 107520, 161120, 136320], [82880, 78240, 138560, 148160, 101520, 86240, 148800, 170560, 82400, 84250, 165440, 136560, 97600, 123200, 140800, 141120], [93760, 73440, 162440, 179360, 77760, 101920, 182160, 143360, 105600, 86400, 134000, 174720, 111200, 102480, 153920, 179840], [88080, 80640, 194560, 141200, 94000, 134400, 148960, 177600, 110800, 73440, 171360, 183920, 99200, 121520, 189760, 153600], [100640, 96960, 147040, 162240, 118890]]
private def a484_6_c : List (List ℤ) := [[1, 12, 60, 160, 252, 312, 544, 960, 1020, 876, 1560, 2400, 2080, 2040, 3264, 4160], [4092, 3480, 4380, 7200, 6552, 4608, 8160, 10560, 8224, 7812, 10200, 13120, 12480, 10104, 14144, 19200], [16380, 11520, 17400, 24960, 18396, 16440, 24480, 27200, 26520, 20184, 23040, 36960, 31200, 22776, 35904, 44160], [32800, 28236, 39060, 46400, 42840, 33720, 44608, 62400, 49344, 34560, 50520, 69600, 54080, 44664, 65280, 70080], [65532, 53040, 57600, 89760, 73080, 50688, 84864, 100800, 74460, 63960, 82200, 104160, 93600, 69120, 92480, 124800], [106392, 70860, 100920, 137760, 96768, 90480, 125664, 134720, 123360, 95064, 113880, 163200, 137280, 92160, 150144, 187200], [131104, 112920, 141180, 175200, 164052, 122424, 157760, 212160, 173400, 119808, 168600, 228960, 170560, 142584, 212160, 219200], [196800, 153240, 172800, 274560, 212184, 148920, 236640, 278400, 213824, 174252, 223320, 269120, 249600, 195312, 238272, 322560], [262140, 177408, 265200, 343200, 241920, 207360, 305184, 341120, 295800, 225240, 253440, 386400, 324480, 211968, 342720, 408000], [298716, 262704, 319800, 376480, 345240, 266424, 354144, 456000, 370080, 254040, 345600, 499200, 353600, 295800, 424320, 449600], [425880, 304128, 354300, 531360, 423864, 299520, 468384, 557760, 391680, 344772, 452400, 525600, 480480, 359160, 458048, 624960], [492000, 334080, 475320, 640800, 478296, 393144, 554880, 595520, 542784, 427440, 460800, 696000, 574080, 377856, 636480, 729600], [524320, 447000, 564600, 707200, 592956, 465720, 595680, 792000, 664020, 430848, 612120, 808320, 603200, 524784, 721344, 770880], [695640, 518400, 599040, 890400, 708120, 483840, 778464, 960960, 674368, 552960, 712920, 852800, 811200, 591600, 745280, 994560], [786624, 570276, 766200, 1030560, 725760, 629304, 933504, 921600, 858840, 651480, 744600, 1148160, 904800, 599040, 946560, 1142400], [852800, 696984, 871260, 1062880, 937944, 734136, 915008, 1224000, 986880, 661248, 976560, 1260000, 911040, 760320, 1096704, 1206400], [1048572, 792600, 887040, 1315200, 1113840, 737592, 1166880, 1383360, 979200, 876720, 1036800, 1267520, 1166880, 868344, 1159808, 1468800], [1186680, 783360, 1126200, 1562400, 1064448, 920760, 1313760, 1401600, 1282944, 947544, 1059840, 1601760, 1310400, 898560, 1387200, 1614720], [1195740, 1005732, 1313520, 1505600, 1343160, 1030200, 1280032, 1809600, 1397400, 944640, 1332120, 1795200, 1354080, 1064448, 1550400, 1632320], [1476000, 1161264, 1270200, 1884960, 1451520, 1018368, 1697280, 1934400, 1398080, 1175640, 1479000, 1822080, 1622400, 1205880, 1528640, 2020800], [1703832, 1099008, 1520640, 2088000, 1488060, 1328040, 1806624, 1901120, 1715640, 1271808, 1497600, 2191200, 1790880, 1200120, 1896384, 2333760], [1571328, 1362840, 1723860, 2043200, 1900080, 1382400, 1787040, 2305920, 1899744, 1317888, 1795800, 2408160, 1751360, 1461624, 2124864, 2230400], [1966560, 1495320, 1670400, 2620800, 1996344, 1336320, 2178720, 2577600, 1935960, 1559532, 1965720, 2323360, 2121600, 1662960, 2024768, 2693760], [2164800, 1473432, 2137200, 2697600, 1935360, 1669560, 2366400, 2604160, 2269824, 1717680, 1889280, 2872800, 2433600, 1548288, 2480640, 2933760], [2097184, 1797120, 2235000, 2698080, 2371320, 1815864, 2404480, 3062400, 2400060, 1647360, 2328600, 3244800, 2277600, 1891320, 2692800, 2764800], [2663892, 1929624, 2154240, 3264000, 2570904, 1842360, 2748288, 3288000, 2384960, 2007384, 2623920, 3003200, 2758080, 2004480, 2620992, 3581760], [2784600, 1854720, 2592000, 3511200, 2515968, 2126904, 3027360, 3223680, 2866200, 2265480, 2419200, 3573120, 2976480, 1958400, 3267264, 3715200], [2689600, 2249880, 2764800, 3502720, 2994264, 2280960, 2899520, 3854400, 3207360, 2061228, 2958000, 3924960, 2849600, 2471664, 3381504, 3552320], [3145920, 2419224, 2851380, 4036800, 3218040, 2188800, 3503904, 4243200, 2937600, 2506200, 3146520, 3804800, 3569280, 2550264, 3133440, 4287360], [3445464, 2396160, 3257400, 4361760, 3127320, 2585088, 3903744, 3944000, 3577440, 2661120, 2995200, 4687200, 3619200, 2461560, 3884160, 4588800], [3408704, 2794800, 3484920, 4055040, 3659292]]
private def a484_7_c : List (List ℤ) := [[1, 14, 84, 280, 574, 840, 1288, 2368, 3444, 3542, 4424, 7560, 9240, 8456, 11088, 16576], [18494, 17808, 19740, 27720, 34440, 29456, 31304, 49728, 52808, 43414, 52248, 68320, 74048, 68376, 71120, 99456], [110964, 89936, 94864, 136080, 145222, 114632, 132888, 182336, 181384, 163296, 163856, 209160, 249480, 197400, 201040, 298368], [295960, 235998, 264684, 337680, 346696, 303576, 314272, 414400, 454608, 350672, 352520, 506520, 518336, 409752, 452256, 599104], [591934, 510048, 517216, 632520, 730128, 577696, 570640, 845376, 809340, 631120, 711144, 882280, 914760, 774816, 767312, 1027712], [1109640, 860846, 843472, 1171800, 1207696, 925456, 1033704, 1342656, 1283464, 1132656, 1119272, 1386000, 1555008, 1190672, 1208480, 1740480], [1701448, 1282960, 1415988, 1776600, 1779974, 1556856, 1499792, 1972544, 2142168, 1634080, 1620696, 2199960, 2254560, 1737624, 1909488, 2502976], [2367808, 2013984, 2014432, 2474640, 2803416, 2139368, 2099160, 3083136, 2915920, 2256422, 2451624, 2998800, 3110016, 2625840, 2605680, 3315200], [3551604, 2764272, 2674000, 3727080, 3687376, 2817808, 3138744, 4044544, 3889424, 3257184, 3217312, 4014360, 4490640, 3424288, 3313744, 4823616], [4678982, 3540320, 3905664, 4692520, 4699912, 4088952, 3994088, 5188288, 5448408, 4184880, 4133024, 5594400, 5701696, 4280472, 4650912, 6149696], [5844104, 4976832, 4796148, 5833800, 6695136, 5039776, 5001640, 7111104, 6718096, 5195750, 5636400, 7013160, 6902280, 5883192, 5828592, 7461568], [7990920, 5947088, 5868128, 8081640, 8093400, 6207208, 6655152, 8569792, 8242640, 7004928, 6862128, 8280720, 9330048, 7187264, 6902224, 10045056], [9471000, 7132048, 7959504, 9626400, 9675918, 8084328, 7919912, 10393152, 10852044, 8355312, 8031576, 10916640, 11143440, 8372000, 9243024, 11686080], [11170376, 9581712, 9219616, 11332440, 12446616, 9507232, 9367512, 13476288, 12885152, 9603104, 10408104, 12892320, 12958400, 10944192, 10572912, 13592320], [14647248, 10983742, 10753568, 14492520, 14377552, 11166568, 12090960, 15614592, 14453320, 12309360, 12278280, 14691600, 16715160, 12447792, 12094880, 17603712], [16574656, 12705840, 13518204, 16602040, 16799832, 14077560, 13783728, 17454528, 18542496, 14212464, 13829424, 18922680, 18734144, 14024080, 15489600, 19891200], [18942014, 15806784, 15346912, 18980640, 20911968, 16068360, 15381912, 22029504, 21205856, 15953504, 17456208, 20779920, 20873160, 17995992, 17353280, 22510208], [23524368, 17638432, 17432688, 23443560, 23685536, 17614296, 19211640, 25162368, 23396240, 19976208, 19100704, 23367960, 26435136, 19898816, 19480944, 27449856], [26076540, 19873966, 21548688, 26197920, 25875920, 21952392, 21585592, 27433280, 29156904, 21944384, 21127512, 29332800, 29115240, 22040480, 23515632, 30218048], [29300040, 24312960, 24000592, 28629720, 31767456, 24361008, 23516192, 34163136, 31459792, 24014816, 26521320, 31978800, 32136832, 26517288, 25932144, 33632704], [35516040, 27004432, 25717664, 34745760, 35294686, 26644856, 28971096, 36748992, 34582352, 29723232, 28473760, 34859160, 38669400, 29001896, 28698096, 40826688], [38911376, 28768544, 31202892, 38631600, 37943696, 32601072, 31228680, 39801344, 42381864, 31806880, 31314472, 41648040, 41985216, 32062520, 34383888, 44489984], [41352584, 34910400, 34280960, 41479200, 46438896, 34476064, 33429144, 48683712, 45890152, 34670454, 37222920, 45128440, 45738000, 38129616, 37176048, 47241600], [49723968, 38374560, 36810480, 50137920, 48817552, 37095016, 41054832, 51816576, 49547680, 41150592, 39980864, 48890520, 54425280, 41424208, 39335072, 56590464], [54457928, 40490912, 44118480, 52917480, 52601360, 45003672, 43512896, 56325248, 58055508, 43826160, 43132264, 58363200, 58627800, 43460760, 47192208, 61198592], [57349894, 48507984, 46640384, 56180880, 63831096, 47961480, 46715200, 65591232, 61491472, 47681536, 50869056, 62460720, 61681984, 51661008, 50863120, 64464064], [69019608, 50823024, 49483616, 68108040, 66997280, 50884456, 54206376, 70116480, 66448536, 56113008, 54799584, 65010960, 72598680, 55369664, 53556720, 76879488], [72214240, 54092976, 59291232, 71074080, 71242584, 59604048, 57359008, 75238464, 78289008, 59707494, 56645792, 76605480, 78268736, 58005920, 63799680, 80277568], [75768128, 64340304, 62200740, 76129200, 82573344, 62777904, 61824056, 87521280, 82591712, 61560800, 67130280, 82393920, 81663120, 69238008, 65697184, 83907712], [90324696, 67530176, 65552480, 87930360, 87714088, 66980032, 71670480, 92378048, 86065560, 72152304, 71395408, 85959720, 96410496, 71340360, 68843936, 100649472], [93949520, 71505280, 76102992, 91879200, 92513302]]
private def a484_8_c : List (List ℤ) := [[1, 16, 112, 448, 1136, 2016, 3136, 5504, 9328, 12112, 14112, 21312, 31808, 35168, 38528, 56448], [74864, 78624, 84784, 109760, 143136, 154112, 149184, 194688, 261184, 252016, 246176, 327040, 390784, 390240, 395136, 476672], [599152, 596736, 550368, 693504, 859952, 810464, 768320, 984704, 1175328, 1102752, 1078784, 1272128, 1513152, 1526112, 1362816, 1661184], [2096192, 1887888, 1764112, 2201472, 2496928, 2382048, 2289280, 2685312, 3208832, 3073280, 2731680, 3286080, 4007808, 3631712, 3336704, 4166528], [4793456, 4431168, 4177152, 4812224, 5582304, 5451264, 4854528, 5726592, 7061296, 6224288, 5673248, 7056448, 7792960, 7331328, 6892928, 7888640], [9432864, 8830096, 7719264, 9148608, 10941952, 9906624, 8904896, 10926720, 12424896, 11279520, 10682784, 12097792, 13822848, 13346816, 11628288, 13829760], [16776256, 14602784, 13215216, 16133184, 17893136, 16484832, 15410304, 17483648, 20502944, 19418112, 16674336, 19600704, 23219840, 20720480, 18797184, 22692992], [25753216, 23086368, 21512960, 24530688, 27707040, 26622176, 23002560, 27046656, 32909184, 28366288, 25421984, 30877056, 33843712, 31502016, 29165696, 32774144], [38347888, 35619584, 31018176, 35969472, 42368256, 37757440, 33685568, 41207040, 45837792, 41141664, 38158848, 42969920, 49238784, 46513152, 40086144, 46843776], [56672048, 49170240, 43570016, 52860864, 57542944, 52927200, 49395136, 55087232, 63990080, 59518368, 51319296, 60060672, 69913984, 61918304, 55220480, 66697344], [75493152, 66972672, 61810672, 69291968, 78295392, 75188736, 64040256, 74519424, 89847296, 77264112, 69346368, 83088320, 90321088, 82843488, 76487040, 86693504], [99718848, 92010240, 78956640, 91765440, 108353952, 94875872, 84684544, 101687936, 113503104, 102118464, 93427712, 104727168, 117944064, 112501760, 96808320, 111485952], [134216768, 115024928, 102219488, 124072704, 134040048, 122325984, 112932288, 126089600, 146925328, 134742272, 115393824, 134242560, 156304512, 138946752, 122385536, 147378816], [164551072, 146200320, 135926784, 150302912, 169125408, 160344576, 137204928, 160288128, 190664320, 163975168, 145043360, 174280064, 190657152, 172815552, 158850944, 177433088], [206108288, 190776112, 161604576, 187153344, 218202880, 192143840, 171714816, 205277184, 227509920, 202389408, 186355232, 209309184, 233311680, 220881920, 189326592, 218430720], [264120192, 223960352, 198564016, 238412608, 257851552, 237873888, 216139392, 241252480, 277899776, 256161024, 220514112, 253012032, 295823488, 259324416, 229419008, 277385472], [306783344, 271593504, 249337088, 278799616, 314612928, 295411680, 251786304, 291063168, 347897088, 300138048, 264302080, 315826560, 341667904, 311441760, 288449280, 318440192], [367881696, 338738176, 287991648, 335685312, 387039744, 340062944, 300789440, 360840704, 404312832, 355008672, 325592064, 362643008, 406588032, 387233280, 327906432, 379346688], [453558064, 386279728, 344191680, 408877952, 441924448, 402460128, 370026048, 414046080, 472500512, 435617280, 370490400, 427924224, 501007808, 437612032, 385610624, 461575296], [513567040, 457595712, 416628576, 462951104, 520524288, 489542144, 420424704, 481283712, 574082432, 490628768, 433428128, 524982528, 560093440, 509680224, 466881408, 519799680], [603975456, 548819712, 468808704, 539360640, 626936816, 553931168, 485043776, 580173440, 642904416, 571447296, 526321152, 580235072, 649551168, 613521248, 521635968, 606340224], [721090048, 612364064, 540848784, 646418304, 703370304, 634927104, 581618240, 647545600, 741650624, 686859264, 579904416, 668510784, 775797120, 680136800, 606854528, 718833920], [798070464, 703791648, 644071680, 721550592, 800845920, 757306368, 642358080, 740292480, 889723296, 752843856, 664131104, 794256064, 858943232, 784260288, 711815552, 790893824], [910945152, 834783264, 714829248, 819424512, 947623936, 830321888, 733090176, 882056448, 968470272, 857747520, 787512320, 871039040, 981912960, 917676032, 780401664, 898910208], [1073740864, 923747328, 805174496, 963000896, 1036797664, 941821920, 868508928, 956696832, 1100638704, 1007145216, 856281888, 993968640, 1145456064, 1001132384, 882627200, 1057208320], [1179182864, 1031699232, 943195904, 1047725056, 1170423072, 1112592096, 939697920, 1079538048, 1283458176, 1094686880, 972627264, 1151966592, 1241339008, 1130411520, 1031651712, 1152724608], [1316936096, 1203157760, 1023402240, 1176960960, 1378685952, 1193895392, 1052120384, 1257516288, 1388733984, 1238406624, 1122412032, 1249308928, 1391649984, 1311625728, 1122016896, 1281007872], [1530220160, 1298923808, 1147826176, 1376766720, 1471154080, 1335559680, 1219960448, 1353672320, 1565536896, 1429131216, 1209708864, 1391012928, 1611202432, 1421219520, 1242031616, 1481961600], [1648948864, 1448301600, 1335432784, 1468865664, 1639132128, 1542442496, 1310073408, 1524321792, 1791722240, 1527103904, 1345006880, 1607074560, 1741678848, 1567554912, 1436940288, 1588045568], [1825932960, 1681698816, 1416725856, 1629561024, 1890174496, 1655405056, 1465164288, 1733712512, 1915784640, 1694474496, 1546173440, 1728829760, 1920312576, 1803210336, 1529015040, 1758435840], [2113808256, 1781399872, 1567722464, 1875234816, 2014006448]]
private def a484_9_c : List (List ℤ) := [[1, 18, 144, 672, 2034, 4320, 7392, 12672, 22608, 34802, 44640, 60768, 93984, 125280, 141120, 182400], [262386, 317376, 343536, 421344, 557280, 665280, 703584, 800640, 1068384, 1256562, 1234080, 1421184, 1851264, 2034720, 2057280, 2338560], [2884176, 3273792, 3231936, 3487680, 4428242, 4877280, 4639392, 5165952, 6455520, 6930432, 6670272, 7334496, 8814816, 9568800, 9320256, 9762048], [12065568, 13269330, 12152880, 13202112, 16161120, 16740000, 16124544, 17377920, 20496960, 22178112, 20906208, 21710880, 26378880, 28127520, 25736832, 27580800], [33569010, 34755840, 32540928, 34647264, 40324032, 42768000, 40420800, 41526144, 49880112, 53342784, 48001248, 50815200, 61139808, 61845120, 58257216, 61855488], [71336160, 76168850, 70203456, 71441568, 85821120, 89760960, 81243360, 85281408, 101891808, 104481216, 96221280, 101433024, 116161920, 121279680, 113565312, 114906240], [136903008, 144280512, 127830672, 134650272, 159833682, 160284960, 148939968, 155938176, 178820640, 188423040, 173085984, 173945376, 206030208, 214682400, 191770560, 200720256], [237080448, 240388992, 220552704, 229671360, 262478880, 270730080, 250938144, 253064448, 298478400, 314065458, 275112288, 286791360, 339229440, 337504320, 313072320, 324771840], [369275472, 387729600, 353044800, 354040416, 416030784, 429347520, 383574816, 398108160, 468706752, 471723264, 428635776, 446566176, 505471680, 522080640, 480078144, 479631744], [566754002, 590088960, 517465728, 535072608, 629169120, 625531680, 574813920, 597165696, 672812064, 702594624, 639499392, 637488000, 748800384, 767020320, 680602752, 706124160], [827186400, 832144896, 752300304, 777975264, 881270784, 903588480, 831311712, 825432192, 967237824, 1011321522, 880868160, 911163360, 1063698912, 1050809760, 968054208, 998674560], [1129305312, 1170494784, 1057837824, 1056852576, 1234375200, 1265919840, 1115892288, 1152065664, 1351029312, 1350852480, 1223433024, 1257186240, 1415690496, 1455632640, 1332509760, 1326355200], [1544207136, 1604223936, 1399292352, 1439963520, 1686777138, 1657035360, 1518626400, 1568073600, 1762020720, 1830996672, 1646980128, 1635566976, 1914976704, 1955629440, 1726277184, 1774400640], [2068748640, 2073386304, 1867347840, 1926115488, 2159460000, 2203251840, 2023755552, 2001744000, 2338017408, 2416917888, 2100092256, 2166782592, 2519452800, 2486177280, 2263546560, 2328307200], [2625768000, 2716802642, 2449289088, 2416929120, 2819851584, 2883638880, 2534927040, 2610859776, 3031783776, 3025939392, 2731766880, 2804034240, 3147645600, 3201284160, 2925030528, 2906272512], [3380081280, 3498573888, 3026422512, 3107491104, 3628450080, 3559191840, 3255555648, 3332700288, 3732130944, 3876954048, 3478697280, 3447725472, 3999008640, 4077397440, 3596873472, 3682145280], [4296964338, 4261766400, 3830329344, 3945161088, 4418069760, 4506904800, 4092817824, 4049774208, 4717798656, 4870275840, 4225104576, 4322381760, 5022930528, 4942455840, 4503786240, 4620595968], [5161397184, 5331904896, 4806362304, 4741734240, 5517072000, 5599285920, 4913544096, 5055594240, 5862225600, 5847197760, 5233338240, 5360316192, 6022355328, 6114424320, 5579861184, 5495841792], [6390022704, 6613633170, 5706446400, 5860804224, 6781566528, 6643162080, 6071593248, 6214665600, 6960564576, 7160304384, 6428766240, 6359645952, 7368497760, 7510561920, 6571514304, 6729030528], [7832743776, 7777480320, 6985295040, 7126780320, 7978020480, 8135000640, 7391571840, 7300013184, 8445782592, 8708382720, 7547953248, 7721770560, 8968962816, 8759098080, 7961552064, 8183924352], [9131032800, 9424245312, 8427065472, 8314247808, 9684053618, 9803285280, 8614431648, 8778918528, 10179231552, 10151019648, 9086382720, 9313549344, 10359410976, 10539802080, 9605043648, 9454158720], [10985768640, 11285875584, 9744776496, 9993033024, 11579163840, 11335187520, 10277678688, 10510267392, 11778956640, 12120781440, 10867385952, 10683813600, 12366343296, 12599448480, 11025195840, 11299367424], [13055007456, 12942042624, 11635959168, 11871192960, 13282817472, 13435217280, 12214357920, 12071887488, 13952344800, 14406910578, 12378326112, 12654328992, 14708127168, 14369952960, 13077308352, 13314587904], [14881852800, 15354052608, 13718969280, 13538006784, 15645078720, 15864858720, 13921372224, 14214792960, 16468366464, 16292774016, 14595243264, 14960671776, 16659676800, 16917059520, 15328342656, 15081290496], [17523513696, 18007839360, 15562708416, 15852647520, 18342166464, 17989045920, 16293192960, 16670534400, 18536610384, 19090865856, 17138568672, 16825754880, 19524424224, 19719171360, 17249002560, 17684101632], [20456933202, 20301630912, 18085322112, 18486507456, 20676759840, 20927086560, 19026475776, 18672262272, 21597698496, 22277840256, 19188990720, 19606567488, 22609832832, 22098605760, 20135273280, 20519406720], [22910868000, 23492062656, 20991806208, 20721007584, 23953261440, 24314156640, 21193280352, 21625688832, 25095922848, 24820833600, 22226643840, 22628410560, 25222034592, 25648980480, 23218200000, 22887380736], [26396317056, 27117317952, 23444330112, 23893595520, 27694029600, 26916373440, 24442135680, 25000601472, 27807111360, 28672265522, 25542555264, 25122131424, 29105169792, 29475377280, 25780193280, 26216737152], [30347300736, 30157050816, 26916540240, 27477419328, 30562890624, 30903681600, 28124170272, 27617218560, 31980307968, 32773524480, 28199628000, 28895756544, 33302934720, 32560405920, 29442279552, 30052037376], [33599331360, 34428641280, 30836337408, 30191865120, 34924180320, 35461877760, 30943811520, 31616899200, 36383380128, 36068766912, 32299069632, 32888256480, 36694538496, 37079100000, 33601417344, 33093826560], [38238999360, 39296785536, 33723797184, 34395505536, 39927638034]]
private def a484_10_c : List (List ℤ) := [[1, 20, 180, 960, 3380, 8424, 16320, 28800, 52020, 88660, 129064, 175680, 262080, 386920, 489600, 600960], [840500, 1137960, 1330420, 1563840, 2050344, 2611200, 2986560, 3358080, 4194240, 5318268, 5878440, 6299520, 7862400, 9619560, 10216320, 11082240], [13415220, 15928320, 17163880, 18028800, 21250420, 25502440, 26585280, 27419520, 32826664, 38410920, 39475200, 41025600, 47960640, 55169384, 57087360, 58556160], [67108800, 78384020, 80452188, 80181120, 93590440, 107326440, 107091840, 109975680, 125827200, 141788160, 145415080, 145408320, 164062080, 188258920, 188398080, 186652800], [214774580, 243186768, 240798720, 241813440, 273784680, 304465920, 306489600, 304940160, 339763060, 386225320, 385272360, 375600960, 426928320, 477849600, 466131840, 467400960], [525104424, 578337940, 581054440, 569499840, 629299200, 711044048, 697435200, 678990720, 767545920, 853232040, 834170024, 822585600, 916755840, 1004789760, 995454720, 978963840], [1073741760, 1203985960, 1184688180, 1138582080, 1282320348, 1415341800, 1363079040, 1350610560, 1497591720, 1634611200, 1622219560, 1572955200, 1719768960, 1919810920, 1869586560, 1799195520], [2013264000, 2217286440, 2143503360, 2102158080, 2318195880, 2517377000, 2471941440, 2405433600, 2625594240, 2915175380, 2846883240, 2712731520, 3025451520, 3325727952, 3173097600, 3121735680], [3435868980, 3719654400, 3676004048, 3533999040, 3838725120, 4253644800, 4110828480, 3943499520, 4378893160, 4790986920, 4602808320, 4479612480, 4921862400, 5309091840, 5183982720, 5017772160], [5436794740, 6021508688, 5838641640, 5531904960, 6142974760, 6703010280, 6385216320, 6238627200, 6832416960, 7361929640, 7223961600, 6937482240, 7485528960, 8262865000, 7945816320, 7574862720], [8402122024, 9133977600, 8742306100, 8470941120, 9261406440, 9971128320, 9681497280, 9333555840, 10066483200, 11094505980, 10749864528, 10135247040, 11199988800, 12182446440, 11542842240, 11268028800], [12280910400, 13183687680, 12900054760, 12319508160, 13297454504, 14596240360, 13983955200, 13292008320, 14671451520, 15955671888, 15190056960, 14673144960, 15985831680, 17134694400, 16642385280, 15970360320], [17179869120, 18869591080, 18201669480, 17164619520, 18887091380, 20483960040, 19355895360, 18818870400, 20513309148, 21924418560, 21394337320, 20369721600, 21889445760, 24057679568, 22960379520, 21763716480], [23959175080, 25947233280, 24711475200, 23785433280, 25862097960, 27647907840, 26740238400, 25682025600, 27522602880, 30143692800, 29021878440, 27262312320, 30023360640, 32443062480, 30586323840, 29675681280], [32212252800, 34485266748, 33523168360, 31862854080, 34170946560, 37401374440, 35736687360, 33730560000, 37082478760, 40082806440, 38059175720, 36656156160, 39696471360, 42377687040, 40892371200, 39153703680], [42010108800, 45878649640, 44068801140, 41331151680, 45380419240, 49058562024, 46116435840, 44666398080, 48418306560, 51634652160, 50275375952, 47629512000, 50956214400, 55717263360, 53069506560, 50193381120], [54976000820, 59330416680, 56232422400, 53975865600, 58603213008, 62341009640, 60077983680, 57412206720, 61405547520, 67176185168, 64305100800, 60232552320, 66015069120, 71210350440, 67039491840, 64722965760], [70063926120, 74581094400, 72427646440, 68734975680, 73376286720, 80067172840, 76153412160, 71823997440, 78767827200, 84794172840, 80260976640, 76970975040, 83248663680, 88759388160, 85302126720, 81381945600], [86985983860, 94871566140, 91031183568, 84988110720, 93078225640, 100233671400, 94042384320, 91025608320, 98260678440, 104521635840, 101337903400, 95913480960, 102539062080, 111589632000, 106056662400, 99897985920], [109320235200, 117878583888, 111291862760, 106594488000, 115161753600, 122455357440, 117937198080, 112259422080, 119795882880, 130530541480, 124917572520, 116844652800, 127600462080, 137332189800, 128772666240, 124255301760], [134432109864, 142614604800, 138084249600, 130615044480, 139369995700, 151979443896, 144005999040, 135511835520, 148154815720, 159272755200, 150739998720, 144043352640, 155473456320, 165192758120, 158670449280, 151375213440], [161061427200, 175411011880, 167719389660, 156525467520, 171368107088, 183876526080, 172299199680, 166026297600, 179240846400, 190595665920, 184163925160, 173979927360, 185364466560, 201763306600, 191556489600, 179926890240], [196494742080, 211172380200, 199306337280, 190892540160, 205642973160, 218092646400, 209431638720, 199323745920, 212712909224, 230975519060, 220668650280, 205770471360, 224565868800, 241771143888, 225964141440, 217693520640], [234746582400, 249065609000, 241215919568, 227245881600, 242154332160, 263253704680, 249443464320, 234750600960, 255831863040, 274738758480, 259036262400, 247592842560, 267257128320, 283037368320, 271496125440, 258211952640], [274877906880, 299133849600, 285268516200, 265886913600, 290163378280, 311412390120, 291798531840, 280473557760, 302119396020, 320415912960, 309660165160, 292593000960, 310832907840, 337832804200, 319920796800, 300257280000], [328204736988, 351656695080, 331445621760, 316530938880, 341070298920, 362012676584, 346285267200, 329252780160, 350311313280, 380569660840, 363690304848, 338184347520, 368716682880, 395510630400, 369983180160, 356506899840], [383354257320, 406151531520, 392261114880, 369859976640, 393941299200, 427233213160, 404352365760, 379502472960, 413693798440, 444420813816, 417971312640, 398760249600, 429416769600, 454944675840, 436594435200, 414085789440], [440367945600, 478067040040, 455701708800, 425048190720, 462660950440, 495974983680, 463459309440, 445696606080, 480483745920, 507908488660, 490472144720, 462164040000, 491180376960, 534163225808, 504486581760, 473169025920], [515396073600, 552744873000, 521340343068, 496429868160, 534401510760, 565635532800, 541668519360, 514938585600, 546610037760, 593205456040, 565409707560, 526148509440, 573889155840, 614245409640, 573419520000, 551448817920], [593311844520, 628998389760, 605965609960, 570753743040, 606715617320, 657732556800, 623154654720, 583270273920, 635288950080, 680696755200, 640650915840, 611853963840, 656683372800, 695480994920, 665612962560, 631718069760], [672162341760, 728002191440, 693570067560, 644751360000, 702536183540]]
private def a484_11_c : List (List ℤ) := [[1, 22, 220, 1320, 5302, 15224, 33528, 63360, 116380, 209550, 339064, 491768, 719400, 1095160, 1538416, 1964160], [2624182, 3696880, 4763220, 5686648, 7217144, 9528816, 11676280, 13495680, 16317048, 20787470, 25022184, 27785120, 32503680, 40862184, 47430768, 51321600], [59759260, 72766320, 82927856, 89663728, 101189550, 121331320, 137904360, 144777600, 161928184, 194233952, 215389680, 224460280, 250679288, 293930472, 323294576, 336441600], [369052200, 429612678, 474160324, 486164976, 527004280, 616209000, 668075232, 677128320, 742047856, 851291760, 916900600, 940447464, 1007614080, 1151140584, 1248109280, 1252310400], [1342139062, 1544249696, 1647979872, 1651686520, 1776974320, 2013081312, 2137641968, 2154556800, 2288606100, 2581597040, 2768739160, 2756291736, 2908546168, 3308745440, 3491925360, 3455020800], [3692910584, 4141245174, 4356310640, 4365980520, 4582473456, 5121729008, 5444727640, 5352082560, 5622225400, 6353667408, 6652038360, 6555574256, 6923283840, 7705893360, 8059033312, 7985831040], [8356520568, 9276615920, 9794761020, 9616698984, 9997479470, 11226070856, 11677931760, 11393712000, 12031171944, 13310448096, 13836762984, 13689848040, 14189505440, 15688205544, 16478063184, 16029129600], [16641947520, 18591304160, 19274689632, 18789790448, 19663517544, 21655749720, 22407951720, 22013164800, 22803428208, 25100418046, 26249047000, 25524668400, 26327980800, 29291039184, 30245878608, 29239372800], [30599617180, 33623515728, 34654648688, 34058990680, 35007822960, 38390662640, 40059284936, 38662525440, 39902195696, 44227245920, 45516276960, 44105799144, 45815899888, 50167568352, 51542994800, 50290416000], [51809285550, 56653623136, 58934396224, 56929349400, 58335253240, 64575275336, 66261485400, 63756316800, 66324457320, 72417673680, 74306390752, 72576828896, 74270908800, 80999541480, 84023556320, 80769110400], [82876972024, 91510201024, 93648109500, 90247763320, 93423067232, 101735199456, 104155630040, 101087775360, 103621063920, 112888000126, 116845181904, 112517347800, 114703772920, 126390816200, 129258846288, 123789663360], [128337903608, 139487449200, 142503196000, 138768402520, 141405584232, 153728008280, 158781873360, 151937470080, 155493244016, 170965613632, 174482236368, 167469555440, 172594540800, 187527367104, 191160902768, 185075193600], [188966259240, 205061381360, 211782219440, 203110143456, 206636047398, 226751239000, 231034888920, 220807382400, 228086903044, 247383428688, 251770011240, 244302433760, 248371013616, 269100062176, 277449051440, 264555815040], [269796190840, 296101052720, 301165488096, 288500842344, 296371881960, 320933917920, 326598196584, 315199969920, 321314534112, 347512860640, 357684024280, 342499245792, 347366828160, 380620191424, 386638647120, 368355525120], [379915997296, 410809150950, 417486833632, 403963752280, 409488697200, 443058449240, 455429931440, 433699833600, 441004710520, 482566362960, 490317934392, 468321682928, 480510133224, 518897768400, 526626723040, 507564921600], [515900373120, 557550544848, 572294777780, 546615171080, 553778391144, 605142384968, 613963796688, 583419576960, 600360923360, 648385700688, 657357852624, 635377046216, 642435235200, 693291576560, 711994723264, 676477992960], [687152130742, 750237822400, 760318347360, 725698174432, 742758337376, 801397159992, 811482937320, 780236772480, 792653734752, 854418960736, 876440911280, 834981488880, 843919440760, 921854210728, 933167666112, 886216953600], [909675424240, 980428685280, 993195213648, 957872086360, 968178823392, 1042410052200, 1068312846920, 1014371424000, 1028304839408, 1121782088240, 1134446707680, 1080666883560, 1105287638400, 1190294584512, 1204622718288, 1155885603840], [1171576117140, 1262382422774, 1292504721200, 1230763107552, 1241728365680, 1353346319160, 1369391171016, 1297727418240, 1331740831960, 1432640425920, 1448268361320, 1396450247104, 1408365916056, 1516086591712, 1550528435280, 1469352931200], [1489217901688, 1621585252672, 1639662010800, 1558746152040, 1591585207520, 1712970494928, 1730389398496, 1660239504000, 1679680345200, 1806648400480, 1849118936984, 1757804216784, 1772425670400, 1928467888600, 1948203378000, 1845790531200], [1890740918264, 2033598270000, 2052348532960, 1975060371680, 1991981078934, 2140645317448, 2188823242408, 2070851080320, 2095240154480, 2281076308896, 2302025838816, 2188254198504, 2230731329640, 2397042108120, 2421388285008, 2319060205440], [2345915936496, 2518924518880, 2573816861220, 2446856829648, 2463466961648, 2680258751632, 2703017469240, 2556804602880, 2618865946840, 2811767345376, 2838195006680, 2726833583320, 2745618353280, 2950677983176, 3012448458800, 2849802278400], [2878318330360, 3129568742080, 3158312798784, 2997882375136, 3056162050128, 3278601654240, 3306369867240, 3166840195200, 3199717571160, 3435069037422, 3505026068280, 3326708305800, 3349314534896, 3638402279600, 3669431177808, 3466522794240], [3544734821760, 3807420377376, 3836857629264, 3686893465024, 3706582479600, 3977128959320, 4061666630032, 3836251964160, 3876412679392, 4207598105920, 4240525248960, 4024846188264, 4096731323520, 4396976176560, 4427544536800, 4235106712320], [4278589383288, 4587882018016, 4681331280560, 4437183736920, 4462118616560, 4847296758568, 4882453574592, 4612917830400, 4711295352060, 5051613053520, 5091944906840, 4887109408192, 4913691216744, 5266000767720, 5370034986800, 5073540595200], [5118043085870, 5557428797360, 5594129217600, 5302402695920, 5399765700296, 5786495584056, 5828420633024, 5566701317760, 5616961878000, 6025074465344, 6139219928512, 5820979201488, 5844974256000, 6342428235440, 6389428887600, 6028451510400], [6159107872104, 6595925236560, 6640777195360, 6374746018872, 6402139255776, 6861501129560, 6987984719320, 6595264684800, 6655443015144, 7217640124816, 7266698103456, 6879313936880, 6994761936360, 7498864976064, 7545222882384, 7208561606400], [7264884878240, 7782544896720, 7933298737056, 7511446051296, 7546045811304, 8178417587120, 8227928137440, 7767310320000, 7925966765904, 8490968149950, 8536482776800, 8184425707480, 8222943484800, 8803065347296, 8969955175808, 8454103827840], [8520677193600, 9243419184560, 9295638418572, 8804906701008, 8942252649440, 9575330838480, 9637296298696, 9196769894400, 9271537046112, 9919736226400, 10101853254680, 9568471095744, 9600523809008, 10409636831880, 10460976741600, 9861834597120], [10066603974504, 10774237163712, 10836448297312, 10378849422920, 10416398191320, 11154757617344, 11350914668720, 10702890000000, 10778181755880, 11676798146640, 11748639848880, 11115067714520, 11292753542400, 12078493419960, 12142291506400, 11594765952000], [11673701778288, 12498573141824, 12711933552560, 12027375544800, 12073520237086]]
private def a484_12_c : List (List ℤ) := [[1, 24, 264, 1760, 7944, 25872, 64416, 133056, 253704, 472760, 825264, 1297056, 1938336, 2963664, 4437312, 6091584], [8118024, 11368368, 15653352, 19822176, 24832944, 32826112, 42517728, 51425088, 61903776, 78146664, 98021616, 115331264, 133522752, 164079696, 201364416, 229101312], [259776264, 314269824, 374842512, 420258432, 471023592, 554746896, 653690400, 724846144, 793078704, 927125232, 1082704128, 1175873952, 1279397088, 1482713808, 1699194816, 1834739328], [1980797856, 2259791448, 2578950264, 2771448768, 2949559536, 3345875856, 3803764800, 4028054976, 4264256832, 4833186688, 5414943600, 5719271712, 6059238336, 6756214608, 7558096128, 7972913344], [8312839944, 9284959200, 10374325632, 10801349856, 11279351952, 12564531456, 13871037312, 14433084864, 15042871272, 16585653744, 18306804912, 19068642080, 19670138400, 21654935808, 23917274304, 24615220608], [25376943024, 28009137752, 30586037328, 31513408608, 32579551488, 35508322080, 38810229216, 40037878848, 40859536608, 44672951664, 48932378352, 49926264960, 51130316736, 55883287552, 60547082112, 61923031104], [63385408416, 68696763696, 74577903048, 76393194528, 77602957944, 84080984592, 91461572928, 92741489856, 94198772976, 102562521600, 110403610416, 112206096288, 114458740800, 123091514832, 132910417728, 135359463232], [136447747392, 147394340016, 159500457600, 160956544896, 162940575600, 176121743248, 188740015200, 190918949760, 193511203776, 207502774008, 222973423728, 226147998912, 227429983488, 244215894432, 263101540416, 264312339456], [266010877704, 286962805888, 306415571616, 308637532896, 312172889472, 332945133312, 356433028512, 360323811456, 360223654032, 386088721392, 414603535104, 415108384416, 417392122752, 447681704448, 476316548928, 478377518784], [481341997032, 512942325984, 547290900816, 551426235360, 550868402352, 587521351824, 629263864416, 628022995776, 628196474400, 673500182256, 714637972224, 715961510400, 719692526784, 763113874512, 812342889600, 816313861440], [812060601264, 865462338048, 924314846664, 920507154912, 920361668688, 982725974784, 1039906730016, 1039128015552, 1040478667008, 1102867760040, 1171757692512, 1174521854176, 1167835079136, 1239722456016, 1321246238400, 1313545628736], [1307424001248, 1395533705856, 1474191694800, 1470135873888, 1472419748592, 1554105008016, 1647547321728, 1648658651200, 1632926218176, 1734153444192, 1844175455232, 1829372897088, 1821916743552, 1937378426368, 2043436190400, 2033547631104], [2028332946336, 2142281587248, 2267057828112, 2265622499712, 2244116900808, 2373665758992, 2521003646304, 2496637706688, 2478371203704, 2635440022912, 2774666532528, 2758012109952, 2752161876288, 2897346782880, 3060483556416, 3053047659072], [3014173603056, 3190254080640, 3384533104128, 3345812189280, 3322145004336, 3521864694528, 3702736569312, 3676376713152, 3655417972800, 3849584302080, 4061967241200, 4046622779584, 3999395297088, 4217474077344, 4466860398528, 4411797088512], [4366319445312, 4633748755400, 4864028873616, 4821900001248, 4799513769600, 5038102773264, 5311682994816, 5283998979072, 5203760799600, 5493756389616, 5811995677488, 5735458840320, 5679358639200, 6006428859904, 6300352941696, 6238508597376], [6191974097856, 6503930650800, 6847522612392, 6806307296672, 6709473023088, 7064553531024, 7462993108032, 7354882996032, 7263330379008, 7688994335616, 8059219575264, 7970026480416, 7916964534336, 8292653132544, 8722129523712, 8663899204224], [8512348086024, 8969241262128, 9469695928704, 9324266388096, 9220323109536, 9729341876496, 10184985268128, 10066288672704, 9969726932352, 10458249756768, 10987228243200, 10900078333632, 10725393857952, 11268133499088, 11890568764800, 11693274189696], [11526441320592, 12181857982976, 12741095256912, 12586213282656, 12475797283584, 13046379764880, 13698655000800, 13580059734784, 13330066856832, 14015916097392, 14773488035328, 14521832456736, 14332797972288, 15109034679552, 15786577300032, 15578464091520], [15402914021352, 16127945490120, 16927113693600, 16762511684032, 16468480742736, 17275381922832, 18197008343712, 17878820269248, 17592839520432, 18563790869760, 19388100798000, 19118234720640, 18935121738336, 19767360450816, 20724719598528, 20515714012992], [20101039226400, 21121634306784, 22225537064016, 21816363920736, 21504106255104, 22629035165440, 23626608496128, 23275108488768, 22984500606144, 24033213460080, 25182694035312, 24922898901120, 24444136041600, 25608587485008, 26938480941504, 26426888706240], [25985937664944, 27377786291328, 28560066467328, 28125691095744, 27813474022344, 29016630468144, 30376794899616, 30033920420416, 29393181872208, 30838648980480, 32430141925632, 31785572532384, 31291738875936, 32892890885584, 34291484200512, 33763947546432], [33293250363648, 34772796509616, 36394739869752, 35964340393920, 35259254201952, 36886294275072, 38759264887200, 37982788440960, 37296630276576, 39274304693760, 40910467512816, 40247310057504, 39757500446400, 41420606348880, 43346996037312, 42797398238848], [41837486869728, 43849408603440, 46052563708800, 45120127137408, 44359768270800, 46584437847552, 48514223181600, 47704835116224, 47024015596272, 49048521435960, 51285760654128, 50630142129248, 49576196681088, 51843432796320, 54405515389632, 53262330625152], [52250395064256, 54955666995504, 57227072154912, 56232211457664, 55492915971072, 57760981957008, 60369136242624, 59589415668864, 58185745909632, 60925339397472, 63933678758400, 62558522924832, 61488852638400, 64490832474112, 67107454115328, 65930201576448], [64906654159776, 67695665038848, 70695288627216, 69732592527136, 68217831009552, 71258700962064, 74765399474304, 73109517148800, 71669364829128, 75307144412544, 78331250120112, 76950959999232, 75859291538784, 78893727362256, 82389014664000, 81238913862656], [79302955068024, 82949145045936, 86969658956928, 85038630437376, 83492238387888, 87557802800784, 91014372028800, 89343862415808, 87894571583808, 91560198896496, 95611952687328, 94206947033280, 92092732470336, 96131591871744, 100750358225088, 98507586931776], [96453368165616, 101287053332608, 105278146300800, 103314140461536, 101843677951488, 105803601360912, 110411981341728, 108788430527616, 106097869609776, 110961912072528, 116221237938432, 113567846063232, 111418709494752, 116725039132416, 121320776529216, 118980588051072], [116966113396800, 121766960347824, 127036479719424, 125158058923392, 122228286985200, 127496196132096, 133538979799104, 130440436027968, 127726911436608, 133998426641400, 139176775650528, 136492372761888, 134411890173888, 139646184433056, 145588892418816, 143354404514112], [139722213778752, 145989584245296, 152913698003352, 149271133188672, 146363050651536, 153237306390784, 159123093335712, 156067696257792, 153279939753600, 159467009061360, 166257535527600, 163660823289216, 159833370116736, 166569273993936, 174371665222656, 170213798848896], [166510007967600, 174693667178496, 181294042088016, 177694778615904, 174888233568048, 181543191810816, 189270178682112, 186199290264640, 181379154607200, 189407926840704, 198211665062400, 193507232013216, 189583347609216, 198368492527440, 205870174012800, 201728688496896], [198142786708416, 205975966326240, 214629364541328, 211171331205120, 206048180427432]]

private def chunkList (s n : ℕ) : List ℕ := (List.range n).map (s + ·)

private lemma mem_chunkList {s n k : ℕ} (hs : s ≤ k) (hlt : k < s + n) :
    k ∈ chunkList s n := by
  rw [chunkList, List.mem_map]
  exact ⟨k - s, List.mem_range.mpr (by omega), by omega⟩

private lemma range_485_of_chunks32 (P : ℕ → Prop)
    (h0 : ∀ k ∈ chunkList 0 32, P k) (h1 : ∀ k ∈ chunkList 32 32, P k)
    (h2 : ∀ k ∈ chunkList 64 32, P k) (h3 : ∀ k ∈ chunkList 96 32, P k)
    (h4 : ∀ k ∈ chunkList 128 32, P k) (h5 : ∀ k ∈ chunkList 160 32, P k)
    (h6 : ∀ k ∈ chunkList 192 32, P k) (h7 : ∀ k ∈ chunkList 224 32, P k)
    (h8 : ∀ k ∈ chunkList 256 32, P k) (h9 : ∀ k ∈ chunkList 288 32, P k)
    (h10 : ∀ k ∈ chunkList 320 32, P k) (h11 : ∀ k ∈ chunkList 352 32, P k)
    (h12 : ∀ k ∈ chunkList 384 32, P k) (h13 : ∀ k ∈ chunkList 416 32, P k)
    (h14 : ∀ k ∈ chunkList 448 32, P k) (h15 : ∀ k ∈ chunkList 480 5, P k) :
    ∀ k ∈ List.range 485, P k := by
  intro k hk
  rw [List.mem_range] at hk
  by_cases c0 : k < 32
  · exact h0 k (mem_chunkList (by omega) c0)
  by_cases c1 : k < 64
  · exact h1 k (mem_chunkList (by omega) c1)
  by_cases c2 : k < 96
  · exact h2 k (mem_chunkList (by omega) c2)
  by_cases c3 : k < 128
  · exact h3 k (mem_chunkList (by omega) c3)
  by_cases c4 : k < 160
  · exact h4 k (mem_chunkList (by omega) c4)
  by_cases c5 : k < 192
  · exact h5 k (mem_chunkList (by omega) c5)
  by_cases c6 : k < 224
  · exact h6 k (mem_chunkList (by omega) c6)
  by_cases c7 : k < 256
  · exact h7 k (mem_chunkList (by omega) c7)
  by_cases c8 : k < 288
  · exact h8 k (mem_chunkList (by omega) c8)
  by_cases c9 : k < 320
  · exact h9 k (mem_chunkList (by omega) c9)
  by_cases c10 : k < 352
  · exact h10 k (mem_chunkList (by omega) c10)
  by_cases c11 : k < 384
  · exact h11 k (mem_chunkList (by omega) c11)
  by_cases c12 : k < 416
  · exact h12 k (mem_chunkList (by omega) c12)
  by_cases c13 : k < 448
  · exact h13 k (mem_chunkList (by omega) c13)
  by_cases c14 : k < 480
  · exact h14 k (mem_chunkList (by omega) c14)
  exact h15 k (mem_chunkList (by omega) hk)

private lemma a484_1_c0 : ∀ m ∈ chunkList 0 32, get16 a484_1_c m =
    if ∃ j ∈ chunkList 0 23, j * j = m then if m = 0 then 1 else 2 else 0 := by decide
private lemma a484_1_c1 : ∀ m ∈ chunkList 32 32, get16 a484_1_c m =
    if ∃ j ∈ chunkList 0 23, j * j = m then if m = 0 then 1 else 2 else 0 := by decide
private lemma a484_1_c2 : ∀ m ∈ chunkList 64 32, get16 a484_1_c m =
    if ∃ j ∈ chunkList 0 23, j * j = m then if m = 0 then 1 else 2 else 0 := by decide
private lemma a484_1_c3 : ∀ m ∈ chunkList 96 32, get16 a484_1_c m =
    if ∃ j ∈ chunkList 0 23, j * j = m then if m = 0 then 1 else 2 else 0 := by decide
private lemma a484_1_c4 : ∀ m ∈ chunkList 128 32, get16 a484_1_c m =
    if ∃ j ∈ chunkList 0 23, j * j = m then if m = 0 then 1 else 2 else 0 := by decide
private lemma a484_1_c5 : ∀ m ∈ chunkList 160 32, get16 a484_1_c m =
    if ∃ j ∈ chunkList 0 23, j * j = m then if m = 0 then 1 else 2 else 0 := by decide
private lemma a484_1_c6 : ∀ m ∈ chunkList 192 32, get16 a484_1_c m =
    if ∃ j ∈ chunkList 0 23, j * j = m then if m = 0 then 1 else 2 else 0 := by decide
private lemma a484_1_c7 : ∀ m ∈ chunkList 224 32, get16 a484_1_c m =
    if ∃ j ∈ chunkList 0 23, j * j = m then if m = 0 then 1 else 2 else 0 := by decide
private lemma a484_1_c8 : ∀ m ∈ chunkList 256 32, get16 a484_1_c m =
    if ∃ j ∈ chunkList 0 23, j * j = m then if m = 0 then 1 else 2 else 0 := by decide
private lemma a484_1_c9 : ∀ m ∈ chunkList 288 32, get16 a484_1_c m =
    if ∃ j ∈ chunkList 0 23, j * j = m then if m = 0 then 1 else 2 else 0 := by decide
private lemma a484_1_c10 : ∀ m ∈ chunkList 320 32, get16 a484_1_c m =
    if ∃ j ∈ chunkList 0 23, j * j = m then if m = 0 then 1 else 2 else 0 := by decide
private lemma a484_1_c11 : ∀ m ∈ chunkList 352 32, get16 a484_1_c m =
    if ∃ j ∈ chunkList 0 23, j * j = m then if m = 0 then 1 else 2 else 0 := by decide
private lemma a484_1_c12 : ∀ m ∈ chunkList 384 32, get16 a484_1_c m =
    if ∃ j ∈ chunkList 0 23, j * j = m then if m = 0 then 1 else 2 else 0 := by decide
private lemma a484_1_c13 : ∀ m ∈ chunkList 416 32, get16 a484_1_c m =
    if ∃ j ∈ chunkList 0 23, j * j = m then if m = 0 then 1 else 2 else 0 := by decide
private lemma a484_1_c14 : ∀ m ∈ chunkList 448 32, get16 a484_1_c m =
    if ∃ j ∈ chunkList 0 23, j * j = m then if m = 0 then 1 else 2 else 0 := by decide
private lemma a484_1_c15 : ∀ m ∈ chunkList 480 5, get16 a484_1_c m =
    if ∃ j ∈ chunkList 0 23, j * j = m then if m = 0 then 1 else 2 else 0 := by decide

private lemma aZ_eq_of_le_484 (k : ℕ) (hk : k ≤ 484) : get16 a484_1_c k = aZ k := by
  have hc : get16 a484_1_c k =
      if ∃ j ∈ chunkList 0 23, j * j = k then if k = 0 then 1 else 2 else 0 :=
    range_485_of_chunks32 _ a484_1_c0 a484_1_c1 a484_1_c2 a484_1_c3 a484_1_c4 a484_1_c5
      a484_1_c6 a484_1_c7 a484_1_c8 a484_1_c9 a484_1_c10 a484_1_c11 a484_1_c12
      a484_1_c13 a484_1_c14 a484_1_c15 k (List.mem_range.mpr (by omega))
  rw [hc, aZ]
  by_cases hm0 : k = 0
  · subst hm0
    have hex : ∃ j ∈ chunkList 0 23, j * j = 0 := ⟨0, mem_chunkList (by omega) (by omega), rfl⟩
    rw [if_pos hex, if_pos rfl]
    have hsq0 : sqFib 0 = {0} := by
      ext j
      simp [mem_sqFib]
    rw [hsq0]
    simp
  · by_cases hex : ∃ j ∈ chunkList 0 23, j * j = k
    · rw [if_pos hex, if_neg hm0]
      rcases hex with ⟨j, _, hj⟩
      have hj0 : j ≠ 0 := fun h => hm0 (by rw [← hj, h])
      have hsq : sqFib k = {(j : ℤ), -(j : ℤ)} := by
        ext x
        simp only [mem_sqFib, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hx
          have hx' : x.natAbs ^ 2 = j ^ 2 := by rw [hx, ← hj, sq]
          have hna : x.natAbs = j := Nat.pow_left_injective (by norm_num : 2 ≠ 0) hx'
          rcases Int.natAbs_eq x with hpos | hneg
          · left; omega
          · right; omega
        · intro hx
          rcases hx with rfl | rfl <;> simp [sq, hj]
      rw [hsq, Finset.sum_pair (by omega)]
      norm_num
    · rw [if_neg hex]
      have hsq : sqFib k = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        rw [mem_sqFib] at hx
        have hxlt : x.natAbs < 23 := by
          by_contra hge
          have hsqge : 23 ^ 2 ≤ x.natAbs ^ 2 := Nat.pow_le_pow_left (by omega) 2
          omega
        exact hex ⟨x.natAbs, mem_chunkList (by omega) (by omega), by rw [← sq]; exact hx⟩
      rw [hsq]
      simp

private lemma a484_1_eq : ∀ k ≤ 484, get16 a484_1_c k = aPow 1 k := fun k hk => by
  rw [aPow_one_eq]; exact aZ_eq_of_le_484 k hk

private lemma a484_s1_0 : ∀ k ∈ chunkList 0 32, sparseStep16 22 a484_1_c k = get16 a484_2_c k := by decide
private lemma a484_s1_1 : ∀ k ∈ chunkList 32 32, sparseStep16 22 a484_1_c k = get16 a484_2_c k := by decide
private lemma a484_s1_2 : ∀ k ∈ chunkList 64 32, sparseStep16 22 a484_1_c k = get16 a484_2_c k := by decide
private lemma a484_s1_3 : ∀ k ∈ chunkList 96 32, sparseStep16 22 a484_1_c k = get16 a484_2_c k := by decide
private lemma a484_s1_4 : ∀ k ∈ chunkList 128 32, sparseStep16 22 a484_1_c k = get16 a484_2_c k := by decide
private lemma a484_s1_5 : ∀ k ∈ chunkList 160 32, sparseStep16 22 a484_1_c k = get16 a484_2_c k := by decide
private lemma a484_s1_6 : ∀ k ∈ chunkList 192 32, sparseStep16 22 a484_1_c k = get16 a484_2_c k := by decide
private lemma a484_s1_7 : ∀ k ∈ chunkList 224 32, sparseStep16 22 a484_1_c k = get16 a484_2_c k := by decide
private lemma a484_s1_8 : ∀ k ∈ chunkList 256 32, sparseStep16 22 a484_1_c k = get16 a484_2_c k := by decide
private lemma a484_s1_9 : ∀ k ∈ chunkList 288 32, sparseStep16 22 a484_1_c k = get16 a484_2_c k := by decide
private lemma a484_s1_10 : ∀ k ∈ chunkList 320 32, sparseStep16 22 a484_1_c k = get16 a484_2_c k := by decide
private lemma a484_s1_11 : ∀ k ∈ chunkList 352 32, sparseStep16 22 a484_1_c k = get16 a484_2_c k := by decide
private lemma a484_s1_12 : ∀ k ∈ chunkList 384 32, sparseStep16 22 a484_1_c k = get16 a484_2_c k := by decide
private lemma a484_s1_13 : ∀ k ∈ chunkList 416 32, sparseStep16 22 a484_1_c k = get16 a484_2_c k := by decide
private lemma a484_s1_14 : ∀ k ∈ chunkList 448 32, sparseStep16 22 a484_1_c k = get16 a484_2_c k := by decide
private lemma a484_s1_15 : ∀ k ∈ chunkList 480 5, sparseStep16 22 a484_1_c k = get16 a484_2_c k := by decide

private lemma a484_s2_0 : ∀ k ∈ chunkList 0 32, sparseStep16 22 a484_2_c k = get16 a484_3_c k := by decide
private lemma a484_s2_1 : ∀ k ∈ chunkList 32 32, sparseStep16 22 a484_2_c k = get16 a484_3_c k := by decide
private lemma a484_s2_2 : ∀ k ∈ chunkList 64 32, sparseStep16 22 a484_2_c k = get16 a484_3_c k := by decide
private lemma a484_s2_3 : ∀ k ∈ chunkList 96 32, sparseStep16 22 a484_2_c k = get16 a484_3_c k := by decide
private lemma a484_s2_4 : ∀ k ∈ chunkList 128 32, sparseStep16 22 a484_2_c k = get16 a484_3_c k := by decide
private lemma a484_s2_5 : ∀ k ∈ chunkList 160 32, sparseStep16 22 a484_2_c k = get16 a484_3_c k := by decide
private lemma a484_s2_6 : ∀ k ∈ chunkList 192 32, sparseStep16 22 a484_2_c k = get16 a484_3_c k := by decide
private lemma a484_s2_7 : ∀ k ∈ chunkList 224 32, sparseStep16 22 a484_2_c k = get16 a484_3_c k := by decide
private lemma a484_s2_8 : ∀ k ∈ chunkList 256 32, sparseStep16 22 a484_2_c k = get16 a484_3_c k := by decide
private lemma a484_s2_9 : ∀ k ∈ chunkList 288 32, sparseStep16 22 a484_2_c k = get16 a484_3_c k := by decide
private lemma a484_s2_10 : ∀ k ∈ chunkList 320 32, sparseStep16 22 a484_2_c k = get16 a484_3_c k := by decide
private lemma a484_s2_11 : ∀ k ∈ chunkList 352 32, sparseStep16 22 a484_2_c k = get16 a484_3_c k := by decide
private lemma a484_s2_12 : ∀ k ∈ chunkList 384 32, sparseStep16 22 a484_2_c k = get16 a484_3_c k := by decide
private lemma a484_s2_13 : ∀ k ∈ chunkList 416 32, sparseStep16 22 a484_2_c k = get16 a484_3_c k := by decide
private lemma a484_s2_14 : ∀ k ∈ chunkList 448 32, sparseStep16 22 a484_2_c k = get16 a484_3_c k := by decide
private lemma a484_s2_15 : ∀ k ∈ chunkList 480 5, sparseStep16 22 a484_2_c k = get16 a484_3_c k := by decide

private lemma a484_s3_0 : ∀ k ∈ chunkList 0 32, sparseStep16 22 a484_3_c k = get16 a484_4_c k := by decide
private lemma a484_s3_1 : ∀ k ∈ chunkList 32 32, sparseStep16 22 a484_3_c k = get16 a484_4_c k := by decide
private lemma a484_s3_2 : ∀ k ∈ chunkList 64 32, sparseStep16 22 a484_3_c k = get16 a484_4_c k := by decide
private lemma a484_s3_3 : ∀ k ∈ chunkList 96 32, sparseStep16 22 a484_3_c k = get16 a484_4_c k := by decide
private lemma a484_s3_4 : ∀ k ∈ chunkList 128 32, sparseStep16 22 a484_3_c k = get16 a484_4_c k := by decide
private lemma a484_s3_5 : ∀ k ∈ chunkList 160 32, sparseStep16 22 a484_3_c k = get16 a484_4_c k := by decide
private lemma a484_s3_6 : ∀ k ∈ chunkList 192 32, sparseStep16 22 a484_3_c k = get16 a484_4_c k := by decide
private lemma a484_s3_7 : ∀ k ∈ chunkList 224 32, sparseStep16 22 a484_3_c k = get16 a484_4_c k := by decide
private lemma a484_s3_8 : ∀ k ∈ chunkList 256 32, sparseStep16 22 a484_3_c k = get16 a484_4_c k := by decide
private lemma a484_s3_9 : ∀ k ∈ chunkList 288 32, sparseStep16 22 a484_3_c k = get16 a484_4_c k := by decide
private lemma a484_s3_10 : ∀ k ∈ chunkList 320 32, sparseStep16 22 a484_3_c k = get16 a484_4_c k := by decide
private lemma a484_s3_11 : ∀ k ∈ chunkList 352 32, sparseStep16 22 a484_3_c k = get16 a484_4_c k := by decide
private lemma a484_s3_12 : ∀ k ∈ chunkList 384 32, sparseStep16 22 a484_3_c k = get16 a484_4_c k := by decide
private lemma a484_s3_13 : ∀ k ∈ chunkList 416 32, sparseStep16 22 a484_3_c k = get16 a484_4_c k := by decide
private lemma a484_s3_14 : ∀ k ∈ chunkList 448 32, sparseStep16 22 a484_3_c k = get16 a484_4_c k := by decide
private lemma a484_s3_15 : ∀ k ∈ chunkList 480 5, sparseStep16 22 a484_3_c k = get16 a484_4_c k := by decide

private lemma a484_s4_0 : ∀ k ∈ chunkList 0 32, sparseStep16 22 a484_4_c k = get16 a484_5_c k := by decide
private lemma a484_s4_1 : ∀ k ∈ chunkList 32 32, sparseStep16 22 a484_4_c k = get16 a484_5_c k := by decide
private lemma a484_s4_2 : ∀ k ∈ chunkList 64 32, sparseStep16 22 a484_4_c k = get16 a484_5_c k := by decide
private lemma a484_s4_3 : ∀ k ∈ chunkList 96 32, sparseStep16 22 a484_4_c k = get16 a484_5_c k := by decide
private lemma a484_s4_4 : ∀ k ∈ chunkList 128 32, sparseStep16 22 a484_4_c k = get16 a484_5_c k := by decide
private lemma a484_s4_5 : ∀ k ∈ chunkList 160 32, sparseStep16 22 a484_4_c k = get16 a484_5_c k := by decide
private lemma a484_s4_6 : ∀ k ∈ chunkList 192 32, sparseStep16 22 a484_4_c k = get16 a484_5_c k := by decide
private lemma a484_s4_7 : ∀ k ∈ chunkList 224 32, sparseStep16 22 a484_4_c k = get16 a484_5_c k := by decide
private lemma a484_s4_8 : ∀ k ∈ chunkList 256 32, sparseStep16 22 a484_4_c k = get16 a484_5_c k := by decide
private lemma a484_s4_9 : ∀ k ∈ chunkList 288 32, sparseStep16 22 a484_4_c k = get16 a484_5_c k := by decide
private lemma a484_s4_10 : ∀ k ∈ chunkList 320 32, sparseStep16 22 a484_4_c k = get16 a484_5_c k := by decide
private lemma a484_s4_11 : ∀ k ∈ chunkList 352 32, sparseStep16 22 a484_4_c k = get16 a484_5_c k := by decide
private lemma a484_s4_12 : ∀ k ∈ chunkList 384 32, sparseStep16 22 a484_4_c k = get16 a484_5_c k := by decide
private lemma a484_s4_13 : ∀ k ∈ chunkList 416 32, sparseStep16 22 a484_4_c k = get16 a484_5_c k := by decide
private lemma a484_s4_14 : ∀ k ∈ chunkList 448 32, sparseStep16 22 a484_4_c k = get16 a484_5_c k := by decide
private lemma a484_s4_15 : ∀ k ∈ chunkList 480 5, sparseStep16 22 a484_4_c k = get16 a484_5_c k := by decide

private lemma a484_s5_0 : ∀ k ∈ chunkList 0 32, sparseStep16 22 a484_5_c k = get16 a484_6_c k := by decide
private lemma a484_s5_1 : ∀ k ∈ chunkList 32 32, sparseStep16 22 a484_5_c k = get16 a484_6_c k := by decide
private lemma a484_s5_2 : ∀ k ∈ chunkList 64 32, sparseStep16 22 a484_5_c k = get16 a484_6_c k := by decide
private lemma a484_s5_3 : ∀ k ∈ chunkList 96 32, sparseStep16 22 a484_5_c k = get16 a484_6_c k := by decide
private lemma a484_s5_4 : ∀ k ∈ chunkList 128 32, sparseStep16 22 a484_5_c k = get16 a484_6_c k := by decide
private lemma a484_s5_5 : ∀ k ∈ chunkList 160 32, sparseStep16 22 a484_5_c k = get16 a484_6_c k := by decide
private lemma a484_s5_6 : ∀ k ∈ chunkList 192 32, sparseStep16 22 a484_5_c k = get16 a484_6_c k := by decide
private lemma a484_s5_7 : ∀ k ∈ chunkList 224 32, sparseStep16 22 a484_5_c k = get16 a484_6_c k := by decide
private lemma a484_s5_8 : ∀ k ∈ chunkList 256 32, sparseStep16 22 a484_5_c k = get16 a484_6_c k := by decide
private lemma a484_s5_9 : ∀ k ∈ chunkList 288 32, sparseStep16 22 a484_5_c k = get16 a484_6_c k := by decide
private lemma a484_s5_10 : ∀ k ∈ chunkList 320 32, sparseStep16 22 a484_5_c k = get16 a484_6_c k := by decide
private lemma a484_s5_11 : ∀ k ∈ chunkList 352 32, sparseStep16 22 a484_5_c k = get16 a484_6_c k := by decide
private lemma a484_s5_12 : ∀ k ∈ chunkList 384 32, sparseStep16 22 a484_5_c k = get16 a484_6_c k := by decide
private lemma a484_s5_13 : ∀ k ∈ chunkList 416 32, sparseStep16 22 a484_5_c k = get16 a484_6_c k := by decide
private lemma a484_s5_14 : ∀ k ∈ chunkList 448 32, sparseStep16 22 a484_5_c k = get16 a484_6_c k := by decide
private lemma a484_s5_15 : ∀ k ∈ chunkList 480 5, sparseStep16 22 a484_5_c k = get16 a484_6_c k := by decide

private lemma a484_s6_0 : ∀ k ∈ chunkList 0 32, sparseStep16 22 a484_6_c k = get16 a484_7_c k := by decide
private lemma a484_s6_1 : ∀ k ∈ chunkList 32 32, sparseStep16 22 a484_6_c k = get16 a484_7_c k := by decide
private lemma a484_s6_2 : ∀ k ∈ chunkList 64 32, sparseStep16 22 a484_6_c k = get16 a484_7_c k := by decide
private lemma a484_s6_3 : ∀ k ∈ chunkList 96 32, sparseStep16 22 a484_6_c k = get16 a484_7_c k := by decide
private lemma a484_s6_4 : ∀ k ∈ chunkList 128 32, sparseStep16 22 a484_6_c k = get16 a484_7_c k := by decide
private lemma a484_s6_5 : ∀ k ∈ chunkList 160 32, sparseStep16 22 a484_6_c k = get16 a484_7_c k := by decide
private lemma a484_s6_6 : ∀ k ∈ chunkList 192 32, sparseStep16 22 a484_6_c k = get16 a484_7_c k := by decide
private lemma a484_s6_7 : ∀ k ∈ chunkList 224 32, sparseStep16 22 a484_6_c k = get16 a484_7_c k := by decide
private lemma a484_s6_8 : ∀ k ∈ chunkList 256 32, sparseStep16 22 a484_6_c k = get16 a484_7_c k := by decide
private lemma a484_s6_9 : ∀ k ∈ chunkList 288 32, sparseStep16 22 a484_6_c k = get16 a484_7_c k := by decide
private lemma a484_s6_10 : ∀ k ∈ chunkList 320 32, sparseStep16 22 a484_6_c k = get16 a484_7_c k := by decide
private lemma a484_s6_11 : ∀ k ∈ chunkList 352 32, sparseStep16 22 a484_6_c k = get16 a484_7_c k := by decide
private lemma a484_s6_12 : ∀ k ∈ chunkList 384 32, sparseStep16 22 a484_6_c k = get16 a484_7_c k := by decide
private lemma a484_s6_13 : ∀ k ∈ chunkList 416 32, sparseStep16 22 a484_6_c k = get16 a484_7_c k := by decide
private lemma a484_s6_14 : ∀ k ∈ chunkList 448 32, sparseStep16 22 a484_6_c k = get16 a484_7_c k := by decide
private lemma a484_s6_15 : ∀ k ∈ chunkList 480 5, sparseStep16 22 a484_6_c k = get16 a484_7_c k := by decide

private lemma a484_s7_0 : ∀ k ∈ chunkList 0 32, sparseStep16 22 a484_7_c k = get16 a484_8_c k := by decide
private lemma a484_s7_1 : ∀ k ∈ chunkList 32 32, sparseStep16 22 a484_7_c k = get16 a484_8_c k := by decide
private lemma a484_s7_2 : ∀ k ∈ chunkList 64 32, sparseStep16 22 a484_7_c k = get16 a484_8_c k := by decide
private lemma a484_s7_3 : ∀ k ∈ chunkList 96 32, sparseStep16 22 a484_7_c k = get16 a484_8_c k := by decide
private lemma a484_s7_4 : ∀ k ∈ chunkList 128 32, sparseStep16 22 a484_7_c k = get16 a484_8_c k := by decide
private lemma a484_s7_5 : ∀ k ∈ chunkList 160 32, sparseStep16 22 a484_7_c k = get16 a484_8_c k := by decide
private lemma a484_s7_6 : ∀ k ∈ chunkList 192 32, sparseStep16 22 a484_7_c k = get16 a484_8_c k := by decide
private lemma a484_s7_7 : ∀ k ∈ chunkList 224 32, sparseStep16 22 a484_7_c k = get16 a484_8_c k := by decide
private lemma a484_s7_8 : ∀ k ∈ chunkList 256 32, sparseStep16 22 a484_7_c k = get16 a484_8_c k := by decide
private lemma a484_s7_9 : ∀ k ∈ chunkList 288 32, sparseStep16 22 a484_7_c k = get16 a484_8_c k := by decide
private lemma a484_s7_10 : ∀ k ∈ chunkList 320 32, sparseStep16 22 a484_7_c k = get16 a484_8_c k := by decide
private lemma a484_s7_11 : ∀ k ∈ chunkList 352 32, sparseStep16 22 a484_7_c k = get16 a484_8_c k := by decide
private lemma a484_s7_12 : ∀ k ∈ chunkList 384 32, sparseStep16 22 a484_7_c k = get16 a484_8_c k := by decide
private lemma a484_s7_13 : ∀ k ∈ chunkList 416 32, sparseStep16 22 a484_7_c k = get16 a484_8_c k := by decide
private lemma a484_s7_14 : ∀ k ∈ chunkList 448 32, sparseStep16 22 a484_7_c k = get16 a484_8_c k := by decide
private lemma a484_s7_15 : ∀ k ∈ chunkList 480 5, sparseStep16 22 a484_7_c k = get16 a484_8_c k := by decide

private lemma a484_s8_0 : ∀ k ∈ chunkList 0 32, sparseStep16 22 a484_8_c k = get16 a484_9_c k := by decide
private lemma a484_s8_1 : ∀ k ∈ chunkList 32 32, sparseStep16 22 a484_8_c k = get16 a484_9_c k := by decide
private lemma a484_s8_2 : ∀ k ∈ chunkList 64 32, sparseStep16 22 a484_8_c k = get16 a484_9_c k := by decide
private lemma a484_s8_3 : ∀ k ∈ chunkList 96 32, sparseStep16 22 a484_8_c k = get16 a484_9_c k := by decide
private lemma a484_s8_4 : ∀ k ∈ chunkList 128 32, sparseStep16 22 a484_8_c k = get16 a484_9_c k := by decide
private lemma a484_s8_5 : ∀ k ∈ chunkList 160 32, sparseStep16 22 a484_8_c k = get16 a484_9_c k := by decide
private lemma a484_s8_6 : ∀ k ∈ chunkList 192 32, sparseStep16 22 a484_8_c k = get16 a484_9_c k := by decide
private lemma a484_s8_7 : ∀ k ∈ chunkList 224 32, sparseStep16 22 a484_8_c k = get16 a484_9_c k := by decide
private lemma a484_s8_8 : ∀ k ∈ chunkList 256 32, sparseStep16 22 a484_8_c k = get16 a484_9_c k := by decide
private lemma a484_s8_9 : ∀ k ∈ chunkList 288 32, sparseStep16 22 a484_8_c k = get16 a484_9_c k := by decide
private lemma a484_s8_10 : ∀ k ∈ chunkList 320 32, sparseStep16 22 a484_8_c k = get16 a484_9_c k := by decide
private lemma a484_s8_11 : ∀ k ∈ chunkList 352 32, sparseStep16 22 a484_8_c k = get16 a484_9_c k := by decide
private lemma a484_s8_12 : ∀ k ∈ chunkList 384 32, sparseStep16 22 a484_8_c k = get16 a484_9_c k := by decide
private lemma a484_s8_13 : ∀ k ∈ chunkList 416 32, sparseStep16 22 a484_8_c k = get16 a484_9_c k := by decide
private lemma a484_s8_14 : ∀ k ∈ chunkList 448 32, sparseStep16 22 a484_8_c k = get16 a484_9_c k := by decide
private lemma a484_s8_15 : ∀ k ∈ chunkList 480 5, sparseStep16 22 a484_8_c k = get16 a484_9_c k := by decide

private lemma a484_s9_0 : ∀ k ∈ chunkList 0 32, sparseStep16 22 a484_9_c k = get16 a484_10_c k := by decide
private lemma a484_s9_1 : ∀ k ∈ chunkList 32 32, sparseStep16 22 a484_9_c k = get16 a484_10_c k := by decide
private lemma a484_s9_2 : ∀ k ∈ chunkList 64 32, sparseStep16 22 a484_9_c k = get16 a484_10_c k := by decide
private lemma a484_s9_3 : ∀ k ∈ chunkList 96 32, sparseStep16 22 a484_9_c k = get16 a484_10_c k := by decide
private lemma a484_s9_4 : ∀ k ∈ chunkList 128 32, sparseStep16 22 a484_9_c k = get16 a484_10_c k := by decide
private lemma a484_s9_5 : ∀ k ∈ chunkList 160 32, sparseStep16 22 a484_9_c k = get16 a484_10_c k := by decide
private lemma a484_s9_6 : ∀ k ∈ chunkList 192 32, sparseStep16 22 a484_9_c k = get16 a484_10_c k := by decide
private lemma a484_s9_7 : ∀ k ∈ chunkList 224 32, sparseStep16 22 a484_9_c k = get16 a484_10_c k := by decide
private lemma a484_s9_8 : ∀ k ∈ chunkList 256 32, sparseStep16 22 a484_9_c k = get16 a484_10_c k := by decide
private lemma a484_s9_9 : ∀ k ∈ chunkList 288 32, sparseStep16 22 a484_9_c k = get16 a484_10_c k := by decide
private lemma a484_s9_10 : ∀ k ∈ chunkList 320 32, sparseStep16 22 a484_9_c k = get16 a484_10_c k := by decide
private lemma a484_s9_11 : ∀ k ∈ chunkList 352 32, sparseStep16 22 a484_9_c k = get16 a484_10_c k := by decide
private lemma a484_s9_12 : ∀ k ∈ chunkList 384 32, sparseStep16 22 a484_9_c k = get16 a484_10_c k := by decide
private lemma a484_s9_13 : ∀ k ∈ chunkList 416 32, sparseStep16 22 a484_9_c k = get16 a484_10_c k := by decide
private lemma a484_s9_14 : ∀ k ∈ chunkList 448 32, sparseStep16 22 a484_9_c k = get16 a484_10_c k := by decide
private lemma a484_s9_15 : ∀ k ∈ chunkList 480 5, sparseStep16 22 a484_9_c k = get16 a484_10_c k := by decide

private lemma a484_s10_0 : ∀ k ∈ chunkList 0 32, sparseStep16 22 a484_10_c k = get16 a484_11_c k := by decide
private lemma a484_s10_1 : ∀ k ∈ chunkList 32 32, sparseStep16 22 a484_10_c k = get16 a484_11_c k := by decide
private lemma a484_s10_2 : ∀ k ∈ chunkList 64 32, sparseStep16 22 a484_10_c k = get16 a484_11_c k := by decide
private lemma a484_s10_3 : ∀ k ∈ chunkList 96 32, sparseStep16 22 a484_10_c k = get16 a484_11_c k := by decide
private lemma a484_s10_4 : ∀ k ∈ chunkList 128 32, sparseStep16 22 a484_10_c k = get16 a484_11_c k := by decide
private lemma a484_s10_5 : ∀ k ∈ chunkList 160 32, sparseStep16 22 a484_10_c k = get16 a484_11_c k := by decide
private lemma a484_s10_6 : ∀ k ∈ chunkList 192 32, sparseStep16 22 a484_10_c k = get16 a484_11_c k := by decide
private lemma a484_s10_7 : ∀ k ∈ chunkList 224 32, sparseStep16 22 a484_10_c k = get16 a484_11_c k := by decide
private lemma a484_s10_8 : ∀ k ∈ chunkList 256 32, sparseStep16 22 a484_10_c k = get16 a484_11_c k := by decide
private lemma a484_s10_9 : ∀ k ∈ chunkList 288 32, sparseStep16 22 a484_10_c k = get16 a484_11_c k := by decide
private lemma a484_s10_10 : ∀ k ∈ chunkList 320 32, sparseStep16 22 a484_10_c k = get16 a484_11_c k := by decide
private lemma a484_s10_11 : ∀ k ∈ chunkList 352 32, sparseStep16 22 a484_10_c k = get16 a484_11_c k := by decide
private lemma a484_s10_12 : ∀ k ∈ chunkList 384 32, sparseStep16 22 a484_10_c k = get16 a484_11_c k := by decide
private lemma a484_s10_13 : ∀ k ∈ chunkList 416 32, sparseStep16 22 a484_10_c k = get16 a484_11_c k := by decide
private lemma a484_s10_14 : ∀ k ∈ chunkList 448 32, sparseStep16 22 a484_10_c k = get16 a484_11_c k := by decide
private lemma a484_s10_15 : ∀ k ∈ chunkList 480 5, sparseStep16 22 a484_10_c k = get16 a484_11_c k := by decide

private lemma a484_s11_0 : ∀ k ∈ chunkList 0 32, sparseStep16 22 a484_11_c k = get16 a484_12_c k := by decide
private lemma a484_s11_1 : ∀ k ∈ chunkList 32 32, sparseStep16 22 a484_11_c k = get16 a484_12_c k := by decide
private lemma a484_s11_2 : ∀ k ∈ chunkList 64 32, sparseStep16 22 a484_11_c k = get16 a484_12_c k := by decide
private lemma a484_s11_3 : ∀ k ∈ chunkList 96 32, sparseStep16 22 a484_11_c k = get16 a484_12_c k := by decide
private lemma a484_s11_4 : ∀ k ∈ chunkList 128 32, sparseStep16 22 a484_11_c k = get16 a484_12_c k := by decide
private lemma a484_s11_5 : ∀ k ∈ chunkList 160 32, sparseStep16 22 a484_11_c k = get16 a484_12_c k := by decide
private lemma a484_s11_6 : ∀ k ∈ chunkList 192 32, sparseStep16 22 a484_11_c k = get16 a484_12_c k := by decide
private lemma a484_s11_7 : ∀ k ∈ chunkList 224 32, sparseStep16 22 a484_11_c k = get16 a484_12_c k := by decide
private lemma a484_s11_8 : ∀ k ∈ chunkList 256 32, sparseStep16 22 a484_11_c k = get16 a484_12_c k := by decide
private lemma a484_s11_9 : ∀ k ∈ chunkList 288 32, sparseStep16 22 a484_11_c k = get16 a484_12_c k := by decide
private lemma a484_s11_10 : ∀ k ∈ chunkList 320 32, sparseStep16 22 a484_11_c k = get16 a484_12_c k := by decide
private lemma a484_s11_11 : ∀ k ∈ chunkList 352 32, sparseStep16 22 a484_11_c k = get16 a484_12_c k := by decide
private lemma a484_s11_12 : ∀ k ∈ chunkList 384 32, sparseStep16 22 a484_11_c k = get16 a484_12_c k := by decide
private lemma a484_s11_13 : ∀ k ∈ chunkList 416 32, sparseStep16 22 a484_11_c k = get16 a484_12_c k := by decide
private lemma a484_s11_14 : ∀ k ∈ chunkList 448 32, sparseStep16 22 a484_11_c k = get16 a484_12_c k := by decide
private lemma a484_s11_15 : ∀ k ∈ chunkList 480 5, sparseStep16 22 a484_11_c k = get16 a484_12_c k := by decide

private lemma a484_2_eq : ∀ k ≤ 484, get16 a484_2_c k = aPow 2 k :=
  step16_transfer (by decide) a484_1_eq (range_485_of_chunks32 _ a484_s1_0 a484_s1_1 a484_s1_2
    a484_s1_3 a484_s1_4 a484_s1_5 a484_s1_6 a484_s1_7 a484_s1_8 a484_s1_9 a484_s1_10
    a484_s1_11 a484_s1_12 a484_s1_13 a484_s1_14 a484_s1_15)

private lemma a484_3_eq : ∀ k ≤ 484, get16 a484_3_c k = aPow 3 k :=
  step16_transfer (by decide) a484_2_eq (range_485_of_chunks32 _ a484_s2_0 a484_s2_1 a484_s2_2
    a484_s2_3 a484_s2_4 a484_s2_5 a484_s2_6 a484_s2_7 a484_s2_8 a484_s2_9 a484_s2_10
    a484_s2_11 a484_s2_12 a484_s2_13 a484_s2_14 a484_s2_15)

private lemma a484_4_eq : ∀ k ≤ 484, get16 a484_4_c k = aPow 4 k :=
  step16_transfer (by decide) a484_3_eq (range_485_of_chunks32 _ a484_s3_0 a484_s3_1 a484_s3_2
    a484_s3_3 a484_s3_4 a484_s3_5 a484_s3_6 a484_s3_7 a484_s3_8 a484_s3_9 a484_s3_10
    a484_s3_11 a484_s3_12 a484_s3_13 a484_s3_14 a484_s3_15)

private lemma a484_5_eq : ∀ k ≤ 484, get16 a484_5_c k = aPow 5 k :=
  step16_transfer (by decide) a484_4_eq (range_485_of_chunks32 _ a484_s4_0 a484_s4_1 a484_s4_2
    a484_s4_3 a484_s4_4 a484_s4_5 a484_s4_6 a484_s4_7 a484_s4_8 a484_s4_9 a484_s4_10
    a484_s4_11 a484_s4_12 a484_s4_13 a484_s4_14 a484_s4_15)

private lemma a484_6_eq : ∀ k ≤ 484, get16 a484_6_c k = aPow 6 k :=
  step16_transfer (by decide) a484_5_eq (range_485_of_chunks32 _ a484_s5_0 a484_s5_1 a484_s5_2
    a484_s5_3 a484_s5_4 a484_s5_5 a484_s5_6 a484_s5_7 a484_s5_8 a484_s5_9 a484_s5_10
    a484_s5_11 a484_s5_12 a484_s5_13 a484_s5_14 a484_s5_15)

private lemma a484_7_eq : ∀ k ≤ 484, get16 a484_7_c k = aPow 7 k :=
  step16_transfer (by decide) a484_6_eq (range_485_of_chunks32 _ a484_s6_0 a484_s6_1 a484_s6_2
    a484_s6_3 a484_s6_4 a484_s6_5 a484_s6_6 a484_s6_7 a484_s6_8 a484_s6_9 a484_s6_10
    a484_s6_11 a484_s6_12 a484_s6_13 a484_s6_14 a484_s6_15)

private lemma a484_8_eq : ∀ k ≤ 484, get16 a484_8_c k = aPow 8 k :=
  step16_transfer (by decide) a484_7_eq (range_485_of_chunks32 _ a484_s7_0 a484_s7_1 a484_s7_2
    a484_s7_3 a484_s7_4 a484_s7_5 a484_s7_6 a484_s7_7 a484_s7_8 a484_s7_9 a484_s7_10
    a484_s7_11 a484_s7_12 a484_s7_13 a484_s7_14 a484_s7_15)

private lemma a484_9_eq : ∀ k ≤ 484, get16 a484_9_c k = aPow 9 k :=
  step16_transfer (by decide) a484_8_eq (range_485_of_chunks32 _ a484_s8_0 a484_s8_1 a484_s8_2
    a484_s8_3 a484_s8_4 a484_s8_5 a484_s8_6 a484_s8_7 a484_s8_8 a484_s8_9 a484_s8_10
    a484_s8_11 a484_s8_12 a484_s8_13 a484_s8_14 a484_s8_15)

private lemma a484_10_eq : ∀ k ≤ 484, get16 a484_10_c k = aPow 10 k :=
  step16_transfer (by decide) a484_9_eq (range_485_of_chunks32 _ a484_s9_0 a484_s9_1 a484_s9_2
    a484_s9_3 a484_s9_4 a484_s9_5 a484_s9_6 a484_s9_7 a484_s9_8 a484_s9_9 a484_s9_10
    a484_s9_11 a484_s9_12 a484_s9_13 a484_s9_14 a484_s9_15)

private lemma a484_11_eq : ∀ k ≤ 484, get16 a484_11_c k = aPow 11 k :=
  step16_transfer (by decide) a484_10_eq (range_485_of_chunks32 _ a484_s10_0 a484_s10_1 a484_s10_2
    a484_s10_3 a484_s10_4 a484_s10_5 a484_s10_6 a484_s10_7 a484_s10_8 a484_s10_9 a484_s10_10
    a484_s10_11 a484_s10_12 a484_s10_13 a484_s10_14 a484_s10_15)

private lemma a484_12_eq : ∀ k ≤ 484, get16 a484_12_c k = aPow 12 k :=
  step16_transfer (by decide) a484_11_eq (range_485_of_chunks32 _ a484_s11_0 a484_s11_1 a484_s11_2
    a484_s11_3 a484_s11_4 a484_s11_5 a484_s11_6 a484_s11_7 a484_s11_8 a484_s11_9 a484_s11_10
    a484_s11_11 a484_s11_12 a484_s11_13 a484_s11_14 a484_s11_15)

private lemma a484_15_eq {k : ℕ} (hk : k ≤ 484) :
    dotSign16 false a484_8_c a484_7_c k = aPow 15 k := by
  have hd := dotSign16_eq (s := false) (N := 484) (m₁ := 8) (m₂ := 7) hk (by omega)
    a484_8_eq a484_7_eq
  simpa [intCauchyMul_aPow] using hd

private lemma a484_16_eq {k : ℕ} (hk : k ≤ 484) :
    dotSign16 false a484_8_c a484_8_c k = aPow 16 k := by
  have hd := dotSign16_eq (s := false) (N := 484) (m₁ := 8) (m₂ := 8) hk (by omega)
    a484_8_eq a484_8_eq
  simpa [intCauchyMul_aPow] using hd

private def f17_kernel (k : ℕ) : ℤ :=
  -4 * dotSign16 true a484_8_c a484_7_c k +
    4 * dotSign16 true a484_4_c a484_11_c k +
    if k % 2 = 1 then -dotSign16 false a484_8_c a484_7_c k else dotSign16 false a484_8_c a484_7_c k

private lemma f17Z_eq_kernel {k : ℕ} (hk : k ≤ 484) : f17Z k = f17_kernel k := by
  unfold f17Z f17_kernel
  have hd1 := dotSign16_eq (s := true) (N := 484) (m₁ := 8) (m₂ := 7) hk (by omega)
    a484_8_eq a484_7_eq
  have hd2 := dotSign16_eq (s := true) (N := 484) (m₁ := 4) (m₂ := 11) hk (by omega)
    a484_4_eq a484_11_eq
  simp only [if_true] at hd1 hd2
  rw [hd1, hd2, a484_15_eq hk, bPow_eq_sign_aPow, sign_neg_one_ite]

private def jac11_k (n : ℕ) : ℤ :=
  if n % 11 = 0 then 0 else
    if n % 11 = 1 ∨ n % 11 = 3 ∨ n % 11 = 4 ∨ n % 11 = 5 ∨ n % 11 = 9 then 1 else -1

private lemma jac11_k_eq (n : ℕ) : jacobiSym (n : ℤ) 11 = jac11_k n := by
  rw [jacobiSym_11_eval, jac11_k]
  have hm : (n : ℤ) % 11 = ((n % 11 : ℕ) : ℤ) := by omega
  rw [hm]
  have hr : n % 11 = 0 ∨ n % 11 = 1 ∨ n % 11 = 2 ∨ n % 11 = 3 ∨ n % 11 = 4 ∨ n % 11 = 5 ∨
      n % 11 = 6 ∨ n % 11 = 7 ∨ n % 11 = 8 ∨ n % 11 = 9 ∨ n % 11 = 10 := by omega
  rcases hr with h | h | h | h | h | h | h | h | h | h | h <;> simp [h]

private def tf17_kernel (n : ℕ) : ℤ :=
  f17_kernel (121 * n) - 11 ^ 6 * jac11_k n * f17_kernel n +
    if 121 ∣ n then 11 ^ 13 * f17_kernel (n / 121) else 0

private def b_kernel (n : ℕ) : ℤ :=
  if n % 2 = 1 then -get16 a484_1_c n else get16 a484_1_c n

private def btf17_kernel (n : ℕ) : ℤ :=
  ((List.range (n + 1)).map (fun i => b_kernel i * tf17_kernel (n - i))).sum

private lemma intCauchyMul_eq_list_range (u v : ℕ → ℤ) (n : ℕ) :
    intCauchyMul u v n = ((List.range (n + 1)).map (fun i => u i * v (n - i))).sum := by
  rw [intCauchyMul]
  have hsum : ∑ p ∈ HasAntidiagonal.antidiagonal n, u p.1 * v p.2 =
      ∑ i ∈ Finset.range (n + 1), u i * v (n - i) := by
    refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
    · intro p hp
      rw [HasAntidiagonal.mem_antidiagonal] at hp
      rw [Finset.mem_range]; omega
    · intro p₁ hp₁ p₂ hp₂ h
      rw [HasAntidiagonal.mem_antidiagonal] at hp₁ hp₂
      ext <;> omega
    · intro i hi
      rw [Finset.mem_range] at hi
      exact ⟨(i, n - i), HasAntidiagonal.mem_antidiagonal.mpr (by omega), rfl⟩
    · intro p hp
      rw [HasAntidiagonal.mem_antidiagonal] at hp
      rw [show n - p.1 = p.2 by omega]
  have hrange : ∀ m : ℕ, ∑ i ∈ Finset.range m, u i * v (n - i) =
      ((List.range m).map (fun i => u i * v (n - i))).sum := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append, ih]
      simp
  rw [hsum, hrange]

private lemma b_kernel_eq {n : ℕ} (hn : n ≤ 484) : bZ n = b_kernel n := by
  rw [bZ_eq_sign_aZ, sign_neg_one_ite, ← aZ_eq_of_le_484 n hn, b_kernel]

private lemma tf17Z_eq_kernel {n : ℕ} (hn : n ≤ 4) : tf17Z n = tf17_kernel n := by
  unfold tf17Z tf17_kernel
  rw [f17Z_eq_kernel (by omega), f17Z_eq_kernel (by omega), jac11_k_eq]
  split_ifs with hdiv
  · rw [f17Z_eq_kernel (by omega)]
  · rfl

private lemma btf17Z_eq_kernel {n : ℕ} (hn : n ≤ 4) : btf17Z n = btf17_kernel n := by
  rw [btf17Z, intCauchyMul_eq_list_range, btf17_kernel]
  congr 1
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range] at hi
  rw [b_kernel_eq (by omega), tf17Z_eq_kernel (by omega)]

private def poly_btf17_kernel (n : ℕ) : ℤ :=
  58608316038672 * dotSign16 true a484_8_c a484_8_c n -
    58608316038672 * dotSign16 true a484_4_c a484_12_c n +
    34522712143932 * (if n % 2 = 1 then -dotSign16 false a484_8_c a484_8_c n else
      dotSign16 false a484_8_c a484_8_c n)

private lemma btf17_sturm_0 : btf17_kernel 0 = poly_btf17_kernel 0 := by decide
private lemma btf17_sturm_1 : btf17_kernel 1 = poly_btf17_kernel 1 := by decide
private lemma btf17_sturm_2 : btf17_kernel 2 = poly_btf17_kernel 2 := by decide
private lemma btf17_sturm_3 : btf17_kernel 3 = poly_btf17_kernel 3 := by decide
private lemma btf17_sturm_4 : btf17_kernel 4 = poly_btf17_kernel 4 := by decide

private noncomputable def bTF17_poly_mf : ModularForm Γ₀4 8 :=
  (58608316038672 : ℝ) • A8B8_mf - (58608316038672 : ℝ) • A4B12_mf +
    (34522712143932 : ℝ) • B16_mf

private lemma qExpansion_bTF17_poly_coeff (n : ℕ) :
    PowerSeries.coeff n (qExpansion 1 bTF17_poly_mf) =
      ((58608316038672 * intCauchyMul (aPow 8) (bPow 8) n -
        58608316038672 * intCauchyMul (aPow 4) (bPow 12) n +
        34522712143932 * bPow 16 n : ℤ) : ℂ) := by
  dsimp only [bTF17_poly_mf]
  rw [FunLike.coe_add, ModularForm.qExpansion_add one_pos one_mem_strictPeriods_Gamma04,
    FunLike.coe_sub, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_Gamma04,
    qExpansion_real_smul, qExpansion_real_smul, qExpansion_real_smul]
  simp only [map_add, map_sub, PowerSeries.coeff_smul, smul_eq_mul, qExpansion_A8B8_coeff,
    qExpansion_A4B12_coeff, qExpansion_B16_coeff]
  push_cast; ring

private lemma poly_btf17_eq_kernel {n : ℕ} (hn : n ≤ 484) :
    58608316038672 * intCauchyMul (aPow 8) (bPow 8) n -
        58608316038672 * intCauchyMul (aPow 4) (bPow 12) n +
        34522712143932 * bPow 16 n =
      poly_btf17_kernel n := by
  unfold poly_btf17_kernel
  have hd1 := dotSign16_eq (s := true) (N := 484) (m₁ := 8) (m₂ := 8) hn (by omega)
    a484_8_eq a484_8_eq
  have hd2 := dotSign16_eq (s := true) (N := 484) (m₁ := 4) (m₂ := 12) hn (by omega)
    a484_4_eq a484_12_eq
  simp only [if_true] at hd1 hd2
  rw [hd1, hd2, a484_16_eq hn, bPow_eq_sign_aPow, sign_neg_one_ite]

private lemma B_TF17_eq_poly : B_TF17 = bTF17_poly_mf := by
  rw [← sub_eq_zero]
  refine sturm_bound_Gamma04 (B_TF17 - bTF17_poly_mf) fun n hn => ?_
  rw [FunLike.coe_sub, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_Gamma04, map_sub,
    qExpansion_coeff_B_TF17, qExpansion_bTF17_poly_coeff, btf17Z_eq_kernel hn,
    poly_btf17_eq_kernel (by omega)]
  have heq : btf17_kernel n = poly_btf17_kernel n := by
    interval_cases n
    · exact btf17_sturm_0
    · exact btf17_sturm_1
    · exact btf17_sturm_2
    · exact btf17_sturm_3
    · exact btf17_sturm_4
  rw [heq, sub_self]

private lemma btf17Z_eq_poly (n : ℕ) :
    btf17Z n =
      58608316038672 * intCauchyMul (aPow 8) (bPow 8) n -
        58608316038672 * intCauchyMul (aPow 4) (bPow 12) n +
        34522712143932 * bPow 16 n := by
  have hq := congr_arg (fun f : ModularForm Γ₀4 8 => PowerSeries.coeff n (qExpansion 1 f))
    B_TF17_eq_poly
  rw [qExpansion_coeff_B_TF17, qExpansion_bTF17_poly_coeff] at hq
  exact Int.cast_injective hq

private noncomputable def TF17_S : WeiMod17.S :=
  PowerSeries.mk (fun n => (tf17Z n : WeiMod17.K))

private lemma f17Z_cast_mod17 (n : ℕ) :
    ((f17Z n : ℤ) : WeiMod17.K) = PowerSeries.coeff n (WeiMod17.U 17 WeiMod17.overG) := by
  rw [f17Z, U17_overG_eq]
  have h1 := intCauchyMul_cast_mod17 (aPow 8) (bPow 7) (WeiMod17.A ^ 8) (WeiMod17.B ^ 7)
    (aPow_cast_mod17 8) (bPow_cast_mod17 7) n
  have h2 := intCauchyMul_cast_mod17 (aPow 4) (bPow 11) (WeiMod17.A ^ 4) (WeiMod17.B ^ 11)
    (aPow_cast_mod17 4) (bPow_cast_mod17 11) n
  have h3 := bPow_cast_mod17 15 n
  have hring :
      WeiMod17.B ^ 7 * (PowerSeries.C (-4 : WeiMod17.K) * WeiMod17.A ^ 8 +
          PowerSeries.C (4 : WeiMod17.K) * WeiMod17.A ^ 4 * WeiMod17.B ^ 4 + WeiMod17.B ^ 8) =
        PowerSeries.C (-4 : WeiMod17.K) * (WeiMod17.A ^ 8 * WeiMod17.B ^ 7) +
          PowerSeries.C (4 : WeiMod17.K) * (WeiMod17.A ^ 4 * WeiMod17.B ^ 11) +
          WeiMod17.B ^ 15 := by
    ring
  rw [hring, map_add, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
  push_cast
  rw [h1, h2, h3]

private lemma TF17_sub_8_F17 :
    TF17_S - PowerSeries.C (8 : WeiMod17.K) * WeiMod17.U 17 WeiMod17.overG =
      PowerSeries.C (12 : WeiMod17.K) *
        (WeiMod17.A ^ 4 * WeiMod17.B ^ 7 * (WeiMod17.A ^ 4 - WeiMod17.B ^ 4)) := by
  have hBmul :
      WeiMod17.B * TF17_S =
        WeiMod17.B * (WeiMod17.B ^ 7 *
          (PowerSeries.C (14 : WeiMod17.K) * WeiMod17.A ^ 8 -
            PowerSeries.C (14 : WeiMod17.K) * WeiMod17.A ^ 4 * WeiMod17.B ^ 4 +
            PowerSeries.C (8 : WeiMod17.K) * WeiMod17.B ^ 8)) := by
    ext n
    have hL := intCauchyMul_cast_mod17 bZ tf17Z WeiMod17.B TF17_S
      bZ_cast_mod17 (fun m => by simp [TF17_S]) n
    change PowerSeries.coeff n (WeiMod17.B * TF17_S) = _
    rw [← hL, show intCauchyMul bZ tf17Z n = btf17Z n from rfl, btf17Z_eq_poly n]
    have h88 := intCauchyMul_cast_mod17 (aPow 8) (bPow 8) (WeiMod17.A ^ 8) (WeiMod17.B ^ 8)
      (aPow_cast_mod17 8) (bPow_cast_mod17 8) n
    have h412 := intCauchyMul_cast_mod17 (aPow 4) (bPow 12) (WeiMod17.A ^ 4) (WeiMod17.B ^ 12)
      (aPow_cast_mod17 4) (bPow_cast_mod17 12) n
    have h16 := bPow_cast_mod17 16 n
    have hRring :
        WeiMod17.B * (WeiMod17.B ^ 7 *
            (PowerSeries.C (14 : WeiMod17.K) * WeiMod17.A ^ 8 -
              PowerSeries.C (14 : WeiMod17.K) * WeiMod17.A ^ 4 * WeiMod17.B ^ 4 +
              PowerSeries.C (8 : WeiMod17.K) * WeiMod17.B ^ 8)) =
          PowerSeries.C (14 : WeiMod17.K) * (WeiMod17.A ^ 8 * WeiMod17.B ^ 8) -
            PowerSeries.C (14 : WeiMod17.K) * (WeiMod17.A ^ 4 * WeiMod17.B ^ 12) +
            PowerSeries.C (8 : WeiMod17.K) * WeiMod17.B ^ 16 := by
      ring
    rw [hRring, map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_C_mul]
    have hc1 : (58608316038672 : WeiMod17.K) = 14 := by decide
    have hc2 : (34522712143932 : WeiMod17.K) = 8 := by decide
    push_cast
    rw [hc1, hc2, h88, h412, h16]
  have hTF :
      TF17_S = WeiMod17.B ^ 7 *
        (PowerSeries.C (14 : WeiMod17.K) * WeiMod17.A ^ 8 -
          PowerSeries.C (14 : WeiMod17.K) * WeiMod17.A ^ 4 * WeiMod17.B ^ 4 +
          PowerSeries.C (8 : WeiMod17.K) * WeiMod17.B ^ 8) :=
    WeiMod17.isUnit_B.mul_right_inj.mp hBmul
  rw [hTF, U17_overG_eq]
  have hc17_1 : (14 : WeiMod17.K) - 8 * (-4) = 12 := by decide
  have hc17_3 : -(14 : WeiMod17.K) - 8 * 4 = -12 := by decide
  have hC1 : PowerSeries.C (14 : WeiMod17.K) -
      PowerSeries.C (8 : WeiMod17.K) * PowerSeries.C (-4 : WeiMod17.K) =
      PowerSeries.C (12 : WeiMod17.K) := by
    rw [← map_mul, ← map_sub, hc17_1]
  have hC2 : PowerSeries.C (8 : WeiMod17.K) -
      PowerSeries.C (8 : WeiMod17.K) * PowerSeries.C (1 : WeiMod17.K) = 0 := by
    simp
  have hC3 : -PowerSeries.C (14 : WeiMod17.K) -
      PowerSeries.C (8 : WeiMod17.K) * PowerSeries.C (4 : WeiMod17.K) =
      -PowerSeries.C (12 : WeiMod17.K) := by
    rw [← map_neg, ← map_mul, ← map_sub, hc17_3, map_neg]
  calc
    WeiMod17.B ^ 7 * (PowerSeries.C (14 : WeiMod17.K) * WeiMod17.A ^ 8 -
        PowerSeries.C (14 : WeiMod17.K) * WeiMod17.A ^ 4 * WeiMod17.B ^ 4 +
        PowerSeries.C (8 : WeiMod17.K) * WeiMod17.B ^ 8) -
      PowerSeries.C (8 : WeiMod17.K) * (WeiMod17.B ^ 7 *
        (PowerSeries.C (-4 : WeiMod17.K) * WeiMod17.A ^ 8 +
          PowerSeries.C (4 : WeiMod17.K) * WeiMod17.A ^ 4 * WeiMod17.B ^ 4 + WeiMod17.B ^ 8))
      = (PowerSeries.C (14 : WeiMod17.K) -
            PowerSeries.C (8 : WeiMod17.K) * PowerSeries.C (-4 : WeiMod17.K)) *
          (WeiMod17.A ^ 8 * WeiMod17.B ^ 7) +
        (-PowerSeries.C (14 : WeiMod17.K) -
            PowerSeries.C (8 : WeiMod17.K) * PowerSeries.C (4 : WeiMod17.K)) *
          (WeiMod17.A ^ 4 * WeiMod17.B ^ 11) +
        (PowerSeries.C (8 : WeiMod17.K) -
            PowerSeries.C (8 : WeiMod17.K) * PowerSeries.C (1 : WeiMod17.K)) *
          WeiMod17.B ^ 15 := by
          simp only [map_one]
          ring
    _ = PowerSeries.C (12 : WeiMod17.K) * (WeiMod17.A ^ 8 * WeiMod17.B ^ 7) +
        (-PowerSeries.C (12 : WeiMod17.K)) * (WeiMod17.A ^ 4 * WeiMod17.B ^ 11) +
        0 * WeiMod17.B ^ 15 := by rw [hC1, hC2, hC3]
    _ = PowerSeries.C (12 : WeiMod17.K) *
        (WeiMod17.A ^ 4 * WeiMod17.B ^ 7 * (WeiMod17.A ^ 4 - WeiMod17.B ^ 4)) := by ring

end ModularH3

theorem OMA.solution : OMA.R_arxiv_2603_08510_R1.H3 := by
  intro n hn
  have hmod8 : n % 8 = 3 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with h | h | h | h | h <;> omega
  have hndvd121 : ¬ (121 ∣ n) := by
    intro h
    obtain ⟨k, rfl⟩ := h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with h | h | h | h | h <;> omega
  have hjac : jacobiSym (n : ℤ) 11 = -1 := by
    rw [ModularH3.jacobiSym_11_eval]
    have hm11 : (n : ℤ) % 11 = ((n % 11 : ℕ) : ℤ) := by omega
    have hn11 : n % 11 = 2 ∨ n % 11 = 6 ∨ n % 11 = 7 ∨ n % 11 = 8 ∨ n % 11 = 10 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hn
      rcases hn with h | h | h | h | h <;> omega
    rw [hm11]
    rcases hn11 with h | h | h | h | h <;> simp [h]
  have hrem : PowerSeries.coeff n
      (ModularH3.TF17_S - PowerSeries.C (8 : WeiMod17.K) * WeiMod17.U 17 WeiMod17.overG) = 0 := by
    rw [ModularH3.TF17_sub_8_F17, PowerSeries.coeff_C_mul,
      WeiMod17.coeff_rem_mod8_eq_zero n hmod8, mul_zero]
  rw [map_sub, PowerSeries.coeff_C_mul] at hrem
  have hTFn : PowerSeries.coeff n ModularH3.TF17_S = ((ModularH3.tf17Z n : ℤ) : WeiMod17.K) := by
    simp [ModularH3.TF17_S]
  rw [hTFn, ModularH3.tf17Z, hjac, if_neg hndvd121] at hrem
  have h11p6 : (-1771561 : WeiMod17.K) = -8 := by decide
  have hf_n : ((ModularH3.f17Z n : ℤ) : WeiMod17.K) =
      PowerSeries.coeff n (WeiMod17.U 17 WeiMod17.overG) := ModularH3.f17Z_cast_mod17 n
  have hf121 : ((ModularH3.f17Z (121 * n) : ℤ) : WeiMod17.K) = 0 := by
    push_cast at hrem
    rw [h11p6, hf_n] at hrem
    linear_combination hrem
  have hcoeff : PowerSeries.coeff (17 * 11 ^ 2 * n) WeiMod17.overG = 0 := by
    rw [show 17 * 11 ^ 2 * n = 17 * (121 * n) by ring,
      ← WeiMod17.coeff_U 17 WeiMod17.overG (121 * n), ← ModularH3.f17Z_cast_mod17 (121 * n), hf121]
  rw [WeiMod17.coeff_overG] at hcoeff
  have hmod17 : _ ≡ 0 [MOD 17] :=
    (ZMod.natCast_eq_natCast_iff _ 0 17).mp (by simpa using hcoeff)
  exact Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using hmod17)



