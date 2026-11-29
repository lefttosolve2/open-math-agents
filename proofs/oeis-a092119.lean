import OMAStatements.S_oeis_a092119
import Mathlib

namespace OMA.A092119H
open PowerSeries

abbrev R := PowerSeries ℚ

lemma hs2 : HasSubst ((X : R) ^ 2) := HasSubst.of_constantCoeff_zero' (by simp)

noncomputable def σ : R →ₐ[ℚ] R := substAlgHom hs2

lemma σ_X : σ X = (X : R) ^ 2 := by
  simp [σ, substAlgHom_X]

lemma σ_X_pow (k : ℕ) : σ ((X : R) ^ k) = X ^ (2 * k) := by
  rw [map_pow, σ_X, ← pow_mul]

lemma coeff_σ (f : R) (n : ℕ) :
    coeff n (σ f) = if 2 ∣ n then coeff (n / 2) f else 0 := by
  simp only [σ, coe_substAlgHom]
  rw [coeff_subst' hs2]
  simp_rw [← pow_mul, coeff_X_pow]
  split_ifs with h
  · obtain ⟨k, rfl⟩ := h
    rw [finsum_eq_single _ k]
    · simp
    · intro d hd
      have : 2 * k ≠ 2 * d := by omega
      simp [this]
  · rw [finsum_eq_zero_of_forall_eq_zero]
    intro d
    have : n ≠ 2 * d := by rintro rfl; exact h ⟨d, rfl⟩
    simp [this]


noncomputable def u (k : ℕ) : R := (1 - X ^ k : R)⁻¹

lemma cc_one_sub (k : ℕ) (hk : 1 ≤ k) : constantCoeff (1 - X ^ k : R) ≠ 0 := by
  simp [map_sub, constantCoeff_X, zero_pow (by omega : k ≠ 0)]

lemma one_sub_mul_u (k : ℕ) (hk : 1 ≤ k) : (1 - X ^ k : R) * u k = 1 :=
  PowerSeries.mul_inv_cancel _ (cc_one_sub k hk)

lemma u_sub_one (k : ℕ) (hk : 1 ≤ k) : u k - 1 = X ^ k * u k := by
  have := one_sub_mul_u k hk
  linear_combination this

lemma σ_u (k : ℕ) (hk : 1 ≤ k) : σ (u k) = u (2 * k) := by
  have h := congrArg σ (one_sub_mul_u k hk)
  rw [map_mul, map_sub, map_one, σ_X_pow] at h
  unfold u
  rw [PowerSeries.eq_inv_iff_mul_eq_one (cc_one_sub (2 * k) (by omega)), mul_comm]
  exact h

lemma dvd_mul_sub_one {m : ℕ} {f g : R} (hf : X ^ m ∣ f - 1) (hg : X ^ m ∣ g - 1) :
    X ^ m ∣ f * g - 1 := by
  have : f * g - 1 = f * (g - 1) + (f - 1) := by ring
  rw [this]; exact dvd_add (dvd_mul_of_dvd_right hg _) hf

lemma dvd_prod_sub_one {m : ℕ} {ι : Type*} (s : Finset ι) (F : ι → R)
    (h : ∀ i ∈ s, X ^ m ∣ F i - 1) : X ^ m ∣ (∏ i ∈ s, F i) - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact dvd_mul_sub_one (h a (by simp)) (ih fun i hi => h i (by simp [hi]))

lemma dvd_pow_sub_one {m : ℕ} {f : R} (hf : X ^ m ∣ f - 1) (r : ℕ) : X ^ m ∣ f ^ r - 1 := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ]; exact dvd_mul_sub_one ih hf

lemma coeff_mul_of_dvd {d : ℕ} {f g : R} (hg : X ^ (d + 1) ∣ g - 1) :
    coeff d (f * g) = coeff d f := by
  have : f * g = f + f * (g - 1) := by ring
  rw [this, map_add]
  have h2 : X ^ (d + 1) ∣ f * (g - 1) := dvd_mul_of_dvd_right hg _
  rw [X_pow_dvd_iff] at h2
  rw [h2 d (by omega), add_zero]

lemma u_dvd {d k : ℕ} (hk : d + 1 ≤ k) : X ^ (d + 1) ∣ u k - 1 := by
  rw [u_sub_one k (by omega)]
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ hk) _

/-- stability of truncated products -/
lemma coeff_prod_Icc_stable (e : ℕ → ℕ) (d N : ℕ) (hN : d ≤ N) :
    coeff d (∏ k ∈ Finset.Icc 1 N, u k ^ e k) = coeff d (∏ k ∈ Finset.Icc 1 d, u k ^ e k) := by
  have hsplit : Finset.Icc 1 N = Finset.Icc 1 d ∪ Finset.Icc (d + 1) N := by
    ext x; simp; omega
  have hdisj : Disjoint (Finset.Icc 1 d) (Finset.Icc (d + 1) N) := by
    rw [Finset.disjoint_left]; intro x h1 h2; simp at h1 h2; omega
  rw [hsplit, Finset.prod_union hdisj]
  apply coeff_mul_of_dvd
  apply dvd_prod_sub_one
  intro k hk
  simp at hk
  exact dvd_pow_sub_one (u_dvd hk.1) _


open scoped PowerSeries.WithPiTopology in
lemma tsum_eq_u (i : ℕ) : (∑' j : ℕ, (X : R) ^ ((i + 1) * j)) = u (i + 1) := by
  have h := PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (R := ℚ) (f := (X : R) ^ (i + 1))
    (by simp)
  simp_rw [pow_mul]
  unfold u
  rw [PowerSeries.eq_inv_iff_mul_eq_one (cc_one_sub (i + 1) (by omega))]
  exact h

lemma prod_range_eq_Icc (n : ℕ) (F : ℕ → R) :
    ∏ i ∈ Finset.range n, F (i + 1) = ∏ k ∈ Finset.Icc 1 n, F k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hI : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by ext x; simp; omega
    rw [Finset.prod_range_succ, ih, hI, Finset.prod_insert (by simp)]
    ring

open scoped PowerSeries.WithPiTopology in
lemma p_eq_coeff (n : ℕ) :
    ((OMA.S_oeis_a092119.p n : ℕ) : ℚ) = coeff n (∏ k ∈ Finset.Icc 1 n, u k) := by
  have hP := Nat.Partition.hasProd_powerSeriesMk_card_restricted ℚ (fun _ => True)
  simp only [if_true] at hP
  simp_rw [tsum_eq_u] at hP
  have hcard : ∀ m, (Finset.card (Nat.Partition.restricted m fun _ => True) : ℚ)
      = (OMA.S_oeis_a092119.p m : ℚ) := by
    intro m
    simp [Nat.Partition.restricted, OMA.S_oeis_a092119.p]
  simp_rw [hcard] at hP
  rw [HasProd, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto] at hP
  have ht := hP n
  rw [coeff_mk] at ht
  have hc : Filter.Tendsto (fun s : Finset ℕ => coeff n (∏ i ∈ s, u (i + 1))) Filter.atTop
      (nhds (coeff n (∏ k ∈ Finset.Icc 1 n, u k))) := by
    apply tendsto_const_nhds.congr'
    rw [Filter.EventuallyEq, Filter.eventually_atTop]
    refine ⟨Finset.range n, fun s hs => ?_⟩
    rw [← Finset.prod_sdiff hs, mul_comm, coeff_mul_of_dvd, prod_range_eq_Icc]
    apply dvd_prod_sub_one
    intro i hi
    simp at hi
    exact u_dvd (by omega)
  exact tendsto_nhds_unique ht hc


open OMA.S_oeis_a092119 in
noncomputable def Ap (N : ℕ) : R := ∏ k ∈ Finset.Icc 1 N, u k ^ ruler k

noncomputable def Up (N : ℕ) : R := ∏ k ∈ Finset.Icc 1 N, u k

open OMA.S_oeis_a092119 in
lemma a_eq (n : ℕ) : a n = coeff n (Ap n) := rfl

open OMA.S_oeis_a092119 in
lemma coeff_Ap {n N : ℕ} (h : n ≤ N) : coeff n (Ap N) = a n := by
  rw [a_eq, Ap, Ap, coeff_prod_Icc_stable _ n N h]

open OMA.S_oeis_a092119 in
lemma coeff_Up {n N : ℕ} (h : n ≤ N) : coeff n (Up N) = (p n : ℚ) := by
  have := coeff_prod_Icc_stable (fun _ => 1) n N h
  simp only [pow_one] at this
  rw [Up, this, p_eq_coeff]

open OMA.S_oeis_a092119 in
lemma ruler_eq (k : ℕ) (hk : 1 ≤ k) : ruler k = padicValNat 2 k + 1 := by
  unfold ruler
  rw [padicValNat.mul (by norm_num) (by omega)]
  simp; ring

lemma padic_two_mul (j : ℕ) (hj : 1 ≤ j) : padicValNat 2 (2 * j) = padicValNat 2 j + 1 := by
  rw [padicValNat.mul (by norm_num) (by omega)]
  simp; ring

open OMA.S_oeis_a092119 in
lemma σ_Ap (N : ℕ) : σ (Ap N) = ∏ j ∈ Finset.Icc 1 N, u (2 * j) ^ ruler j := by
  rw [Ap, map_prod]
  apply Finset.prod_congr rfl
  intro j hj
  simp at hj
  rw [map_pow, σ_u j hj.1]

open OMA.S_oeis_a092119 in
lemma Ap_double (N : ℕ) : Ap (2 * N) = Up (2 * N) * σ (Ap N) := by
  have h1 : Ap (2 * N) = Up (2 * N) * ∏ k ∈ Finset.Icc 1 (2 * N), u k ^ padicValNat 2 k := by
    rw [Ap, Up, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro k hk
    simp at hk
    rw [ruler_eq k hk.1, pow_succ]; ring
  rw [h1, σ_Ap]
  congr 1
  have h2 : ∏ j ∈ Finset.Icc 1 N, u (2 * j) ^ ruler j
      = ∏ k ∈ (Finset.Icc 1 N).image (fun j => 2 * j), u k ^ padicValNat 2 k := by
    rw [Finset.prod_image (by intro x _ y _ h; simp at h; omega)]
    apply Finset.prod_congr rfl
    intro j hj
    simp at hj
    rw [ruler_eq j hj.1, padic_two_mul j hj.1]
  rw [h2]
  symm
  apply Finset.prod_subset
  · intro k hk
    simp at hk ⊢
    omega
  · intro k hk hk'
    have hodd : ¬ 2 ∣ k := by
      rintro ⟨j, rfl⟩
      apply hk'
      simp at hk ⊢
      omega
    rw [padicValNat.eq_zero_of_not_dvd hodd, pow_zero]


lemma dvd_of_coeff (f g : R) (n : ℕ) (h : ∀ m ≤ n, coeff m f = coeff m g) :
    X ^ (n + 1) ∣ f - g := by
  rw [X_pow_dvd_iff]
  intro m hm
  rw [map_sub, h m (by omega), sub_self]

open OMA.S_oeis_a092119 in
noncomputable def Am : R := mk a

open OMA.S_oeis_a092119 in
noncomputable def Pm : R := mk fun n => (p n : ℚ)

open OMA.S_oeis_a092119 in
lemma a_zero : a 0 = 1 := by simp [a_eq, Ap]

lemma key : Pm * σ Am = Am := by
  ext n
  rw [← sub_eq_zero, ← map_sub]
  have h1 : X ^ (n + 1) ∣ Pm - Up (2 * n) := dvd_of_coeff _ _ n (fun m hm => by
    rw [Pm, coeff_mk, coeff_Up (by omega)])
  have h2 : X ^ (n + 1) ∣ σ Am - σ (Ap n) := dvd_of_coeff _ _ n (fun m hm => by
    rw [coeff_σ, coeff_σ, Am, coeff_mk]
    split_ifs
    · rw [coeff_Ap (by omega)]
    · rfl)
  have h3 : X ^ (n + 1) ∣ Ap (2 * n) - Am := dvd_of_coeff _ _ n (fun m hm => by
    rw [Am, coeff_mk, coeff_Ap (by omega)])
  have e : Pm * σ Am - Am = (Pm - Up (2 * n)) * σ Am + Up (2 * n) * (σ Am - σ (Ap n))
      + (Ap (2 * n) - Am) := by
    rw [Ap_double]; ring
  have hd : X ^ (n + 1) ∣ Pm * σ Am - Am := by
    rw [e]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_right h2 _)) h3
  rw [X_pow_dvd_iff] at hd
  simpa using hd n (by omega)

open OMA.S_oeis_a092119 in
lemma E_eq : (mk fun n => if 2 ∣ n then a (n / 2) else 0 : R) = σ Am := by
  ext n
  rw [coeff_mk, coeff_σ, Am, coeff_mk]

open OMA.S_oeis_a092119 in
lemma part2 : PowerSeries.mk (fun n => (p n : ℚ)) =
      PowerSeries.mk a * (PowerSeries.mk fun n => if 2 ∣ n then a (n / 2) else 0)⁻¹ := by
  rw [PowerSeries.eq_mul_inv_iff_mul_eq]
  · rw [E_eq]; exact key
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]; simp [a_zero]


noncomputable def L (V : R) : R := Pm * σ V

open OMA.S_oeis_a092119 in
lemma Lcoeff (V : R) (i : ℕ) :
    coeff i (L V) = ∑ k ∈ Finset.range (i + 1), (M i k : ℚ) * coeff k V := by
  rw [L, coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun b c => coeff c Pm * coeff b (σ V))]
  simp only [Pm, coeff_mk, coeff_σ, mul_ite, mul_zero]
  rw [← Finset.sum_filter]
  have hf : (Finset.range (i + 1)).filter (fun b => 2 ∣ b)
      = (Finset.range (i / 2 + 1)).image (fun k => 2 * k) := by
    ext b; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hb, ⟨k, rfl⟩⟩; exact ⟨k, by omega, rfl⟩
    · rintro ⟨k, hk, rfl⟩; exact ⟨by omega, ⟨k, rfl⟩⟩
  rw [hf, Finset.sum_image (by intro x _ y _ h; simp at h; omega)]
  have hg : ∀ k ∈ Finset.range (i + 1), (M i k : ℚ) * coeff k V
      = if k ∈ Finset.range (i / 2 + 1) then (p (i - 2 * k) : ℚ) * coeff k V else 0 := by
    intro k _
    simp only [M, Finset.mem_range]
    by_cases h : 2 * k ≤ i
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]; simp
  rw [Finset.sum_congr rfl hg, ← Finset.sum_filter]
  have hr : (Finset.range (i + 1)).filter (fun k => k ∈ Finset.range (i / 2 + 1))
      = Finset.range (i / 2 + 1) := by
    ext k; simp; omega
  rw [hr]
  apply Finset.sum_congr rfl
  intro k _
  rw [show 2 * k / 2 = k by omega]

lemma L_sub (V W : R) : L (V - W) = L V - L W := by
  simp [L, map_sub, mul_sub]

lemma iter_sub (m : ℕ) (V W : R) : L^[m] (V - W) = L^[m] V - L^[m] W := by
  induction m generalizing V W with
  | zero => rfl
  | succ m ih => simp only [Function.iterate_succ_apply]; rw [L_sub, ih]

lemma L_dvd {k : ℕ} {V : R} (h : X ^ k ∣ V) : X ^ (2 * k) ∣ L V := by
  obtain ⟨W, rfl⟩ := h
  rw [L, map_mul, σ_X_pow]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

lemma iter_dvd {k : ℕ} {V : R} (h : X ^ k ∣ V) (m : ℕ) : X ^ (k * 2 ^ m) ∣ L^[m] V := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have := L_dvd ih
    rw [show k * 2 ^ (m + 1) = 2 * (k * 2 ^ m) by ring]
    exact this

lemma iter_Am (m : ℕ) : L^[m] Am = Am :=
  Function.iterate_fixed key m

open OMA.S_oeis_a092119 in
lemma T_pow (d m : ℕ) (i j : Fin d) :
    (T d ^ m) i j = coeff (i : ℕ) (L^[m] ((X : R) ^ (j : ℕ))) := by
  induction m generalizing i j with
  | zero =>
    simp only [pow_zero, Function.iterate_zero, id, coeff_X_pow, Matrix.one_apply, Fin.ext_iff]
  | succ m ih =>
    rw [pow_succ', Matrix.mul_apply, Function.iterate_succ_apply', Lcoeff]
    simp only [ih]
    simp only [T, Matrix.of_apply]
    rw [Fin.sum_univ_eq_sum_range (fun k => (M i k : ℚ) * coeff k (L^[m] ((X : R) ^ (j : ℕ)))) d]
    symm
    apply Finset.sum_subset
    · intro k hk; simp at hk ⊢; omega
    · intro k hk hk'
      simp at hk hk'
      simp [M]
      intro h; omega

open OMA.S_oeis_a092119 in
lemma part1 : ∀ d : ℕ, ∀ i j : Fin d, ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
        (T d ^ m) i j = if (j : ℕ) = 0 then a i else 0 := by
  intro d i j
  refine ⟨d, fun m hm => ?_⟩
  rw [T_pow]
  have hi : (i : ℕ) < 2 ^ m := lt_of_lt_of_le i.2 (le_trans hm (Nat.lt_two_pow_self).le)
  split_ifs with hj
  · rw [hj, pow_zero]
    have hX : X ^ 1 ∣ Am - 1 := by
      rw [pow_one, X_dvd_iff, map_sub, Am, ← coeff_zero_eq_constantCoeff_apply, coeff_mk, a_zero]
      simp
    have := iter_dvd hX m
    rw [iter_sub, iter_Am, one_mul, X_pow_dvd_iff] at this
    have h2 := this i hi
    rw [map_sub, sub_eq_zero] at h2
    rw [← h2, Am, coeff_mk]
  · have hX : X ^ 1 ∣ (X : R) ^ (j : ℕ) := pow_dvd_pow _ (by omega)
    have := iter_dvd hX m
    rw [one_mul, X_pow_dvd_iff] at this
    exact this i hi

end OMA.A092119H

open OMA.A092119H in
theorem OMA.solution : type_of% @OMA.S_oeis_a092119.main := ⟨part1, part2⟩
