import OMAStatements.S_mo_136716

namespace CircleCertificate

noncomputable def cheb (k : Fin 6) (x : ℝ) : ℝ :=
  ![1, x, 2*x^2-1, 4*x^3-3*x, 8*x^4-8*x^2+1, 16*x^5-20*x^3+5*x] k

noncomputable def coeff : Fin 6 → ℝ := ![1291/1000, -831/1000, -159/1000, -62/1000, -33/1000, -15/1000]
noncomputable def moment : Fin 6 → ℝ := ![1, 0, -58/100, -20/100, 9/100, 19/100]
noncomputable def major (x : ℝ) : ℝ := ∑ k : Fin 6, coeff k * cheb k x
noncomputable def support (x : ℝ) : ℝ := 1325/1000 - 759/1000*x -
  ∑ k : Fin 4, coeff ⟨k+2, by omega⟩ * moment ⟨k+2, by omega⟩ * cheb ⟨k+2, by omega⟩ x

theorem interval_certificate (f : ℝ → ℝ) (b : Fin 8 → Fin 11 → ℝ)
    (hb : ∀ k i, 0 ≤ b k i)
    (he : ∀ (k : Fin 8) (u : ℝ), f (((k : ℕ) + u) / 8) =
      ∑ i : Fin 11, b k i * u ^ (i : ℕ) * (1-u) ^ (10-(i : ℕ)))
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : 0 ≤ f t := by
  have local_bound (k : Fin 8) (hlo : (k : ℝ)/8 ≤ t) (hhi : t ≤ ((k : ℝ)+1)/8) : 0 ≤ f t := by
    let u : ℝ := 8*t-k
    have hu : 0 ≤ u := by dsimp [u]; linarith
    have hv : 0 ≤ 1-u := by dsimp [u]; linarith
    have ht : t = ((k : ℕ)+u)/8 := by dsimp [u]; push_cast; ring
    rw [ht, he]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (mul_nonneg (hb k i) (pow_nonneg hu _)) (pow_nonneg hv _))
  by_cases h0 : t ≤ 1/8
  · apply local_bound ⟨0, by decide⟩ <;> norm_num <;> linarith
  by_cases h1 : t ≤ 2/8
  · apply local_bound ⟨1, by decide⟩ <;> norm_num <;> linarith
  by_cases h2 : t ≤ 3/8
  · apply local_bound ⟨2, by decide⟩ <;> norm_num <;> linarith
  by_cases h3 : t ≤ 4/8
  · apply local_bound ⟨3, by decide⟩ <;> norm_num <;> linarith
  by_cases h4 : t ≤ 5/8
  · apply local_bound ⟨4, by decide⟩ <;> norm_num <;> linarith
  by_cases h5 : t ≤ 6/8
  · apply local_bound ⟨5, by decide⟩ <;> norm_num <;> linarith
  by_cases h6 : t ≤ 7/8
  · apply local_bound ⟨6, by decide⟩ <;> norm_num <;> linarith
  apply local_bound ⟨7, by decide⟩ <;> norm_num <;> linarith

noncomputable def majorCert : Fin 8 → Fin 11 → ℝ :=
  ![![(191 / 1000), (83 / 50), (12873 / 2000), (3663 / 250), (11094123 / 512000), (5563713 / 256000), (122537891 / 8192000), (14271683 / 2048000), (275350377 / 131072000), (24226473 / 65536000), (60422047 / 2097152000)],
    ![(60422047 / 2097152000), (108298451 / 524288000), (331781511 / 524288000), (35079229 / 32768000), (14067067 / 13107200), (10328457 / 16384000), (3295547 / 16384000), (83437 / 2048000), (186483 / 8192000), (5399 / 409600), (5411 / 2048000)],
    ![(5411 / 2048000), (3249 / 81920), (2138763 / 8192000), (78791 / 81920), (7209071 / 3276800), (53936283 / 16384000), (43116099 / 13107200), (14296131 / 6553600), (484129767 / 524288000), (23717301 / 104857600), (51211639 / 2097152000)],
    ![(51211639 / 2097152000), (13747169 / 52428800), (40881027 / 32768000), (1774143 / 512000), (50986821 / 8192000), (7738617 / 1024000), (160879 / 25600), (56563 / 16000), (20607 / 16000), (549 / 2000), (13 / 500)],
    ![(13 / 500), (491 / 2000), (16431 / 16000), (40061 / 16000), (503899 / 128000), (4267047 / 1024000), (24618613 / 8192000), (1492703 / 1024000), (14925027 / 32768000), (4351231 / 52428800), (14125607 / 2097152000)],
    ![(14125607 / 2097152000), (1084629 / 20971520), (91231167 / 524288000), (11307251 / 32768000), (30847759 / 65536000), (8224887 / 16384000), (7348467 / 16384000), (653283 / 2048000), (1297947 / 8192000), (95469 / 2048000), (12283 / 2048000)],
    ![(12283 / 2048000), (150191 / 2048000), (3267939 / 8192000), (2582649 / 2048000), (8369319 / 3276800), (56587917 / 16384000), (206554183 / 65536000), (62679257 / 32768000), (386611167 / 524288000), (3412551 / 20971520), (32696239 / 2097152000)],
    ![(32696239 / 2097152000), (3908371 / 26214400), (80573493 / 131072000), (290947 / 204800), (3270983 / 1638400), (881169 / 512000), (88403 / 102400), (709 / 3200), (141 / 4000), (1 / 50), (7 / 1000)]]

set_option maxHeartbeats 4000000 in
theorem major_certificate (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    2*t ≤ major (1-2*t^2) := by
  have h := interval_certificate (fun t => major (1-2*t^2)-2*t) majorCert
    (by intro k i; fin_cases k <;> fin_cases i <;> norm_num [majorCert])
    (by intro k u; fin_cases k <;>
        norm_num [majorCert, major, coeff, moment, cheb, Fin.sum_univ_succ, Fin.add_def, Fin.succ] <;> ring)
    t ht0 ht1
  linarith

noncomputable def supportCert : Fin 8 → Fin 11 → ℝ :=
  ![![(292 / 625), (2211 / 500), (60188871 / 3200000), (18937671 / 400000), (499793217 / 6400000), (282227379 / 3200000), (56577698329 / 819200000), (7583040793 / 204800000), (170466655659 / 13107200000), (17711347563 / 6553600000), (10581296567 / 41943040000)],
    ![(10581296567 / 41943040000), (122841633671 / 52428800000), (512224301139 / 52428800000), (78918187937 / 3276800000), (254707163611 / 6553600000), (70282892709 / 1638400000), (53729452663 / 1638400000), (3511185233 / 204800000), (4805202903 / 819200000), (242873191 / 204800000), (4406611 / 40960000)],
    ![(4406611 / 40960000), (197787909 / 204800000), (3182132751 / 819200000), (75504787 / 8192000), (23404400423 / 1638400000), (24753483471 / 1638400000), (72364116387 / 6553600000), (3608364543 / 655360000), (93986469939 / 52428800000), (18043487749 / 52428800000), (1241032783 / 41943040000)],
    ![(1241032783 / 41943040000), (6491165913 / 26214400000), (6054508329 / 6553600000), (414419763 / 204800000), (2361612459 / 819200000), (286155579 / 102400000), (95791687 / 51200000), (2744623 / 3200000), (829761 / 3200000), (18843 / 400000), (79 / 20000)],
    ![(79 / 20000), (12757 / 400000), (391569 / 3200000), (958817 / 3200000), (26654759 / 51200000), (67681773 / 102400000), (496621691 / 819200000), (79421747 / 204800000), (1067990313 / 6553600000), (210968971 / 5242880000), (185058943 / 41943040000)],
    ![(185058943 / 41943040000), (503356773 / 10485760000), (12207769899 / 52428800000), (2165387887 / 3276800000), (7948955363 / 6553600000), (2462628603 / 1638400000), (2086087503 / 1638400000), (149129823 / 204800000), (220574559 / 819200000), (11918809 / 204800000), (229099 / 40960000)],
    ![(229099 / 40960000), (10991091 / 204800000), (187176711 / 819200000), (116535117 / 204800000), (1507636959 / 1638400000), (1661607129 / 1638400000), (5091723707 / 6553600000), (1351947373 / 3276800000), (7709089227 / 52428800000), (1681554291 / 52428800000), (27365083 / 8388608000)],
    ![(27365083 / 8388608000), (434770271 / 13107200000), (2056707591 / 13107200000), (9281621 / 20480000), (718403609 / 819200000), (60034653 / 51200000), (13831361 / 12800000), (6661 / 10000), (822471 / 3200000), (10801 / 200000), (43 / 10000)]]

set_option maxHeartbeats 4000000 in
theorem support_certificate (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    2*t ≤ support (1-2*t^2) := by
  have h := interval_certificate (fun t => support (1-2*t^2)-2*t) supportCert
    (by intro k i; fin_cases k <;> fin_cases i <;> norm_num [supportCert])
    (by intro k u; fin_cases k <;>
        norm_num [supportCert, support, coeff, moment, cheb, Fin.sum_univ_succ, Fin.add_def, Fin.succ] <;> ring)
    t ht0 ht1
  linarith

end CircleCertificate

namespace CircleCertificate
theorem cheb_re (z : ℂ) (hz : ‖z‖ = 1) (k : Fin 6) : (z ^ (k : ℕ)).re = cheb k z.re := by
  have h : z.re^2 + z.im^2 = 1 := by
    have := Complex.normSq_eq_norm_sq z
    rw [hz] at this
    simpa [Complex.normSq_apply, pow_two] using this
  fin_cases k
  · simp [cheb]
  · simp [cheb]
  · simp [cheb, pow_succ, Complex.mul_re, Complex.mul_im]
    linear_combination -h
  · simp [cheb, pow_succ, Complex.mul_re, Complex.mul_im]
    linear_combination (-3*z.re)*h
  · simp [cheb, pow_succ, Complex.mul_re, Complex.mul_im]
    linear_combination (z.im^2-7*z.re^2+1)*h
  · simp [cheb, pow_succ, Complex.mul_re, Complex.mul_im]
    linear_combination (5*z.re*(z.im^2-3*z.re^2+1))*h

theorem distance_sq (z : ℂ) (hz : ‖z‖ = 1) : ‖1-z‖^2 = 2-2*z.re := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub]
  simp [Complex.normSq_eq_norm_sq, hz]
  ring

theorem distance_mul (a b : ℂ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ‖a-b‖ = ‖1-a*(starRingEnd ℂ) b‖ := by
  have bunit : b*(starRingEnd ℂ) b=1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq,hb]
    norm_num
  calc
    ‖a-b‖ = ‖(a-b)*(starRingEnd ℂ) b‖ := by simp [norm_mul,hb]
    _ = ‖a*(starRingEnd ℂ) b-1‖ := by rw [sub_mul,bunit]
    _ = ‖1-a*(starRingEnd ℂ) b‖ := norm_sub_rev _ _

theorem sum_pair_power {ι : Type*} [Fintype ι] (z : ι → ℂ) (k : ℕ) :
    (∑ i, ∑ j, ((z i * (starRingEnd ℂ) (z j))^k).re) =
      (∑ i, (z i^k).re)^2 + (∑ i, (z i^k).im)^2 := by
  simp only [mul_pow, ← map_pow (starRingEnd ℂ), Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  ring


end CircleCertificate
namespace CircleCertificate

theorem complex_bounds (z : ℂ) (hz : ‖z‖ = 1) :
    ‖1-z‖ ≤ major z.re ∧ ‖1-z‖ ≤ support z.re := by
  have ht0 : 0 ≤ ‖1-z‖ / 2 := by positivity
  have ht1 : ‖1-z‖ / 2 ≤ 1 := by
    have h := norm_sub_le (1 : ℂ) z
    rw [norm_one,hz] at h
    linarith
  have he : 1-2*(‖1-z‖/2)^2 = z.re := by nlinarith [distance_sq z hz]
  have h1 := major_certificate _ ht0 ht1
  have h2 := support_certificate _ ht0 ht1
  rw [he] at h1 h2
  constructor <;> linarith

theorem major_pair (a b : ℂ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ‖a-b‖ ≤ ∑ k : Fin 6, coeff k * ((a*(starRingEnd ℂ) b)^(k : ℕ)).re := by
  have hab : ‖a*(starRingEnd ℂ) b‖ = 1 := by simp [norm_mul,ha,hb]
  rw [distance_mul a b ha hb]
  convert (complex_bounds _ hab).1 using 1
  unfold major
  apply Finset.sum_congr rfl
  intro k _
  rw [cheb_re _ hab k]

theorem support_single (z : ℂ) (hz : ‖z‖ = 1) :
    ‖1-z‖ ≤ 1325/1000 -759/1000*z.re -
      ∑ k : Fin 4, coeff ⟨k+2,by omega⟩ * moment ⟨k+2,by omega⟩ * (z^(k.val+2)).re := by
  convert (complex_bounds z hz).2 using 1
  unfold support
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [cheb_re z hz ⟨k+2,by omega⟩]

theorem sum_three {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → ℝ) : (∑ a, ∑ b, ∑ c, f a b c) = ∑ c, ∑ a, ∑ b, f a b c := by
  calc
    (∑ a, ∑ b, ∑ c, f a b c) = ∑ a, ∑ c, ∑ b, f a b c := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

set_option maxHeartbeats 2000000 in
theorem balanced_bound {ι : Type*} [Fintype ι] (z : ι → ℂ)
    (hz : ∀ i, ‖z i‖ = 1) (hs : ∑ i, z i = 0) :
    2*(Fintype.card ι : ℝ)*(∑ i, ‖1-z i‖) + (∑ i, ∑ j, ‖z i-z j‖) ≤
      4*(Fintype.card ι : ℝ)^2 := by
  let N : ℝ := Fintype.card ι
  let R (k : Fin 6) : ℝ := ∑ i, (z i^(k : ℕ)).re
  let I (k : Fin 6) : ℝ := ∑ i, (z i^(k : ℕ)).im
  have R0 : R 0 = N := by simp [R,N]
  have I0 : I 0 = 0 := by simp [I]
  have R1 : R 1 = 0 := by
    simpa [R] using congrArg Complex.re hs
  have I1 : I 1 = 0 := by
    simpa [I] using congrArg Complex.im hs
  have pair : (∑ i, ∑ j, ‖z i-z j‖) ≤ ∑ k : Fin 6, coeff k*(R k^2+I k^2) := by
    calc
      _ ≤ ∑ i, ∑ j, ∑ k : Fin 6, coeff k*((z i*(starRingEnd ℂ) (z j))^(k : ℕ)).re := by
        apply Finset.sum_le_sum
        intro i _
        exact Finset.sum_le_sum (fun j _ => major_pair _ _ (hz i) (hz j))
      _ = _ := by
        rw [sum_three]
        simp_rw [← Finset.mul_sum, sum_pair_power]
        rfl
  have single : (∑ i, ‖1-z i‖) ≤ N*(1325/1000) -
      ∑ k : Fin 4, coeff ⟨k+2,by omega⟩ * moment ⟨k+2,by omega⟩ * R ⟨k+2,by omega⟩ := by
    calc
      _ ≤ ∑ i, (1325/1000-759/1000*(z i).re -
          ∑ k : Fin 4, coeff ⟨k+2,by omega⟩ * moment ⟨k+2,by omega⟩ * (z i^(k.val+2)).re) :=
        Finset.sum_le_sum (fun i _ => support_single _ (hz i))
      _ = _ := by
        simp only [Finset.sum_sub_distrib]
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum]
        have zr : (∑ i, (z i).re) = 0 := by simpa  using congrArg Complex.re hs
        simp [zr, N,R]
  have quad (k : Fin 4) :
      coeff ⟨k+2,by omega⟩ * (R ⟨k+2,by omega⟩^2 + I ⟨k+2,by omega⟩^2) -
        2*N*(coeff ⟨k+2,by omega⟩ * moment ⟨k+2,by omega⟩ * R ⟨k+2,by omega⟩) ≤
        -N^2*coeff ⟨k+2,by omega⟩ * moment ⟨k+2,by omega⟩^2 := by
    have hc : coeff ⟨k+2,by omega⟩ ≤ 0 := by fin_cases k <;> norm_num [coeff]
    have h := mul_nonpos_of_nonpos_of_nonneg hc
      (add_nonneg (sq_nonneg (R ⟨k+2,by omega⟩ - N*moment ⟨k+2,by omega⟩))
        (sq_nonneg (I ⟨k+2,by omega⟩)))
    nlinarith
  have quadSum := Finset.sum_le_sum (fun k (_ : k ∈ (Finset.univ : Finset (Fin 4))) => quad k)
  have np : 0 ≤ 2*N := by dsimp [N]; positivity
  have ss := mul_le_mul_of_nonneg_left single np
  change 2*N*(∑ i, ‖1-z i‖)+(∑ i,∑ j,‖z i-z j‖) ≤ 4*N^2
  norm_num [Fin.sum_univ_succ, Fin.succ, Fin.add_def, coeff, moment, R0,I0,R1,I1] at pair quadSum ss
  nlinarith [sq_nonneg N]

end CircleCertificate
namespace CircleCertificate

theorem pair_count (n : ℕ) (z : Fin (n+1) → ℂ) :
    (∑ i, ∑ j, ‖z i-z j‖) = 2*(∑ i, ∑ j, if i < j then ‖z i-z j‖ else 0) := by
  have split (i j : Fin (n+1)) : ‖z i-z j‖ =
      (if i < j then ‖z i-z j‖ else 0)+(if j < i then ‖z i-z j‖ else 0) := by
    rcases lt_trichotomy i j with h | h | h
    · simp [h,not_lt_of_ge h.le]
    · subst j; simp
    · simp [h,not_lt_of_ge h.le]
  have reverse : (∑ i, ∑ j, if j < i then ‖z i-z j‖ else 0) =
      ∑ i, ∑ j, if i < j then ‖z i-z j‖ else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : i < j
    · simp only [if_pos h]
      exact norm_sub_rev _ _
    · simp [h]
  calc
    (∑ i, ∑ j, ‖z i-z j‖) = ∑ i, ∑ j,
        ((if i < j then ‖z i-z j‖ else 0)+(if j < i then ‖z i-z j‖ else 0)) := by
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => split i j))
    _ = _ := by simp only [Finset.sum_add_distrib,reverse]; ring

end CircleCertificate

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_136716.main := by
  intro n z hz hs
  let w (i : Fin (n+1)) : ℂ := z i*(starRingEnd ℂ) (z 0)
  have hw (i) : ‖w i‖ = 1 := by simp [w,norm_mul,hz]
  have hsum : ∑ i, w i = 0 := by simp [w,← Finset.sum_mul,hs]
  have h := CircleCertificate.balanced_bound w hw hsum
  have hsng (i) : ‖1-w i‖ = ‖z 0-z i‖ := by
    rw [← CircleCertificate.distance_mul _ _ (hz i) (hz 0)]
    exact norm_sub_rev _ _
  have hpair (i j) : ‖w i-w j‖ = ‖z i-z j‖ := by
    simp [w,← sub_mul,norm_mul,hz]
  simp_rw [hsng,hpair] at h
  rw [CircleCertificate.pair_count] at h
  simp only [Fintype.card_fin,Nat.cast_add,Nat.cast_one] at h
  let N : ℝ := n+1
  have np : 0<N := by dsimp [N]; positivity
  have ne : N≠0 := ne_of_gt np
  change (∑ j, ‖z 0-z j‖)/N +
    (∑ i,∑ j, if i < j then ‖z i-z j‖ else 0)/N^2 ≤ 2
  have eqn (a b : ℝ) : a/N+b/N^2 = (N*a+b)/N^2 := by field_simp
  rw [eqn]
  apply (div_le_iff₀ (sq_pos_of_pos np)).mpr
  change 2*N*(∑ j, ‖z 0-z j‖)+2*(∑ i,∑ j, if i < j then ‖z i-z j‖ else 0) ≤ 4*N^2 at h
  nlinarith
