import OMAReductions.R_oeis_a074980_R2

-- Step oeis-a074980.R2.H1: hypothesis H1 of reduction oeis-a074980.R2
-- Credit: @nanami233333

private lemma jacobi_lemma_dvd (u v A : ℤ) (n : ℕ) (hdiv : (n : ℤ) ∣ u ^ 2 - A * v ^ 2)
    (hJ : jacobiSym A n = -1) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ (p : ℤ) ∣ v ∧ jacobiSym A p = -1 := by
  obtain ⟨q, hq, hqn, hqJ⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one hJ
  refine ⟨q, hq, hqn, ?_, hqJ⟩
  have hqd : (q : ℤ) ∣ u ^ 2 - A * v ^ 2 :=
    (Int.natCast_dvd_natCast.mpr hqn).trans hdiv
  have := Fact.mk hq
  by_contra hv
  have hv' : (v : ZMod q) ≠ 0 := by
    intro h0
    exact hv ((ZMod.intCast_zmod_eq_zero_iff_dvd v q).mp h0)
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one hqJ
  have h0 : ((u ^ 2 - A * v ^ 2 : ℤ) : ZMod q) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hqd
  push_cast at h0
  refine ⟨(u : ZMod q) / v, ?_⟩
  rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hv' hv')]
  linear_combination -h0

private lemma apply_cert_ext {k t c D d A x y : ℤ} (h : y ^ 2 = x ^ 3 + k)
    (hc : c ^ 3 - D * d ^ 2 = t ^ 3 * k) (hA : -(t * D) = A)
    (L M : ℕ) (hL : 4 * A.natAbs = L) (hML : (L : ℤ) ∣ t * M) (s : ℤ) (hx : x % M = s % M)
    (r : ℕ) (hr : ((t * s) ^ 2 - c * (t * s) + c ^ 2) % L = r) (hodd : r % 2 = 1)
    (hJ : jacobiSym A r = -1)
    (hbad : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (t * x) ^ 2 - c * (t * x) + c ^ 2 →
      (p : ℤ) ∣ d → jacobiSym A p ≠ -1) : False := by
  set F : ℤ := (t * x) ^ 2 - c * (t * x) + c ^ 2 with hF
  have hF0 : 0 ≤ F := by nlinarith [sq_nonneg (2 * (t * x) - c), sq_nonneg c]
  have hMdiv : (M : ℤ) ∣ s - x := Int.modEq_iff_dvd.mp hx
  have hmod : t * x ≡ t * s [ZMOD L] := by
    rw [Int.modEq_iff_dvd]
    obtain ⟨u, hu⟩ := hMdiv
    obtain ⟨v, hv⟩ := hML
    refine ⟨u * v, ?_⟩
    calc
      t * s - t * x = t * (s - x) := by ring
      _ = t * ((M : ℤ) * u) := by rw [hu]
      _ = (t * M) * u := by ring
      _ = ((L : ℤ) * v) * u := by rw [hv]
      _ = (L : ℤ) * (u * v) := by ring
  have hFm := ((hmod.pow 2).sub (hmod.mul_left c)).add_right (c ^ 2)
  have hFL : F % L = r := by
    have : F % L = ((t * s) ^ 2 - c * (t * s) + c ^ 2) % L := hFm
    rw [this, hr]
  have h2L : (2 : ℤ) ∣ L := ⟨2 * A.natAbs, by rw [← hL]; push_cast; ring⟩
  have hF2 : F % 2 = 1 := by
    rw [← Int.emod_emod_of_dvd F h2L, hFL]; exact_mod_cast hodd
  have hFt : ((F.toNat : ℕ) : ℤ) = F := Int.toNat_of_nonneg hF0
  have hodd' : Odd F.toNat := Nat.odd_iff.mpr (by omega)
  have hJF : jacobiSym A F.toNat = -1 := by
    rw [jacobiSym.mod_right A hodd', hL]
    have : F.toNat % L = r := by
      have h' : ((F.toNat % L : ℕ) : ℤ) = r := by push_cast; rw [hFt]; exact hFL
      exact_mod_cast h'
    rw [this]; exact hJ
  have hdiv : ((F.toNat : ℕ) : ℤ) ∣ (t ^ 2 * y) ^ 2 - A * d ^ 2 := by
    rw [hFt]
    refine ⟨t * (t * x + c), ?_⟩
    rw [hF]
    linear_combination (t ^ 4) * h - t * hc + d ^ 2 * hA
  obtain ⟨p, hp, hpF, hpd, hpJ⟩ := jacobi_lemma_dvd (t ^ 2 * y) d A F.toNat hdiv hJF
  have hpF' : (p : ℤ) ∣ F := by
    rw [← hFt]
    exact Int.natCast_dvd_natCast.mpr hpF
  exact hbad p hp hpF' hpd hpJ

private lemma mod8_of_curve {x y k s8 : ℤ} (h : y ^ 2 = x ^ 3 + k)
    (k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + (k : ZMod 8) → X = (s8 : ZMod 8)) :
    x % (8 : ℕ) = s8 % (8 : ℕ) :=
  OMA.R_oeis_a074980_R2.emod_of_cast (k8 _ _ (OMA.R_oeis_a074980_R2.cast_curve 8 h)) rfl

private lemma mod24_of_curve {x y k s8 s3 s : ℤ} (h : y ^ 2 = x ^ 3 + k)
    (k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + (k : ZMod 8) → X = (s8 : ZMod 8))
    (k9 : ∀ X Y : ZMod 9, Y ^ 2 = X ^ 3 + (k : ZMod 9) →
      X = (s3 : ZMod 9) ∨ X = ((s3 + 3 : ℤ) : ZMod 9) ∨ X = ((s3 + 6 : ℤ) : ZMod 9))
    (hs : s % 8 = s8 % 8 ∧ s % 3 = s3 % 3) :
    x % (24 : ℕ) = s % (24 : ℕ) := by
  have h8 : x % (8 : ℕ) = s8 % (8 : ℕ) := mod8_of_curve h k8
  have h3 : x % 3 = s3 % 3 := by
    rcases k9 _ _ (OMA.R_oeis_a074980_R2.cast_curve 9 h) with e | e | e <;>
    · have h9 := OMA.R_oeis_a074980_R2.emod_of_cast e rfl
      omega
  omega

private lemma kill8 {x m n : ℕ} (h : m ^ 3 = n ^ 2 + x)
    (s8 t c D d A : ℤ) (L r : ℕ) (l : List ℕ)
    (k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + (-(x : ℤ) : ZMod 8) → X = (s8 : ZMod 8) := by decide)
    (hc : c ^ 3 - D * d ^ 2 = t ^ 3 * (-(x : ℤ)) := by norm_num)
    (hA : -(t * D) = A := by norm_num)
    (hL : 4 * A.natAbs = L := by norm_num)
    (hML : (L : ℤ) ∣ t * 8 := by norm_num)
    (hr : ((t * s8) ^ 2 - c * (t * s8) + c ^ 2) % L = r := by norm_num)
    (hodd : r % 2 = 1 := by norm_num)
    (hJ : jacobiSym A r = -1 := by norm_num)
    (hd : d = ((l.prod : ℕ) : ℤ) := by norm_num)
    (hl : ∀ p ∈ l, p.Prime := by decide)
    (hJl : ∀ p ∈ l, jacobiSym A p ≠ -1 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, IsEmpty.forall_iff,
        forall_eq_or_imp, forall_eq]
      repeat' constructor
      all_goals norm_num) : False := by
  have hZ : (n : ℤ) ^ 2 = (m : ℤ) ^ 3 + (-(x : ℤ)) := by
    have : ((m ^ 3 : ℕ) : ℤ) = ((n ^ 2 + x : ℕ) : ℤ) := by rw [h]
    push_cast at this
    linarith
  have hx8 : (m : ℤ) % (8 : ℕ) = s8 % (8 : ℕ) := mod8_of_curve hZ (by simpa using k8)
  exact apply_cert_ext hZ hc hA L 8 hL hML s8 hx8 r hr hodd hJ
    (fun p hp _ hpd => OMA.R_oeis_a074980_R2.bad_of_list l hd hl hJl p hp hpd)

private lemma kill24 {x m n : ℕ} (h : m ^ 3 = n ^ 2 + x)
    (s8 s3 s t c D d A : ℤ) (L r : ℕ) (l : List ℕ)
    (k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + (-(x : ℤ) : ZMod 8) → X = (s8 : ZMod 8) := by decide)
    (k9 : ∀ X Y : ZMod 9, Y ^ 2 = X ^ 3 + (-(x : ℤ) : ZMod 9) →
      X = (s3 : ZMod 9) ∨ X = ((s3 + 3 : ℤ) : ZMod 9) ∨ X = ((s3 + 6 : ℤ) : ZMod 9) := by decide)
    (hs : s % 8 = s8 % 8 ∧ s % 3 = s3 % 3 := by norm_num)
    (hc : c ^ 3 - D * d ^ 2 = t ^ 3 * (-(x : ℤ)) := by norm_num)
    (hA : -(t * D) = A := by norm_num)
    (hL : 4 * A.natAbs = L := by norm_num)
    (hML : (L : ℤ) ∣ t * 24 := by norm_num)
    (hr : ((t * s) ^ 2 - c * (t * s) + c ^ 2) % L = r := by norm_num)
    (hodd : r % 2 = 1 := by norm_num)
    (hJ : jacobiSym A r = -1 := by norm_num)
    (hd : d = ((l.prod : ℕ) : ℤ) := by norm_num)
    (hl : ∀ p ∈ l, p.Prime := by decide)
    (hJl : ∀ p ∈ l, jacobiSym A p ≠ -1 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, IsEmpty.forall_iff,
        forall_eq_or_imp, forall_eq]
      repeat' constructor
      all_goals norm_num) : False := by
  have hZ : (n : ℤ) ^ 2 = (m : ℤ) ^ 3 + (-(x : ℤ)) := by
    have : ((m ^ 3 : ℕ) : ℤ) = ((n ^ 2 + x : ℕ) : ℤ) := by rw [h]
    push_cast at this
    linarith
  have hx24 : (m : ℤ) % (24 : ℕ) = s % (24 : ℕ) :=
    mod24_of_curve hZ (by simpa using k8) (by simpa using k9) hs
  exact apply_cert_ext hZ hc hA L 24 hL hML s hx24 r hr hodd hJ
    (fun p hp _ hpd => OMA.R_oeis_a074980_R2.bad_of_list l hd hl hJl p hp hpd)

private lemma curve_114 {m n : ℕ} (h : m ^ 3 = n ^ 2 + 114) : False := by
  have hZ : (n : ℤ) ^ 2 = (m : ℤ) ^ 3 + (-(114 : ℤ)) := by
    have : ((m ^ 3 : ℕ) : ℤ) = ((n ^ 2 + 114 : ℕ) : ℤ) := by rw [h]
    push_cast at this
    linarith
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + (-(114 : ℤ) : ZMod 8) → X = (3 : ZMod 8) := by decide
  have hx8 : (m : ℤ) % (8 : ℕ) = (3 : ℤ) % (8 : ℕ) := mod8_of_curve hZ k8
  refine apply_cert_ext hZ (t := 1) (c := -4) (D := 2) (d := 5) (A := -2)
    (by norm_num) (by norm_num) 8 8 (by norm_num) (by norm_num) 3 hx8 5
    (by norm_num) (by norm_num) (by norm_num) ?_
  intro p hp hpF hpd _
  have hp5 : p = 5 := by
    rw [show (5 : ℤ) = ((5 : ℕ) : ℤ) from rfl, Int.natCast_dvd_natCast] at hpd
    exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hpd
  subst hp5
  have h5F : (5 : ℤ) ∣ (m : ℤ) ^ 2 + 4 * (m : ℤ) + 16 := by
    have heq : (1 * (m : ℤ)) ^ 2 - (-4) * (1 * (m : ℤ)) + (-4) ^ 2 =
        (m : ℤ) ^ 2 + 4 * (m : ℤ) + 16 := by ring
    rwa [← heq]
  have h0 : (((m : ℤ) ^ 2 + 4 * (m : ℤ) + 16 : ℤ) : ZMod 5) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr h5F
  push_cast at h0
  have h5 : ∀ X : ZMod 5, X ^ 2 + 4 * X + 16 ≠ 0 := by decide
  exact h5 (m : ZMod 5) h0

theorem OMA.solution : OMA.R_oeis_a074980_R2.H1 := by
  intro x hx m n h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact kill8  h 7   1  (-2) (-2)   1    2  8  3 []
  · exact kill8  h 3   1    2    2    3  (-2) 8  7 [3]
  · exact kill8  h 7   6    1    1   55  (-6) 24 19 [5, 11]
  · exact kill24 h 3 2 11 2 (-5) 3   7  (-6) 24 19 [7]
  · exact kill24 h 3 1 19 2   3  3  11  (-6) 24 19 [11]
  · exact kill8  h 7   3    2    2   25  (-6) 24 19 [5, 5]
  · exact kill8  h 3   2  (-7)   1   11  (-2) 8  7 [11]
  · exact kill8  h 7   1  (-4) (-2)   1    2  8  5 []
  · exact kill8  h 3   1  (-4)   2    1  (-2) 8  5 []
  · exact kill24 h 7 2 23 1 (-4) 6   1  (-6) 24 13 []
  · exact kill24 h 7 1  7 1   6  6   7  (-6) 24 19 [7]
  · exact kill8  h 3   1  (-4)   2    3  (-2) 8  5 [3]
  · exact kill24 h 7 0 15 1   4  6   5  (-6) 24 13 [5]
  · exact curve_114 h
  · exact kill8  h 7   2  (-7)   1   27  (-2) 8  7 [3, 3, 3]
  · exact kill24 h 7 0 15 1 (-2) 6   5  (-6) 24 19 [5]
  · exact kill8  h 3   1   36    2  153  (-2) 8  5 [3, 3, 17]
  · exact kill8  h 7   3   20    2   79  (-6) 24 13 [79]
  · exact kill8  h 3   1    4    2   11  (-2) 8  5 [11]
  · exact kill24 h 3 0  3 2  11  3  31  (-6) 24 19 [31]
  · exact kill8  h 7   2   17    1   81  (-2) 8  7 [3, 3, 3, 3]
  · exact kill8  h 3   2    1    1   41  (-2) 8  7 [41]
  · exact kill8  h 7   3   20    2   83  (-6) 24 13 [83]
  · exact kill8  h 3   1  (-4)   2    9  (-2) 8  5 [3, 3]
  · exact kill24 h 7 0 15 1   4  6   7  (-6) 24 13 [7]
  · exact kill8  h 3   1  (-6)   2    3  (-2) 8  7 [3]
  · exact kill8  h 3   3 (-20) (-2)  25   6  24 13 [5, 5]
  · exact kill8  h 3   5    2    2  127 (-10) 40 39 [127]
  · exact kill8  h 3   2  (-7)   1   43  (-2) 8  7 [43]
  · exact kill24 h 7 0 15 1 (-2) 6   7  (-6) 24 19 [7]
  · exact kill8  h 3   1  (-4)   2   11  (-2) 8  5 [11]
  · exact kill8  h 3   2 (-17) (-1)  49   2  8  3 [7, 7]
  · exact kill8  h 3   2 (-17) (-1)  47   2  8  3 [47]
  · exact kill24 h 7 2 23 1 (-4) 6   7  (-6) 24 13 [7]
  · exact kill8  h 3   1  (-6)   2    9  (-2) 8  7 [3, 3]
