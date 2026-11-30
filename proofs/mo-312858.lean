import OMAStatements.S_mo_312858

open OMA.S_mo_312858

namespace OMA

private theorem abs_minor_symm {n : ℕ} (X : Fin n → ℝ × ℝ) (i j : Fin n) :
    |Δ X i j| = |Δ X j i| := by
  rw [show Δ X i j = -Δ X j i by unfold Δ; ring, abs_neg]

/-- Order the unoriented directions by slope in a chart avoiding all rows. -/
private theorem order_directions {n : ℕ} (X : Fin n → ℝ × ℝ)
    (hne : ∀ i j, i ≠ j → Δ X i j ≠ 0)
    (hn : 2 ≤ n) :
    ∃ (Y : Fin n → ℝ × ℝ) (σ : Equiv.Perm (Fin n)),
      (∀ i j, |Δ Y i j| = |Δ X (σ i) (σ j)|) ∧
      ∀ i j, i < j → 0 < Δ Y i j := by
  let : NeZero n := ⟨by omega⟩
  have hrow (i : Fin n) : X i ≠ 0 := by
    intro hi
    have hj : i ≠ i + 1 := by
      intro h
      have : (1 : Fin n) = 0 := by simpa using congrArg (fun j => j - i) h.symm
      have hval := congrArg Fin.val this
      rw [Fin.val_one', Nat.mod_eq_of_lt (show 1 < n by omega)] at hval
      simp at hval
    exact hne i (i + 1) hj (by simp [Δ, hi])
  obtain ⟨t, ht⟩ := (Set.finite_range fun i => -(X i).1 / (X i).2).exists_notMem
  let a (i : Fin n) := (X i).1 + t * (X i).2
  have ha (i : Fin n) : a i ≠ 0 := by
    intro hh
    by_cases hb : (X i).2 = 0
    · apply hrow i
      have hfirst : (X i).1 = 0 := by simpa [a, hb] using hh
      exact Prod.ext hfirst hb
    · apply ht
      refine ⟨i, (div_eq_iff hb).2 ?_⟩
      dsimp [a] at hh
      linarith
  let slope (i : Fin n) := (X i).2 / a i
  have hdet (i j : Fin n) :
      (a i * a j) * (slope j - slope i) = Δ X i j := by
    dsimp [slope]
    field_simp [ha]
    unfold a Δ
    ring
  let σ := Tuple.sort slope
  let Y (i : Fin n) : ℝ × ℝ := (|a (σ i)|, |a (σ i)| * slope (σ i))
  have hY (i j : Fin n) :
      Δ Y i j = |a (σ i)| * |a (σ j)| * (slope (σ j) - slope (σ i)) := by
    unfold Δ Y
    ring
  refine ⟨Y, σ, ?_, ?_⟩
  · intro i j
    rw [hY, ← hdet (σ i) (σ j)]
    simp only [abs_mul, abs_abs]
  · intro i j hij
    have hle := Tuple.monotone_sort slope hij.le
    have hlt : slope (σ i) < slope (σ j) := by
      refine lt_of_le_of_ne hle ?_
      intro h
      exact hne _ _ (σ.injective.ne hij.ne) (by rw [← hdet, h, sub_self, mul_zero])
    rw [hY]
    exact mul_pos (mul_pos (abs_pos.mpr (ha _)) (abs_pos.mpr (ha _))) (sub_pos.mpr hlt)

private theorem cyclic_exchange {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (Y : Fin n → ℝ × ℝ) (hY : ∀ i j, i < j → 0 < Δ Y i j)
    (i k : Fin n) (hk : 1 < k.val) (hk' : k.val + 1 < n) :
    |Δ Y i (i + k)| * |Δ Y (i + 1) ((i + 1) + k)| =
      |Δ Y i (i + 1)| * |Δ Y (i + k) ((i + k) + 1)| +
      |Δ Y i (i + (k + 1))| * |Δ Y (i + 1) (i + k)| := by
  let D (a b : Fin n) := |Δ Y a b|
  let P (a b c d : Fin n) : Prop :=
    D a c * D b d = D a b * D c d + D a d * D b c
  have hs (a b : Fin n) : D a b = D b a := abs_minor_symm Y a b
  have sorted (a b c d : Fin n) (hab : a < b) (hbc : b < c) (hcd : c < d) :
      P a b c d := by
    dsimp [P, D]
    rw [abs_of_pos (hY _ _ hab), abs_of_pos (hY _ _ hbc), abs_of_pos (hY _ _ hcd),
      abs_of_pos (hY _ _ (hab.trans hbc)), abs_of_pos (hY _ _ (hbc.trans hcd)),
      abs_of_pos (hY _ _ (hab.trans (hbc.trans hcd)))]
    unfold Δ
    ring
  have rotate (a b c d : Fin n) (h : P b c d a) : P a b c d := by
    change D b d * D c a = D b c * D d a + D b a * D c d at h
    rw [hs c a, hs d a, hs b a] at h
    change D a c * D b d = D a b * D c d + D a d * D b c
    linear_combination h
  let a := i
  let b := i + 1
  let c := i + k
  let d := i + (k + 1)
  have hP : P a b c d := by
    have h₁ : (1 : Fin n).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    have hk₁ : (k + 1).val = k.val + 1 := by rw [Fin.val_add_eq_of_add_lt (a := k) (b := 1) (by omega), h₁]
    have vb : b.val = if n ≤ i.val + 1 then i.val + 1 - n else i.val + 1 := by
      simp only [b, Fin.val_add_eq_ite, h₁]
    have vc : c.val = if n ≤ i.val + k.val then i.val + k.val - n else i.val + k.val := by
      exact Fin.val_add_eq_ite i k
    have vd : d.val =
        if n ≤ i.val + (k.val + 1) then i.val + (k.val + 1) - n else i.val + (k.val + 1) := by
      simp only [d, Fin.val_add_eq_ite i (k + 1), hk₁]
    have hi : i.val < n := i.isLt
    have va : a.val = i.val := rfl
    split_ifs at vb vc vd with hb hc hd <;> try omega
    · exact rotate _ _ _ _ (sorted _ _ _ _ (by omega) (by omega) (by omega))
    · exact rotate _ _ _ _ (rotate _ _ _ _ (sorted _ _ _ _ (by omega) (by omega) (by omega)))
    · exact rotate _ _ _ _ (rotate _ _ _ _
        (rotate _ _ _ _ (sorted _ _ _ _ (by omega) (by omega) (by omega))))
    · exact sorted _ _ _ _ (by omega) (by omega) (by omega)
  change D i (i + k) * D (i + 1) ((i + 1) + k) =
    D i (i + 1) * D (i + k) ((i + k) + 1) + D i d * D (i + 1) (i + k)
  simpa only [P, a, b, c, d, add_assoc, add_comm k (1 : Fin n)] using hP

private theorem sine_exchange (x y : ℝ) :
    Real.sin x * Real.sin x =
      Real.sin y * Real.sin y + Real.sin (x + y) * Real.sin (x - y) := by
  rw [Real.sin_add, Real.sin_sub]
  linear_combination - Real.sin x ^ 2 * Real.sin_sq_add_cos_sq y +
    Real.sin y ^ 2 * Real.sin_sq_add_cos_sq x

/-- The log-sums of the normalized cyclic minors obey a minimum principle. -/
private theorem sorted_bound {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (Y : Fin n → ℝ × ℝ) (hY : ∀ i j, i < j → 0 < Δ Y i j)
    (k : Fin n) (hk : k ≠ 0) :
    ∃ i : Fin n, Real.sin (Real.pi * (k.val : ℝ) / n) * |Δ Y i (i + 1)| ≤
      Real.sin (Real.pi / n) * |Δ Y i (i + k)| := by
  classical
  let s (j : Fin n) := Real.sin (Real.pi * (j.val : ℝ) / n)
  let d (i j : Fin n) := |Δ Y i (i + j)|
  let f (j i : Fin n) := Real.log (d i j / s j)
  let F (j : Fin n) := ∑ i, f j i
  have h₁ : (1 : Fin n).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have hone : (1 : Fin n) ≠ 0 := by
    intro h
    have := congrArg Fin.val h
    rw [h₁, Fin.val_zero] at this
    omega
  have hs (j : Fin n) (hj : j ≠ 0) : 0 < s j := by
    have hval : 0 < j.val := Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.mpr hj)
    have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hj₀ : (0 : ℝ) < j.val := by exact_mod_cast hval
    have hjn : (j.val : ℝ) < n := by exact_mod_cast j.isLt
    apply Real.sin_pos_of_pos_of_lt_pi
    · exact div_pos (mul_pos Real.pi_pos hj₀) hn₀
    · exact (div_lt_iff₀ hn₀).2 (mul_lt_mul_of_pos_left hjn Real.pi_pos)
  have hd (i j : Fin n) (hj : j ≠ 0) : 0 < d i j := by
    have hne : i ≠ i + j := by simpa [eq_comm (a := i)] using hj
    rcases lt_or_gt_of_ne hne with h | h
    · exact abs_pos.mpr (hY _ _ h).ne'
    · dsimp [d]
      rw [abs_minor_symm Y i (i + j)]
      exact abs_pos.mpr (hY _ _ h).ne'
  have hlast : (-1 : Fin n).val = n - 1 := by
    rw [Fin.val_neg', h₁, Nat.mod_eq_of_lt (by omega)]
  have hsLast : s (-1) = s 1 := by
    have harg : Real.pi * ((n - 1 : ℕ) : ℝ) / n = Real.pi - Real.pi * 1 / n := by
      rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
      have hn₀ : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      field_simp
    simp only [s, hlast, h₁, Nat.cast_one, harg, Real.sin_pi_sub]
  have hFLast : F (-1) = F 1 := by
    calc
      F (-1) = ∑ i, f 1 (i + -1) := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [f, hsLast, d, neg_add_cancel_right]
        rw [abs_minor_symm Y i (i + -1)]
      _ = F 1 := Equiv.sum_comp (Equiv.addRight (-1 : Fin n)) (f 1)
  have hF (j : Fin n) (hj : j ≠ 0) : F 1 ≤ F j := by
    obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image (Finset.univ.erase 0) F
      ⟨1, by simp [hone]⟩
    have hm₀ : m ≠ 0 := (Finset.mem_erase.mp hm).1
    have hmin' (l : Fin n) (hl : l ≠ 0) : F m ≤ F l := hmin l (by simp [hl])
    suffices h : F 1 ≤ F m from h.trans (hmin' j hj)
    by_contra! h
    have hm₁ : m ≠ 1 := fun he => (lt_irrefl _ : ¬ F 1 < F 1) (he ▸ h)
    have hmLast : m ≠ -1 := by
      intro he
      rw [he, hFLast] at h
      exact (lt_irrefl _) h
    have hm₀val : 0 < m.val := Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.mpr hm₀)
    have hm₁val : m.val ≠ 1 := fun he => hm₁ (Fin.ext (he.trans h₁.symm))
    have hmLastVal : m.val ≠ n - 1 := fun he => hmLast (Fin.ext (he.trans hlast.symm))
    have hmlo : 1 < m.val := by omega
    have hmhi : m.val + 1 < n := by have := m.isLt; omega
    have hmplus : (m + 1).val = m.val + 1 := by
      rw [Fin.val_add_eq_of_add_lt (a := m) (b := 1) (by omega), h₁]
    have hmminus : (m - 1).val = m.val - 1 :=
      Fin.val_sub_one_of_ne_zero hm₀
    have hplus : m + 1 ≠ 0 := by
      intro he
      have := congrArg Fin.val he
      simp [hmplus] at this
    have hminus : m - 1 ≠ 0 := by
      intro he
      have := congrArg Fin.val he
      simp only [hmminus, Fin.val_zero] at this
      omega
    have htrig : s m * s m = s 1 * s 1 + s (m + 1) * s (m - 1) := by
      have hargPlus : Real.pi * ((m.val : ℝ) + 1) / n =
          Real.pi * m.val / n + Real.pi * 1 / n := by ring
      have hargMinus : Real.pi * ((m.val : ℝ) - 1) / n =
          Real.pi * m.val / n - Real.pi * 1 / n := by ring
      simp only [s, hmplus, hmminus, h₁, Nat.cast_add, Nat.cast_one,
        Nat.cast_sub (show 1 ≤ m.val by omega), hargPlus, hargMinus, mul_one]
      exact sine_exchange _ _
    let w := (s 1 * s 1) / (s m * s m)
    let w' := (s (m + 1) * s (m - 1)) / (s m * s m)
    have hw : 0 < w := div_pos (mul_pos (hs _ hone) (hs _ hone)) (mul_pos (hs _ hm₀) (hs _ hm₀))
    have hw' : 0 < w' :=
      div_pos (mul_pos (hs _ hplus) (hs _ hminus)) (mul_pos (hs _ hm₀) (hs _ hm₀))
    have hww : w + w' = 1 := by
      dsimp only [w, w']
      rw [← add_div, ← htrig, div_self (mul_ne_zero (hs _ hm₀).ne' (hs _ hm₀).ne')]
    have hlocal (i : Fin n) :
        w * (f 1 i + f 1 (i + m)) + w' * (f (m + 1) i + f (m - 1) (i + 1)) ≤
          f m i + f m (i + 1) := by
      let q (j i : Fin n) := d i j / s j
      have hq (j i : Fin n) (hj : j ≠ 0) : 0 < q j i := div_pos (hd _ _ hj) (hs _ hj)
      have hex : d i m * d (i + 1) m =
          d i 1 * d (i + m) 1 + d i (m + 1) * d (i + 1) (m - 1) := by
        simpa only [d, show i + 1 + (m - 1) = i + m by abel] using
          cyclic_exchange hn Y hY i m hmlo hmhi
      have hcomb : w * (q 1 i * q 1 (i + m)) + w' * (q (m + 1) i * q (m - 1) (i + 1)) =
          q m i * q m (i + 1) := by
        dsimp only [w, w', q]
        have hcancel (a b x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) :
            x * y * (a / x * (b / y)) = a * b := by field_simp
        rw [div_mul_eq_mul_div (a := s 1 * s 1),
          div_mul_eq_mul_div (a := s (m + 1) * s (m - 1)), hcancel _ _ _ _ (hs _ hone).ne' (hs _ hone).ne',
          hcancel _ _ _ _ (hs _ hplus).ne' (hs _ hminus).ne', ← add_div, ← hex,
          div_mul_div_comm]
      have hconc := strictConcaveOn_log_Ioi.concaveOn.2
        (show q 1 i * q 1 (i + m) ∈ Set.Ioi 0 from mul_pos (hq _ _ hone) (hq _ _ hone))
        (show q (m + 1) i * q (m - 1) (i + 1) ∈ Set.Ioi 0 from
          mul_pos (hq _ _ hplus) (hq _ _ hminus)) hw.le hw'.le hww
      simp only [smul_eq_mul, hcomb, Real.log_mul (hq 1 i hone).ne' (hq 1 (i + m) hone).ne',
        Real.log_mul (hq (m + 1) i hplus).ne' (hq (m - 1) (i + 1) hminus).ne',
        Real.log_mul (hq m i hm₀).ne' (hq m (i + 1) hm₀).ne'] at hconc
      exact hconc
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hlocal i
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have hshift (a j : Fin n) : (∑ i, f j (i + a)) = F j := Equiv.sum_comp (Equiv.addRight a) (f j)
    rw [hshift, hshift, hshift] at hsum
    change w * (F 1 + F 1) + w' * (F (m + 1) + F (m - 1)) ≤ F m + F m at hsum
    have ha : w * (F m + F m) < w * (F 1 + F 1) :=
      mul_lt_mul_of_pos_left (add_lt_add h h) hw
    have hb : w' * (F m + F m) ≤ w' * (F (m + 1) + F (m - 1)) :=
      mul_le_mul_of_nonneg_left (add_le_add (hmin' _ hplus) (hmin' _ hminus)) hw'.le
    have hbad := (add_lt_add_of_lt_of_le ha hb).trans_le hsum
    rw [← add_mul, hww, one_mul] at hbad
    exact (lt_irrefl _) hbad
  have hsone : s 1 = Real.sin (Real.pi / n) := by simp only [s, h₁, Nat.cast_one, mul_one]
  by_contra! h
  have hl (i : Fin n) : f k i < f 1 i := by
    apply Real.log_lt_log (div_pos (hd _ _ hk) (hs _ hk))
    apply (div_lt_div_iff₀ (hs _ hk) (hs _ hone)).mpr
    simpa only [hsone, d, mul_comm] using h i
  have hsum : F k < F 1 :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hl i)
  exact (not_lt_of_ge (hF k hk)) hsum

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_312858.main := by
  classical
  intro n hn X
  let : NeZero n := ⟨by omega⟩
  by_cases hz : ∃ i j : Fin n, i < j ∧ Δ X i j = 0
  · obtain ⟨i, j, hij, h⟩ := hz
    exact ⟨i, j, i, j, hij, hij, by simp [h]⟩
  have hne (i j : Fin n) (hij : i ≠ j) : Δ X i j ≠ 0 := by
    intro h
    rcases lt_or_gt_of_ne hij with hl | hl
    · exact hz ⟨i, j, hl, h⟩
    · have he : Δ X j i = -Δ X i j := by unfold Δ; ring
      exact hz ⟨j, i, hl, by rw [he, h, neg_zero]⟩
  obtain ⟨Y, σ, hσ, hY⟩ := order_directions X hne hn
  let k : Fin n := ⟨n / 2, by omega⟩
  have hk : k ≠ 0 := Fin.val_ne_zero_iff.mp (by change n / 2 ≠ 0; omega)
  obtain ⟨i, hi⟩ := sorted_bound hn Y hY k hk
  have hOne : (1 : Fin n) ≠ 0 := by
    intro he
    have := congrArg Fin.val he
    rw [Fin.val_one', Nat.mod_eq_of_lt (show 1 < n by omega), Fin.val_zero] at this
    omega
  have hp (j : Fin n) (hj : j ≠ 0) :
      ∃ a b : Fin n, a < b ∧ |Δ Y i (i + j)| = |Δ X a b| := by
    have hi' : i ≠ i + j := by simpa [eq_comm (a := i)] using hj
    rcases lt_or_gt_of_ne (σ.injective.ne hi') with h | h
    · exact ⟨_, _, h, hσ _ _⟩
    · exact ⟨_, _, h, (hσ _ _).trans (abs_minor_symm X _ _)⟩
  obtain ⟨a, b, hab, hₐ⟩ := hp k hk
  obtain ⟨c, e, hce, hEdge⟩ := hp 1 hOne
  exact ⟨a, b, c, e, hab, hce, by simpa only [hₐ, hEdge] using hi⟩
