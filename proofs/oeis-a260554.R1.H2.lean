import OMAReductions.R_oeis_a260554_R1

/-!
# Prime-power terms for primes of the form x² + 4y²

This is the error estimate in @survexman's OMA reduction of the theorem of
Ben Green and Mehtaab Sawhney (arXiv:2410.04189). Nonzero von Mangoldt weights
restrict the variables to prime powers. When both coordinates are odd primes,
the quadratic form is 5 modulo 8, so a composite prime power it represents has
exponent at least three. Fixing the first coordinate and the value of the form
determines the second coordinate. These two facts bound the number of
exceptional pairs without a prime number theorem.

For N ≤ t^24, the exceptional values have at most 2t^16 choices for a base
and 52t choices for an exponent. Each of the three logarithmic weights is at
most 52t. Taking t just above the 24th root of N gives a power saving.
-/

-- Credit: @vincentkoc
namespace PrimePowerError
open Finset ArithmeticFunction

private def values (t : ℕ) : Finset ℕ :=
  insert 2 (((range (2*t^16 + 1)) ×ˢ (range (52*t+1))).image
    (fun pe : ℕ × ℕ => pe.1 ^ pe.2))

private theorem scale_exp (t : ℕ) (ht : 1 ≤ t) : 5*t^48 ≤ 2^(52*t) := by
  have a : t ≤ 2^t := Nat.le_of_lt (Nat.lt_two_pow_self)
  calc
    5*t^48 ≤ 2^3 * (2^t)^48 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left a 48)
    _ = 2^(3 + t*48) := by rw [pow_add, pow_mul]
    _ ≤ 2^(52*t) := Nat.pow_le_pow_right (by decide) (by omega)

private theorem values_mem {t x : ℕ} (ht : 1 ≤ t)
    (hx : x ≤ 5*t^48) (h : IsPrimePow x) (hp : ¬x.Prime)
    (hsmall : x ≤ t^24 ∨ ∀ d : ℕ, d^2 ≠ x) : x ∈ values t := by
  obtain ⟨p,e,hp',he,rfl⟩ := (isPrimePow_nat_iff x).mp h
  have he2 : 2 ≤ e := by
    by_contra! h
    have : e = 1 := by omega
    simp_all
  have hb : p ≤ 2*t^16 := by
    rcases hsmall with hs | hs
    · have h2 : p^2 ≤ (t^12)^2 := by
        rw [← pow_mul]; exact (Nat.pow_le_pow_right hp'.pos he2).trans hs
      have h12 := (Nat.pow_le_pow_iff_left (by decide : (2:ℕ)≠0)).mp h2
      have hl : t^12 ≤ t^16 := Nat.pow_le_pow_right ht (by decide)
      omega
    · have he3 : 3 ≤ e := by
        by_contra! hn
        have : e = 2 := by omega
        exact hs p (by rw [this])
      have h3 : p^3 ≤ (2*t^16)^3 := calc
        _ ≤ p^e := Nat.pow_le_pow_right hp'.pos he3
        _ ≤ 5*t^48 := hx
        _ ≤ (2*t^16)^3 := by rw [mul_pow, ← pow_mul]; norm_num; omega
      exact (Nat.pow_le_pow_iff_left (by decide : (3:ℕ)≠0)).mp h3
  have hpow : 2^e ≤ 2^(52*t) := (Nat.pow_le_pow_left hp'.two_le e).trans (hx.trans (scale_exp t ht))
  have he' := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp hpow
  apply Finset.mem_insert_of_mem
  apply mem_image.mpr
  exact ⟨(p,e), mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩,rfl⟩

private theorem square_residue (a : ℕ) : a^2 % 8 = 0 ∨ a^2 % 8 = 1 ∨ a^2 % 8 = 4 := by
  have h : a%8 < 8 := Nat.mod_lt _ (by decide)
  rw [Nat.pow_mod]
  generalize a%8 = u at *
  interval_cases u <;> decide

private theorem odd_sq_residue {x : ℕ} (hx : x % 2 = 1) : x^2 % 8 = 1 := by
  have h : x%8 < 8 := Nat.mod_lt _ (by decide)
  have h' : x%8%2 = 1 := by omega
  rw [Nat.pow_mod]
  generalize x%8 = u at *
  interval_cases u <;> norm_num at *

private theorem nonsquare {x y : ℕ} (hx : x.Prime) (hy : y.Prime)
    (hne : x ≠ 2) (hne' : y ≠ 2) (d : ℕ) : d^2 ≠ x^2 + 4*y^2 := by
  have h1 := odd_sq_residue (hx.eq_two_or_odd.resolve_left hne)
  have h2 := odd_sq_residue (hy.eq_two_or_odd.resolve_left hne')
  have hm : (x^2 + 4*y^2)%8 = 5 := by rw [Nat.add_mod, Nat.mul_mod, h1, h2]
  intro h
  have h' := square_residue d
  omega


private theorem coord_bound {t N x : ℕ} (ht : 1 ≤ t) (hN : N ≤ t^24) (hx : x ≤ N) :
    x ≤ 5*t^48 := by
  have := Nat.pow_le_pow_right ht (show 24 ≤ 48 by decide)
  omega

private theorem form_bound {t N x y : ℕ} (hN : N ≤ t^24) (hx : x ≤ N) (hy : y ≤ N) :
    x^2 + 4*y^2 ≤ 5*t^48 := by
  have a := Nat.pow_le_pow_left (hx.trans hN) 2
  have b := Nat.pow_le_pow_left (hy.trans hN) 2
  rw [← pow_mul] at a b
  change x^2 ≤ t^48 at a
  change y^2 ≤ t^48 at b
  omega

private noncomputable def err (x y : ℕ) : ℝ :=
  if x.Prime ∧ y.Prime ∧ (x^2+4*y^2).Prime then 0
  else vonMangoldt x * vonMangoldt y * vonMangoldt (x^2+4*y^2)

private theorem covered {t N x y : ℕ} (ht : 1 ≤ t) (hN : N ≤ t^24) (hx : x ≤ N) (hy : y ≤ N)
    (hw : err x y ≠ 0) : x ∈ values t ∨ y ∈ values t ∨ x^2+4*y^2 ∈ values t := by
  have w : vonMangoldt x * vonMangoldt y * vonMangoldt (x^2+4*y^2) ≠ 0 := by
    intro h
    by_cases h' : x.Prime ∧ y.Prime ∧ (x^2+4*y^2).Prime <;> simp [err, h, h'] at hw
  have a := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp w).1).1
  have b := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp w).1).2
  have c := (mul_ne_zero_iff.mp w).2
  by_cases xp : x.Prime
  · by_cases yp : y.Prime
    · by_cases h2 : x = 2
      · exact Or.inl (by simp [values, h2])
      by_cases k2 : y = 2
      · exact Or.inr (Or.inl (by simp [values, k2]))
      have zp : ¬(x^2+4*y^2).Prime := by intro h; exact hw (by simp [err,xp,yp,h])
      exact Or.inr (Or.inr (values_mem ht (form_bound hN hx hy) (vonMangoldt_ne_zero_iff.mp c)
        zp (Or.inr (nonsquare xp yp h2 k2))))
    · exact Or.inr (Or.inl (values_mem ht (coord_bound ht hN hy) (vonMangoldt_ne_zero_iff.mp b)
        yp (Or.inl (hy.trans hN))))
  · exact Or.inl (values_mem ht (coord_bound ht hN hx) (vonMangoldt_ne_zero_iff.mp a)
      xp (Or.inl (hx.trans hN)))

private theorem lambda_bound {n t : ℕ} (ht : 1 ≤ t) (hn : n ≤ 5*t^48) :
    vonMangoldt n ≤ (52*t : ℕ) := by
  rcases Nat.eq_zero_or_pos n with rfl | nh
  · simp
  have h : (n:ℝ) ≤ (2:ℝ)^(52*t) := by exact_mod_cast hn.trans (scale_exp t ht)
  calc
    _ ≤ Real.log (n:ℝ) := vonMangoldt_le_log
    _ ≤ Real.log ((2:ℝ)^(52*t)) := Real.log_le_log (by positivity) h
    _ = (52*t:ℕ) * Real.log (2:ℝ) := Real.log_pow ..
    _ ≤ _ := by
      have h2 : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) (52*t))

private theorem err_bound {t N x y : ℕ} (ht : 1 ≤ t) (hN : N ≤ t^24) (hx : x ≤ N) (hy : y ≤ N) :
    err x y ≤ ((52*t:ℕ):ℝ)^3 := by
  unfold err
  split_ifs
  · positivity
  · calc
      _ ≤ (((52*t:ℕ):ℝ) * (52*t:ℕ)) * (52*t:ℕ) :=
        mul_le_mul (mul_le_mul (lambda_bound ht (coord_bound ht hN hx))
          (lambda_bound ht (coord_bound ht hN hy)) vonMangoldt_nonneg (by positivity))
          (lambda_bound ht (form_bound hN hx hy)) vonMangoldt_nonneg (by positivity)
      _ = _ := by ring


private theorem values_card (t : ℕ) (ht : 1 ≤ t) : (values t).card ≤ 160*t^17 := by
  have h16 : 1 ≤ t^16 := Nat.one_le_pow 16 t ht
  have h : (values t).card ≤ (2*t^16+1)*(52*t+1)+1 := by
    unfold values
    exact (Finset.card_insert_le ..).trans (Nat.add_le_add_right (Finset.card_image_le.trans_eq (by simp)) 1)
  calc
    _ ≤ _ := h
    _ ≤ (3*t^16)*(53*t)+1 := Nat.add_le_add_right (Nat.mul_le_mul (by omega) (by omega)) 1
    _ ≤ _ := by
      have h17 : 1 ≤ t^17 := Nat.one_le_pow 17 t ht
      calc
        _ = 159*t^17+1 := by ring
        _ ≤ _ := by omega

private theorem support_card (t N : ℕ) (ht : 1 ≤ t) (hN : N ≤ t^24) :
    (((range (N+1) ×ˢ range (N+1)).filter fun p : ℕ × ℕ => err p.1 p.2 ≠ 0).card) ≤
      3*(N+1)*(values t).card := by
  classical
  let D := range (N+1)
  let V := values t
  let F := (D ×ˢ D).filter fun p : ℕ × ℕ => p.1^2+4*p.2^2 ∈ V
  let W := (V ×ˢ D ∪ D ×ˢ V) ∪ F
  have hin : ((D ×ˢ D).filter fun p : ℕ × ℕ => err p.1 p.2 ≠ 0) ⊆ W := by
    rintro ⟨x,y⟩ h
    obtain ⟨hp,hw⟩ := mem_filter.mp h
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    rcases covered ht hN (Nat.lt_succ_iff.mp (mem_range.mp hx)) (Nat.lt_succ_iff.mp (mem_range.mp hy)) hw with h | h | h
    · exact mem_union_left _ (mem_union_left _ (mem_product.mpr ⟨h,hy⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_product.mpr ⟨hx,h⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨hp,h⟩)
  have hF : F.card ≤ (D ×ˢ V).card := by
    refine card_le_card_of_injOn (fun p : ℕ × ℕ => (p.1,p.1^2+4*p.2^2)) ?_ ?_
    · intro p hp
      obtain ⟨hd,hv⟩ := mem_filter.mp hp
      exact mem_product.mpr ⟨(mem_product.mp hd).1,hv⟩
    · intro p _ q _ h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      dsimp at h1 h2
      rw [h1] at h2
      apply Prod.ext h1
      apply (Nat.pow_left_inj (by decide : (2:ℕ) ≠ 0)).mp
      omega
  calc
    _ ≤ W.card := card_le_card hin
    _ ≤ ((V ×ˢ D).card + (D ×ˢ V).card) + (D ×ˢ V).card :=
      (card_union_le ..).trans (Nat.add_le_add (card_union_le ..) hF)
    _ = _ := by simp only [card_product, D, V, card_range]; ring

private theorem total_bound (t N : ℕ) (ht : 1 ≤ t) (hN : N ≤ t^24) :
    ∑ x ∈ range (N+1), ∑ y ∈ range (N+1), err x y ≤
      (3*(N+1)*(160*t^17)*(52*t)^3 : ℕ) := by
  classical
  let S := (range (N+1) ×ˢ range (N+1)).filter fun p : ℕ × ℕ => err p.1 p.2 ≠ 0
  have hc : S.card ≤ 3*(N+1)*(160*t^17) := (support_card t N ht hN).trans
    (Nat.mul_le_mul_left _ (values_card t ht))
  have hs : ∑ x ∈ range (N+1), ∑ y ∈ range (N+1), err x y =
      ∑ p ∈ S, err p.1 p.2 := by
    rw [← sum_product', sum_filter]
    apply sum_congr rfl
    intro p _
    by_cases h : err p.1 p.2 = 0 <;> simp [h]
  rw [hs]
  calc
    _ ≤ S.card • ((52*t:ℕ):ℝ)^3 := by
      apply sum_le_card_nsmul
      intro p hp
      obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp hp).1
      exact err_bound ht hN (Nat.lt_succ_iff.mp (mem_range.mp hx)) (Nat.lt_succ_iff.mp (mem_range.mp hy))
    _ ≤ _ := by
      simp only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
      gcongr
      exact_mod_cast hc


private def constant : ℕ := 3*2*160*52^3*2^20

private theorem integer_bound {N k : ℕ} (hk : 1 ≤ k) (hkN : k^24 ≤ N) :
    3*(N+1)*(160*(k+1)^17)*(52*(k+1))^3*k ≤ constant*N^2 := by
  have hn : 1 ≤ N := (Nat.one_le_pow 24 k hk).trans hkN
  have h21 : k^21 ≤ N := (Nat.pow_le_pow_right hk (show 21 ≤ 24 by decide)).trans hkN
  calc
    _ = (3*160*52^3)*(N+1)*(k+1)^20*k := by ring
    _ ≤ (3*160*52^3)*(2*N)*(2*k)^20*k := by gcongr <;> omega
    _ = constant*N*k^21 := by unfold constant; ring
    _ ≤ constant*N*N := Nat.mul_le_mul_left _ h21
    _ = _ := by ring

private theorem negligible (ε : ℝ) (he : 0 < ε) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    ∑ x ∈ range (N+1), ∑ y ∈ range (N+1), err x y ≤ ε*(N:ℝ)^2 := by
  obtain ⟨K,hK⟩ := exists_nat_gt ((constant:ℝ)/ε)
  refine ⟨(K+1)^24, ?_⟩
  intro N hN
  let k := Nat.nthRoot 24 N
  have hk1 : K+1 ≤ k := (Nat.le_nthRoot_iff (by decide : (24:ℕ) ≠ 0)).2 hN
  have hk : 1 ≤ k := by omega
  have hlo : k^24 ≤ N := Nat.pow_nthRoot_le (Or.inl (by decide))
  have hhi : N ≤ (k+1)^24 := (Nat.lt_pow_nthRoot_add_one (by decide) N).le
  have heK := (div_lt_iff₀ he).mp hK
  have hC : (constant:ℝ) ≤ (k:ℝ)*ε := heK.le.trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (show K ≤ k by omega)) he.le)
  let z := 3*(N+1)*(160*(k+1)^17)*(52*(k+1))^3
  have hz : (z:ℝ)*(k:ℝ) ≤ (constant:ℝ)*(N:ℝ)^2 := by exact_mod_cast integer_bound hk hlo
  refine (total_bound (k+1) N (by omega) hhi).trans ?_
  change (z:ℝ) ≤ _
  apply le_of_mul_le_mul_right _ (by exact_mod_cast Nat.zero_lt_of_lt hk : (0:ℝ) < k)
  calc
    _ ≤ (constant:ℝ)*(N:ℝ)^2 := hz
    _ ≤ ((k:ℝ)*ε)*(N:ℝ)^2 := mul_le_mul_of_nonneg_right hC (sq_nonneg _)
    _ = _ := by ring

end PrimePowerError

theorem OMA.solution : OMA.R_oeis_a260554_R1.H2 := PrimePowerError.negligible
