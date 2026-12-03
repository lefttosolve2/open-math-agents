import OMAStatements.S_arxiv_2102_12383
import Mathlib

open Finset OMA.S_arxiv_2102_12383

private lemma two_ne_zero_of_ringChar_ne_two {F : Type*} [Field F] (h2 : ringChar F ≠ 2) :
    (2 : F) ≠ 0 := by
  intro h
  have hdvd : ringChar F ∣ 2 := (ringChar.spec F 2).mp (by simpa using h)
  have hle : ringChar F ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  have hprime_or_zero : Nat.Prime (ringChar F) ∨ ringChar F = 0 :=
    CharP.char_is_prime_or_zero F (ringChar F)
  rcases hprime_or_zero with hp | h0
  · have := hp.two_le; omega
  · rw [h0] at hdvd; exact absurd (Nat.eq_zero_of_zero_dvd hdvd) (by decide)

private lemma neg_one_ne_one_of_two_ne_zero {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) :
    (-1 : F) ≠ 1 := by
  intro h
  apply h2
  calc (2 : F) = 1 + 1 := one_add_one_eq_two.symm
    _ = -1 + 1 := by rw [h]
    _ = 0 := neg_add_cancel 1

private lemma legendre_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F] :
    legendre F 0 = 0 := by
  unfold legendre
  have hset : (univ.filter fun x : F => x ^ 2 = 0) = {0} := by
    ext x
    simp
  rw [hset, card_singleton]
  rfl

private lemma legendre_sq_mul {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (u : Fˣ) (a : F) : legendre F ((u : F) ^ 2 * a) = legendre F a := by
  unfold legendre
  congr 1
  congr 1
  refine Finset.card_bij (fun x _ => (u⁻¹ : Fˣ) * x) ?_ ?_ ?_
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    rw [mul_pow, hx, ← mul_assoc, ← mul_pow]
    have hu : ((u⁻¹ : Fˣ) : F) * (u : F) = 1 := u.inv_mul
    rw [hu, one_pow, one_mul]
  · intro x _ y _ hxy
    have := congrArg (fun z => (u : F) * z) hxy
    simpa [← mul_assoc] using this
  · intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy
    refine ⟨(u : F) * y, ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and]
      rw [mul_pow, hy]
    · simp

private lemma legendre_of_isSquare_ne_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) {a : F} (ha : a ≠ 0) (hsq : IsSquare a) : legendre F a = 1 := by
  obtain ⟨r, rfl⟩ := hsq
  have hr : r ≠ 0 := by
    intro h0; exact ha (by simp [h0])
  unfold legendre
  have hset : (univ.filter fun x : F => x ^ 2 = r * r) = {r, -r} := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    rw [← sq, sq_eq_sq_iff_eq_or_eq_neg]
  have hne : r ≠ -r := by
    intro h
    have hmul : (2 : F) * r = 0 := by
      calc (2 : F) * r = r + r := two_mul r
        _ = r + -r := by nth_rw 2 [h]
        _ = 0 := add_neg_cancel r
    exact (mul_eq_zero.mp hmul).elim h2 hr
  rw [hset, card_pair hne]
  norm_num

private lemma legendre_of_not_isSquare {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {a : F} (hnsq : ¬ IsSquare a) : legendre F a = -1 := by
  unfold legendre
  have hset : (univ.filter fun x : F => x ^ 2 = a) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro x _ hx
    exact hnsq ⟨x, by rw [← sq, hx]⟩
  rw [hset, card_empty]
  norm_num

private lemma exists_nonsquare_mul_neg {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) : ∃ c : Fˣ, ∀ a : F, legendre F ((c : F) * a) = - legendre F a := by
  let sqHom : Fˣ →* Fˣ := {
    toFun := fun x => x ^ 2
    map_one' := one_pow 2
    map_mul' := fun x y => mul_pow x y 2
  }
  have hnotinj : ¬ Function.Injective sqHom := by
    intro hinj
    have h1 : sqHom (-1) = sqHom 1 := by simp [sqHom]
    have hne : (-1 : Fˣ) ≠ 1 := by
      intro heq
      exact neg_one_ne_one_of_two_ne_zero h2 (congrArg Units.val heq)
    exact hne (hinj h1)
  have hnotsurj : ¬ Function.Surjective sqHom := by
    intro hsurj
    exact hnotinj ((Finite.injective_iff_surjective).mpr hsurj)
  rw [Function.Surjective] at hnotsurj
  push Not at hnotsurj
  obtain ⟨c, hc⟩ := hnotsurj
  have hc_nsq : ¬ IsSquare (c : F) := by
    rintro ⟨r, hr⟩
    have hr0 : r ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hr
      exact c.ne_zero hr
    refine hc (Units.mk0 r hr0) ?_
    ext
    simp [sqHom, sq, hr]
  have hker_card : Nat.card sqHom.ker = 2 := by
    have hset : (sqHom.ker : Set Fˣ) = {1, -1} := by
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, sqHom]
      constructor
      · intro hx
        have hx' : (x : F) ^ 2 = 1 ^ 2 := by simpa using congrArg Units.val hx
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx' with h | h
        · exact Or.inl (Units.ext h)
        · exact Or.inr (Units.ext h)
      · rintro (rfl | rfl) <;> simp
    have hne : (1 : Fˣ) ≠ -1 := fun h =>
      neg_one_ne_one_of_two_ne_zero h2 (congrArg Units.val h).symm
    change Nat.card (sqHom.ker : Set Fˣ) = 2
    rw [hset, Nat.card_coe_set_eq, Set.ncard_pair hne]
  have him_index : sqHom.range.index = 2 := by
    have h1 := Subgroup.card_mul_index sqHom.range
    have h2' := Subgroup.card_eq_card_quotient_mul_card_subgroup sqHom.ker
    have h3 : Nat.card (Fˣ ⧸ sqHom.ker) = Nat.card sqHom.range :=
      Nat.card_congr (QuotientGroup.quotientKerEquivRange sqHom).toEquiv
    rw [h3, hker_card] at h2'
    have hpos : 0 < Nat.card sqHom.range := Nat.card_pos
    have heq : Nat.card sqHom.range * sqHom.range.index = Nat.card sqHom.range * 2 := by
      linarith
    exact Nat.eq_of_mul_eq_mul_left hpos heq
  have hmul_sq : ∀ x : Fˣ, x ∉ sqHom.range → c * x ∈ sqHom.range := by
    intro x hx
    have hc_not : c ∉ sqHom.range := fun ⟨y, hy⟩ => hc y hy
    have hcard : Nat.card (Fˣ ⧸ sqHom.range) = 2 := him_index
    have hne_c : (c : Fˣ ⧸ sqHom.range) ≠ 1 := by
      intro h; exact hc_not ((QuotientGroup.eq_one_iff c).mp h)
    have hne_x : (x : Fˣ ⧸ sqHom.range) ≠ 1 := by
      intro h; exact hx ((QuotientGroup.eq_one_iff x).mp h)
    have hcx_eq : (c : Fˣ ⧸ sqHom.range) = (x : Fˣ ⧸ sqHom.range) := by
      have : Fintype (Fˣ ⧸ sqHom.range) := Fintype.ofFinite _
      have hfcard : Fintype.card (Fˣ ⧸ sqHom.range) = 2 := by
        rwa [← Nat.card_eq_fintype_card]
      by_contra hne_cx
      have h3 : ({(1 : Fˣ ⧸ sqHom.range), (c : Fˣ ⧸ sqHom.range), (x : Fˣ ⧸ sqHom.range)} :
          Finset (Fˣ ⧸ sqHom.range)).card = 3 := by
        rw [card_insert_of_notMem, card_pair hne_cx]
        simp [hne_c.symm, hne_x.symm]
      have hle := Finset.card_le_univ
        ({(1 : Fˣ ⧸ sqHom.range), (c : Fˣ ⧸ sqHom.range), (x : Fˣ ⧸ sqHom.range)} :
          Finset (Fˣ ⧸ sqHom.range))
      omega
    have hcinv : c⁻¹ * x ∈ sqHom.range := QuotientGroup.eq.mp hcx_eq
    have hc2 : c * c ∈ sqHom.range := ⟨c, by simp [sqHom, sq]⟩
    have := sqHom.range.mul_mem hc2 hcinv
    simpa [mul_assoc] using this
  refine ⟨c, fun a => ?_⟩
  by_cases ha : a = 0
  · subst ha; simp [legendre_zero]
  · by_cases hsq : IsSquare a
    · rw [legendre_of_isSquare_ne_zero h2 ha hsq]
      have hnsq_ca : ¬ IsSquare ((c : F) * a) := by
        rintro ⟨y, hy⟩
        obtain ⟨r, rfl⟩ := hsq
        have hr0 : r ≠ 0 := fun h0 => ha (by simp [h0])
        refine hc_nsq ⟨y / r, ?_⟩
        field_simp [hr0]
        simpa [sq] using hy
      rw [legendre_of_not_isSquare hnsq_ca]
    · rw [legendre_of_not_isSquare hsq]
      let au : Fˣ := Units.mk0 a ha
      have hau : au ∉ sqHom.range := by
        rintro ⟨y, hy⟩
        refine hsq ⟨(y : F), ?_⟩
        have := congrArg Units.val hy
        simpa [sqHom, sq, au] using this.symm
      obtain ⟨y, hy⟩ := hmul_sq au hau
      have hsq_ca : IsSquare ((c : F) * a) := by
        refine ⟨(y : F), ?_⟩
        have := congrArg Units.val hy
        simpa [sqHom, sq, au] using this.symm
      have hca0 : (c : F) * a ≠ 0 := mul_ne_zero c.ne_zero ha
      rw [legendre_of_isSquare_ne_zero h2 hca0 hsq_ca]
      norm_num

private lemma aeval_smul_homogeneous {F : Type*} [Field F] {N D : ℕ}
    (P : MvPolynomial (Fin N) ℤ) (hP : P.IsHomogeneous D) (c : F) (α : Fin N → F) :
    MvPolynomial.aeval (fun i => c * α i) P = c ^ D * MvPolynomial.aeval α P := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : ∑ i ∈ d.support, d i = D := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hP (MvPolynomial.mem_support_iff.mp hd)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2102_12383.main := by
  intro F _ _ _ hchar N P D hP hodd
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar
  obtain ⟨c, hc⟩ := exists_nonsquare_mul_neg h2
  obtain ⟨k, rfl⟩ := hodd
  have hsum_neg : legendreSum F P = - legendreSum F P := by
    unfold legendreSum
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun α _ => fun i => (c : F) * α i) (fun _ _ => mem_univ _) ?_ ?_ ?_
    · intro α _ β _ hαβ
      ext i
      have hi := congrFun hαβ i
      exact mul_left_cancel₀ c.ne_zero hi
    · intro β _
      refine ⟨fun i => ((c⁻¹ : Fˣ) : F) * β i, mem_univ _, ?_⟩
      ext i
      simp
    · intro α _
      rw [aeval_smul_homogeneous P hP (c : F) α]
      have hpow : (c : F) ^ (2 * k + 1) = (c : F) * ((c ^ k : Fˣ) : F) ^ 2 := by
        simp [pow_succ, pow_mul, mul_comm]
      rw [hpow, mul_assoc, hc, legendre_sq_mul, neg_neg]
  omega
