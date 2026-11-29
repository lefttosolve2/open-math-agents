import OMAStatements.S_oeis_a156703
import Mathlib.Tactic

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.S_oeis_a156703

open Classical

private lemma infinite_isReg : Set.Infinite {m : ℕ | IsReg m} := by
  refine Set.infinite_of_injective_forall_mem (f := fun i : ℕ => 2 ^ i) ?_ ?_
  · intro i j h
    exact Nat.pow_right_injective (by norm_num : 2 ≤ 2) h
  · intro i
    exact ⟨i, 0, by simp⟩

private lemma isReg_pos {m : ℕ} (hm : IsReg m) : 0 < m := by
  rcases hm with ⟨i, j, rfl⟩
  positivity

private lemma isReg_factorization {i j : ℕ} :
    (2 ^ i * 5 ^ j).factorization 2 = i ∧ (2 ^ i * 5 ^ j).factorization 5 = j := by
  have h20 : (2 ^ i : ℕ) ≠ 0 := by positivity
  have h50 : (5 ^ j : ℕ) ≠ 0 := by positivity
  rw [Nat.factorization_mul h20 h50, Finsupp.add_apply, Finsupp.add_apply,
    Nat.Prime.factorization_pow (by norm_num : Nat.Prime 2),
    Nat.Prime.factorization_pow (by norm_num : Nat.Prime 5)]
  simp

private lemma nth_isReg_zero : Nat.nth IsReg 0 = 1 := by
  have h1 : IsReg 1 := ⟨0, 0, by simp⟩
  have hmem : IsReg (Nat.nth IsReg 0) := Nat.nth_mem_of_infinite infinite_isReg 0
  have hpos : 0 < Nat.nth IsReg 0 := isReg_pos hmem
  have hle : Nat.nth IsReg 0 ≤ 1 := by
    have hcount : Nat.nth IsReg (Nat.count IsReg 1) = 1 := Nat.nth_count h1
    have hmono : Nat.nth IsReg 0 ≤ Nat.nth IsReg (Nat.count IsReg 1) :=
      (Nat.nth_strictMono infinite_isReg).monotone (Nat.zero_le _)
    omega
  omega

private lemma digits_len_a_eq (n : ℕ) (hn : 1 ≤ n) :
    (Nat.digits 10 (a n)).length =
      max ((Nat.nth IsReg n).factorization 2) ((Nat.nth IsReg n).factorization 5) := by
  set k := Nat.nth IsReg n
  have hk_reg : IsReg k := Nat.nth_mem_of_infinite infinite_isReg n
  rcases hk_reg with ⟨i, j, hijk⟩
  have hk_gt1 : 1 < k := by
    have hlt := Nat.nth_strictMono infinite_isReg (show 0 < n by omega)
    rw [nth_isReg_zero] at hlt
    exact hlt
  have hfac := isReg_factorization (i := i) (j := j)
  have hf2 : k.factorization 2 = i := by rw [hijk]; exact hfac.1
  have hf5 : k.factorization 5 = j := by rw [hijk]; exact hfac.2
  set d := max i j
  have hd_pos : 1 ≤ d := by
    by_contra h0
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    rw [hi0, hj0] at hijk
    omega
  have hk_dvd : k ∣ 10 ^ d := by
    rw [hijk, show (10 : ℕ) = 2 * 5 by rfl, mul_pow]
    exact mul_dvd_mul (Nat.pow_dvd_pow 2 (le_max_left i j)) (Nat.pow_dvd_pow 5 (le_max_right i j))
  have ha_eq : a n = 10 ^ d - 10 ^ d / k := by
    dsimp only [a]
    change 10 ^ max (k.factorization 2) (k.factorization 5) * (k - 1) / k = 10 ^ d - 10 ^ d / k
    rw [hf2, hf5]
    rcases hk_dvd with ⟨q, hq⟩
    have hq_pos : 0 < q := by
      by_contra h0
      have : q = 0 := by omega
      rw [this, mul_zero] at hq
      have : 0 < 10 ^ d := by positivity
      omega
    have hk_pos : 0 < k := by omega
    have hdiv1 : 10 ^ d / k = q := by rw [hq, Nat.mul_div_cancel_left q hk_pos]
    have hdiv2 : 10 ^ d * (k - 1) / k = q * (k - 1) := by
      rw [hq, mul_assoc, Nat.mul_div_cancel_left _ hk_pos]
    rw [hdiv1, hdiv2, hq]
    have : k * q - q = q * (k - 1) := by
      zify [hk_pos, show q ≤ k * q from Nat.le_mul_of_pos_left q hk_pos]
      ring
    exact this.symm
  have ha_pos : 0 < a n := by
    rw [ha_eq]
    have hlt : 10 ^ d / k < 10 ^ d := Nat.div_lt_self (by positivity) hk_gt1
    omega
  have ha_ge : 10 ^ (d - 1) ≤ a n := by
    rw [ha_eq]
    have hdiv_le : 10 ^ d / k ≤ 10 ^ d / 2 := Nat.div_le_div_left (by omega) (by omega)
    have h10 : 10 ^ d = 10 * 10 ^ (d - 1) := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
    omega
  have ha_lt : a n < 10 ^ d := by
    rw [ha_eq]
    have hq_pos : 0 < 10 ^ d / k := Nat.div_pos (Nat.le_of_dvd (by positivity) hk_dvd) (by omega)
    omega
  rw [hf2, hf5]
  have hlog : Nat.log 10 (a n) = d - 1 := by
    apply le_antisymm
    · exact Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr (by
        rwa [show (d - 1).succ = d by omega]))
    · exact (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr ha_ge
  rw [Nat.digits_len 10 (a n) (by norm_num) (by omega), hlog]
  omega

end OMA.S_oeis_a156703

open Classical in
theorem OMA.solution : type_of% @OMA.S_oeis_a156703.main := by
  intro L hL
  let T : Finset (ℕ × ℕ) :=
    (Finset.range (L + 1) ×ˢ Finset.range (L + 1)).filter (fun p => max p.1 p.2 = L)
  have hT_card : T.card = 2 * L + 1 := by
    have hdisj : Disjoint
        ((Finset.range (L + 1)).image (fun j => (L, j)))
        ((Finset.range L).image (fun i => (i, L))) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨j, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨i, hi, heq⟩
      have hi' : i < L := Finset.mem_range.mp hi
      cases heq
      omega
    have hTeq : T =
        ((Finset.range (L + 1)).image (fun j => (L, j))) ∪
        ((Finset.range L).image (fun i => (i, L))) := by
      ext ⟨i, j⟩
      simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_union,
        Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hi, hj⟩, hmax⟩
        by_cases h1 : i = L
        · left; exact ⟨j, by omega, h1.symm, rfl⟩
        · right; exact ⟨i, by omega, rfl, by omega⟩
      · rintro (⟨j', hj', rfl, rfl⟩ | ⟨i', hi', rfl, rfl⟩)
        · exact ⟨⟨by omega, by omega⟩, by omega⟩
        · exact ⟨⟨by omega, by omega⟩, by omega⟩
    rw [hTeq, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun a b h => by cases h; rfl),
      Finset.card_image_of_injective _ (fun a b h => by cases h; rfl),
      Finset.card_range, Finset.card_range]
    omega
  let f : ℕ × ℕ → ℕ := fun p => Nat.count OMA.S_oeis_a156703.IsReg (2 ^ p.1 * 5 ^ p.2)
  have hset : {n : ℕ | 1 ≤ n ∧ (Nat.digits 10 (OMA.S_oeis_a156703.a n)).length = L} =
      f '' (T : Set (ℕ × ℕ)) := by
    ext n
    simp only [Set.mem_setOf_eq, Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨hn, hlen⟩
      have hreg : OMA.S_oeis_a156703.IsReg (Nat.nth OMA.S_oeis_a156703.IsReg n) :=
        Nat.nth_mem_of_infinite OMA.S_oeis_a156703.infinite_isReg n
      rcases hreg with ⟨i, j, hijk⟩
      have hfac := OMA.S_oeis_a156703.isReg_factorization (i := i) (j := j)
      have hmax : max i j = L := by
        rw [OMA.S_oeis_a156703.digits_len_a_eq n hn, hijk, hfac.1, hfac.2] at hlen
        exact hlen
      refine ⟨(i, j), ?_, ?_⟩
      · simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨by omega, by omega⟩, hmax⟩
      · dsimp only [f]
        rw [← hijk, Nat.count_nth_of_infinite OMA.S_oeis_a156703.infinite_isReg]
    · rintro ⟨⟨i, j⟩, hp, rfl⟩
      simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      have hreg : OMA.S_oeis_a156703.IsReg (2 ^ i * 5 ^ j) := ⟨i, j, rfl⟩
      have hnth : Nat.nth OMA.S_oeis_a156703.IsReg (f (i, j)) = 2 ^ i * 5 ^ j :=
        Nat.nth_count hreg
      have hf_pos : 1 ≤ f (i, j) := by
        by_contra h0
        have hfz : f (i, j) = 0 := by omega
        rw [hfz, OMA.S_oeis_a156703.nth_isReg_zero] at hnth
        have hgt : 1 < 2 ^ i * 5 ^ j := by
          rcases (show i ≥ 1 ∨ j ≥ 1 by omega) with hi | hj
          · have h2 : 2 ≤ 2 ^ i := by
              calc 2 = 2 ^ 1 := by norm_num
                _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hi
            have h5 : 1 ≤ 5 ^ j := Nat.one_le_pow j 5 (by omega)
            nlinarith
          · have h5 : 5 ≤ 5 ^ j := by
              calc 5 = 5 ^ 1 := by norm_num
                _ ≤ 5 ^ j := Nat.pow_le_pow_right (by omega) hj
            have h2 : 1 ≤ 2 ^ i := Nat.one_le_pow i 2 (by omega)
            nlinarith
        omega
      refine ⟨hf_pos, ?_⟩
      rw [OMA.S_oeis_a156703.digits_len_a_eq _ hf_pos, hnth]
      have hfac := OMA.S_oeis_a156703.isReg_factorization (i := i) (j := j)
      rw [hfac.1, hfac.2]
      exact hp.2
  have hinj : Set.InjOn f (T : Set (ℕ × ℕ)) := by
    rintro ⟨i1, j1⟩ _ ⟨i2, j2⟩ _ heq
    have h1 := Nat.nth_count (show OMA.S_oeis_a156703.IsReg (2 ^ i1 * 5 ^ j1) from ⟨i1, j1, rfl⟩)
    have h2 := Nat.nth_count (show OMA.S_oeis_a156703.IsReg (2 ^ i2 * 5 ^ j2) from ⟨i2, j2, rfl⟩)
    have hval : 2 ^ i1 * 5 ^ j1 = 2 ^ i2 * 5 ^ j2 := by
      dsimp only [f] at heq
      rw [← h1, ← h2, heq]
    have hf1 := OMA.S_oeis_a156703.isReg_factorization (i := i1) (j := j1)
    have hf2 := OMA.S_oeis_a156703.isReg_factorization (i := i2) (j := j2)
    have hi : i1 = i2 := by
      have := congrArg (fun m => m.factorization 2) hval
      rw [hf1.1, hf2.1] at this; exact this
    have hj : j1 = j2 := by
      have := congrArg (fun m => m.factorization 5) hval
      rw [hf1.2, hf2.2] at this; exact this
    exact Prod.ext hi hj
  rw [hset, Set.ncard_image_of_injOn hinj, Set.ncard_coe_finset, hT_card]
