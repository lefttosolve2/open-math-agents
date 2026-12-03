import OMAStatements.S_arxiv_2210_12821

namespace OMAAux2210

theorem L3 {K : Type} [Field K] (β : K) (h3 : (3 : K) ≠ 0) :
    1 + 4 * β ^ 3 = 0 →
      {t : K | t ^ 3 - 3 * β * t ^ 2 - 1 = 0} = {-β, 2 * β} ∧ -β ≠ 2 * β := by
  intro hb
  constructor
  · ext t
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    have fact : t ^ 3 - 3 * β * t ^ 2 - 1 = (t + β) * (t - 2 * β) ^ 2 := by
      linear_combination (-1 : K) * hb
    rw [fact]
    constructor
    · intro h
      rcases mul_eq_zero.1 h with h | h
      · left; linear_combination h
      · right; have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h; linear_combination this
    · rintro (h | h)
      · rw [h]; ring
      · rw [h]; ring
  · intro h
    have hβ : β ≠ 0 := by intro h0; rw [h0] at hb; norm_num at hb
    have : 3 * β = 0 := by linear_combination -h
    rcases mul_eq_zero.1 this with h' | h'
    · exact h3 h'
    · exact hβ h'

theorem twoRoots {K : Type} [Field K] (β : K) (h3 : (3 : K) ≠ 0)
    (h : {t : K | t ^ 3 - 3 * β * t ^ 2 - 1 = 0}.ncard = 2) : 1 + 4 * β ^ 3 = 0 := by
  obtain ⟨t1, t2, hne, hset⟩ := Set.ncard_eq_two.1 h
  have m1 : t1 ^ 3 - 3 * β * t1 ^ 2 - 1 = 0 := by
    have : t1 ∈ ({t1, t2} : Set K) := by simp
    rw [← hset] at this; exact this
  have m2 : t2 ^ 3 - 3 * β * t2 ^ 2 - 1 = 0 := by
    have : t2 ∈ ({t1, t2} : Set K) := by simp
    rw [← hset] at this; exact this
  set Q := t1 ^ 2 + t1 * t2 + t2 ^ 2 - 3 * β * (t1 + t2) with hQ
  have hQ0 : Q = 0 := by
    have : (t1 - t2) * Q = 0 := by rw [hQ]; linear_combination m1 - m2
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd (sub_eq_zero.1 h') hne
    · exact h'
  set t3 := 3 * β - t1 - t2 with ht3
  have ident : ∀ t : K, t ^ 3 - 3 * β * t ^ 2 - 1 =
      (t - t1) * (t - t2) * (t - t3) + Q * t + (t1 * t2 * t3 - 1) := by
    intro t; rw [ht3, hQ]; ring
  have he3 : t1 * t2 * t3 - 1 = 0 := by
    have := ident t1
    rw [m1, hQ0] at this
    linear_combination -this
  have m3 : t3 ^ 3 - 3 * β * t3 ^ 2 - 1 = 0 := by
    rw [ident t3, hQ0, he3]; ring
  have : t3 ∈ ({t1, t2} : Set K) := by rw [← hset]; exact m3
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
  -- a double root at t1 or t2
  have dbl : ∀ u : K, u ^ 3 - 3 * β * u ^ 2 - 1 = 0 → 3 * u * (u - 2 * β) = 0 →
      1 + 4 * β ^ 3 = 0 := by
    intro u hu hd
    rcases mul_eq_zero.1 hd with h' | h'
    · rcases mul_eq_zero.1 h' with h'' | h''
      · exact absurd h'' h3
      · rw [h''] at hu; norm_num at hu
    · have : u = 2 * β := by linear_combination h'
      rw [this] at hu
      linear_combination -hu
  rcases this with h | h
  · apply dbl t1 m1
    have e : t2 = 3 * β - 2 * t1 := by rw [ht3] at h; linear_combination -h
    rw [hQ, e] at hQ0
    linear_combination hQ0
  · apply dbl t2 m2
    have e : t1 = 3 * β - 2 * t2 := by rw [ht3] at h; linear_combination -h
    rw [hQ, e] at hQ0
    linear_combination hQ0

end OMAAux2210

open OMAAux2210 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2210_12821.main := by
  have three : ∀ (K : Type) [Field K] [Fintype K], (2 : K) ≠ 0 →
      Fintype.card K % 3 ≠ 0 → (3 : K) ≠ 0 := by
    intro K _ _ h2 hm h
    have hq0 : ((Fintype.card K : ℕ) : K) = 0 := FiniteField.cast_card_eq_zero K
    have e : Fintype.card K = 3 * (Fintype.card K / 3) + Fintype.card K % 3 := by omega
    rw [e] at hq0
    push_cast at hq0
    rw [h, zero_mul, zero_add] at hq0
    have hr : Fintype.card K % 3 = 1 ∨ Fintype.card K % 3 = 2 := by omega
    rcases hr with hr | hr
    · rw [hr] at hq0; simp at hq0
    · rw [hr] at hq0
      exact h2 (by exact_mod_cast hq0)
  refine ⟨?_, ?_, fun K _ h3 β hb => L3 β h3 hb⟩
  · intro K _ _ h2 hm
    classical
    have h3 := three K h2 (by omega)
    -- cubing is injective
    have hinj : Function.Injective (fun x : K => x ^ 3) := by
      intro x y hxy
      simp only at hxy
      by_cases hy : y = 0
      · rw [hy] at hxy ⊢; simpa using hxy
      · have hx : x ≠ 0 := by intro hx; rw [hx] at hxy; exact hy (by simpa using hxy.symm)
        let u : Kˣ := Units.mk0 (x / y) (div_ne_zero hx hy)
        have hu3 : u ^ 3 = 1 := by
          ext; simp [u, div_pow, hxy, hy]
        have hd1 : orderOf u ∣ 3 := orderOf_dvd_of_pow_eq_one hu3
        have hd2 : orderOf u ∣ Fintype.card K - 1 := by
          have := orderOf_dvd_card (x := u); rwa [Fintype.card_units] at this
        have hd : orderOf u ∣ Nat.gcd 3 (Fintype.card K - 1) := Nat.dvd_gcd hd1 hd2
        have hg : Nat.gcd 3 (Fintype.card K - 1) = 1 := by
          have : (Fintype.card K - 1) % 3 = 1 := by omega
          rw [Nat.gcd_rec, this]; rfl
        rw [hg, Nat.dvd_one, orderOf_eq_one_iff] at hd
        have := congrArg Units.val hd
        simp only [u, Units.val_mk0, Units.val_one] at this
        rw [div_eq_one_iff_eq hy] at this
        exact this
    have hsurj : Function.Surjective (fun x : K => x ^ 3) := Finite.surjective_of_injective hinj
    obtain ⟨β0, hβ0⟩ := hsurj (-1 / 4)
    have h4 : (4 : K) ≠ 0 := by
      have : (4 : K) = 2 * 2 := by norm_num
      rw [this]; exact mul_ne_zero h2 h2
    have hb0 : 1 + 4 * β0 ^ 3 = 0 := by
      simp only at hβ0; rw [hβ0]; field_simp; ring
    have hset : {β : K | {t : K | t ^ 3 - 3 * β * t ^ 2 - 1 = 0}.ncard = 2} = {β0} := by
      ext β
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · intro h
        have hb := twoRoots β h3 h
        apply hinj
        simp only
        have : β ^ 3 = -1 / 4 := by field_simp; linear_combination hb
        rw [this, ← hβ0]
      · intro hβ
        rw [hβ]
        obtain ⟨hs, hne⟩ := L3 β0 h3 hb0
        rw [hs, Set.ncard_pair hne]
    rw [hset, Set.ncard_singleton]
  · intro K _ _ h2 hm hc
    have h3 := three K h2 (by omega)
    have : {β : K | {t : K | t ^ 3 - 3 * β * t ^ 2 - 1 = 0}.ncard = 2} = ∅ := by
      ext β
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      have hb := twoRoots β h3 h
      exact hc ⟨-2 * β, by linear_combination (-2 : K) * hb⟩
    rw [this, Set.ncard_empty]
