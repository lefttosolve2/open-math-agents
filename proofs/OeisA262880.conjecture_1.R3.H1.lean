import OMAReductions.R_OeisA262880_conjecture_1_R3

-- Step OeisA262880.conjecture_1.R3.H1: hypothesis H1 of reduction OeisA262880.conjecture_1.R3

/-! see research11 note -/

namespace OMA.A262880H1

open Finset Pointwise

lemma pairs1_b (bc : ℕ × ℕ) (h : bc ∈ OeisA262880.pairs1) : 1 ≤ bc.1 ∧ bc.1 ≤ 4 := by
  simp only [OeisA262880.pairs1, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst h <;> simp

/-- 2-adic square roots of numbers ≡ 1 mod 8. -/
lemma two_adic (a : ℤ) (ha : (8:ℤ) ∣ a - 1) :
    ∀ k : ℕ, ∃ u : ℤ, ¬ (2:ℤ) ∣ u ∧ (2:ℤ) ^ (k + 3) ∣ u ^ 2 - a := by
  intro k
  induction k with
  | zero => exact ⟨1, by decide, by
      have : (1:ℤ)^2 - a = -(a - 1) := by ring
      rw [this, dvd_neg]; simpa using ha⟩
  | succ k ih =>
    obtain ⟨u, hu, t, ht⟩ := ih
    rcases Int.even_or_odd t with ⟨m, hm⟩ | ⟨m, hm⟩
    · refine ⟨u, hu, m, ?_⟩
      rw [ht, hm]; ring
    · obtain ⟨w, hw⟩ := Int.not_even_iff_odd.mp (by
        rw [even_iff_two_dvd]; exact hu)
      refine ⟨u + 2 ^ (k + 2), ?_, ?_⟩
      · intro h
        apply hu
        have h2 : (2:ℤ) ∣ 2 ^ (k + 2) := dvd_pow_self 2 (by omega)
        have := dvd_sub h h2
        simpa using this
      · refine ⟨m + w + 1 + 2 ^ k, ?_⟩
        have e : (u + 2 ^ (k + 2)) ^ 2 - a = (u ^ 2 - a) + 2 * u * 2 ^ (k + 2)
            + 2 ^ (k + 2) * 2 ^ (k + 2) := by ring
        rw [e, ht, hm, hw]
        ring

/-- Hensel lifting for square roots modulo odd prime powers. -/
lemma odd_hensel (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (a v : ℤ) (hv : ¬ (q:ℤ) ∣ v)
    (hva : (q:ℤ) ∣ v ^ 2 - a) :
    ∀ k : ℕ, ∃ u : ℤ, ¬ (q:ℤ) ∣ u ∧ (q:ℤ) ^ (k + 1) ∣ u ^ 2 - a := by
  have hqp : Prime (q:ℤ) := Nat.prime_iff_prime_int.mp hq
  intro k
  induction k with
  | zero => exact ⟨v, hv, by simpa using hva⟩
  | succ k ih =>
    obtain ⟨u, hu, t, ht⟩ := ih
    have h2u : ¬ (q:ℤ) ∣ 2 * u := by
      intro h
      rcases hqp.dvd_or_dvd h with h | h
      · have : (q:ℤ).natAbs ∣ (2:ℤ).natAbs := Int.natAbs_dvd_natAbs.mpr h
        simp at this
        have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp this
        exact hq2 this
      · exact hu h
    have hcop : IsCoprime (2 * u) (q:ℤ) := ((Prime.coprime_iff_not_dvd hqp).mpr h2u).symm
    obtain ⟨α, β, hαβ⟩ := hcop
    refine ⟨u + (-t * α) * (q:ℤ) ^ (k + 1), ?_, ?_⟩
    · intro h
      apply hu
      have h2 : (q:ℤ) ∣ (-t * α) * (q:ℤ) ^ (k + 1) :=
        Dvd.dvd.mul_left (dvd_pow_self _ (by omega)) _
      have := dvd_sub h h2
      simpa using this
    · refine ⟨t * β + t ^ 2 * α ^ 2 * (q:ℤ) ^ k, ?_⟩
      have e : (u + (-t * α) * (q:ℤ) ^ (k + 1)) ^ 2 - a
          = (u ^ 2 - a) - t * (α * (2 * u)) * (q:ℤ) ^ (k + 1)
            + t ^ 2 * α ^ 2 * (q:ℤ) ^ (k + 1) * (q:ℤ) ^ (k + 1) := by ring
      rw [e, ht]
      have : α * (2 * u) = 1 - β * q := by linarith
      rw [this]
      ring

/-- Fibres of x ↦ x^n in a field have at most n elements. -/
lemma fibre_le {q : ℕ} [Fact q.Prime] (n : ℕ) (hn : 0 < n) (s : Finset (ZMod q)) (b : ZMod q) :
    #{x ∈ s | x ^ n = b} ≤ n := by
  classical
  calc #{x ∈ s | x ^ n = b} ≤ (Polynomial.nthRoots n b).toFinset.card := by
        apply Finset.card_le_card
        intro x hx
        simp only [Finset.mem_filter] at hx
        simp [Multiset.mem_toFinset, Polynomial.mem_nthRoots hn, hx.2]
    _ ≤ Multiset.card (Polynomial.nthRoots n b) := Multiset.toFinset_card_le _
    _ ≤ n := Polynomial.card_nthRoots n b

lemma card_nonzero (q : ℕ) [Fact q.Prime] :
    #({x | x ≠ 0} : Finset (ZMod q)) = q - 1 := by
  classical
  have : ({x | x ≠ 0} : Finset (ZMod q)) = univ.erase 0 := by ext; simp
  rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]

lemma main_zmod (q : ℕ) [hf : Fact q.Prime] (hq : 7 ≤ q) (B : ZMod q) (hB : B ≠ 0)
    (a : ZMod q) : ∃ s x y : ZMod q, s ≠ 0 ∧ a = s ^ 2 + 8 * x ^ 3 + 8 * B * y ^ 3 := by
  classical
  have h8 : (8 : ZMod q) ≠ 0 := by
    intro h
    have : ((8:ℕ) : ZMod q) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have : q ∣ 2 ^ 3 := by simpa using this
    have := Nat.le_of_dvd (by norm_num) (hf.out.dvd_of_dvd_pow this)
    omega
  set N : Finset (ZMod q) := {x | x ≠ 0} with hN
  set S := N.image (fun x => x ^ 2) with hS
  set C' := N.image (fun x => x ^ 3) with hC'
  set C := insert (0 : ZMod q) C' with hC
  set A := C.image (fun c => 8 * c) with hA
  set Bs := C.image (fun c => 8 * B * c) with hBs
  have hNc := card_nonzero q
  have hSc : q - 1 ≤ 2 * #S := by
    rw [← hNc]
    exact Finset.card_le_mul_card_image _ 2 (fun b _ => fibre_le 2 (by norm_num) _ b)
  have hC'c : q - 1 ≤ 3 * #C' := by
    rw [← hNc]
    exact Finset.card_le_mul_card_image _ 3 (fun b _ => fibre_le 3 (by norm_num) _ b)
  have h0 : (0 : ZMod q) ∉ C' := by
    simp [hC', hN]
  have hCc : #C = #C' + 1 := Finset.card_insert_of_notMem h0
  have hAc : #A = #C := Finset.card_image_of_injective _ (mul_right_injective₀ h8)
  have hBc : #Bs = #C :=
    Finset.card_image_of_injective _ (mul_right_injective₀ (mul_ne_zero h8 hB))
  have hSne : S.Nonempty := by
    exact ⟨1, Finset.mem_image.mpr ⟨1, by simp [hN], one_pow 2⟩⟩
  have hAne : A.Nonempty := by simp [hA, hC]
  have hBne : Bs.Nonempty := by simp [hBs, hC]
  have cd1 := ZMod.cauchy_davenport hf.out hAne hBne
  have cd2 := ZMod.cauchy_davenport hf.out hSne (hAne.add hBne)
  have hSpos : 1 ≤ #S := hSne.card_pos
  have hbig : q ≤ #(S + (A + Bs)) := by
    rw [hAc, hBc] at cd1
    omega
  have huniv : S + (A + Bs) = univ := by
    apply Finset.eq_univ_of_card
    have := Finset.card_le_univ (S + (A + Bs))
    rw [ZMod.card] at this ⊢
    omega
  have ha : a ∈ S + (A + Bs) := by rw [huniv]; exact Finset.mem_univ a
  obtain ⟨s2, hs2, t, ht, hst⟩ := Finset.mem_add.mp ha
  obtain ⟨t1, ht1, t2, ht2, ht12⟩ := Finset.mem_add.mp ht
  simp only [hS, hN, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hs2
  obtain ⟨s, hs0, rfl⟩ := hs2
  simp only [hA, Finset.mem_image] at ht1
  obtain ⟨c1, hc1, rfl⟩ := ht1
  simp only [hBs, Finset.mem_image] at ht2
  obtain ⟨c2, hc2, rfl⟩ := ht2
  have hcube : ∀ c ∈ C, ∃ x : ZMod q, x ^ 3 = c := by
    intro c hc
    simp only [hC, hC', hN, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and] at hc
    rcases hc with rfl | ⟨x, _, rfl⟩
    · exact ⟨0, by ring⟩
    · exact ⟨x, rfl⟩
  obtain ⟨x, rfl⟩ := hcube c1 hc1
  obtain ⟨y, rfl⟩ := hcube c2 hc2
  exact ⟨s, x, y, hs0, by rw [← hst, ← ht12]; ring⟩

lemma small3 : ∀ a : ZMod 3, ∃ s x : ZMod 3, s ≠ 0 ∧ a = s ^ 2 + 8 * x ^ 3 := by decide
lemma small5 : ∀ a : ZMod 5, ∃ s x : ZMod 5, s ≠ 0 ∧ a = s ^ 2 + 8 * x ^ 3 := by decide

lemma odd_zmod (q : ℕ) [hf : Fact q.Prime] (hq2 : q ≠ 2) (b : ℕ) (hb1 : 1 ≤ b) (hb4 : b ≤ 4)
    (a : ZMod q) :
    ∃ s x y : ZMod q, s ≠ 0 ∧ a = s ^ 2 + 8 * x ^ 3 + 8 * (b : ZMod q) * y ^ 3 := by
  have hq := hf.out
  have h2 := hq.two_le
  by_cases h7 : 7 ≤ q
  · apply main_zmod q h7
    intro h
    rw [ZMod.natCast_eq_zero_iff] at h
    have := Nat.le_of_dvd (by omega) h
    omega
  · have : q = 3 ∨ q = 5 := by
      interval_cases q <;> simp_all <;> norm_num at hq
    rcases this with rfl | rfl
    · obtain ⟨s, x, hs, h⟩ := small3 a
      exact ⟨s, x, 0, hs, by rw [h]; ring⟩
    · obtain ⟨s, x, hs, h⟩ := small5 a
      exact ⟨s, x, 0, hs, by rw [h]; ring⟩

theorem h1_proof : OMA.R_OeisA262880_conjecture_1_R3.H1 := by
  intro bc hbc n q hq k
  obtain ⟨hb1, hb4⟩ := pairs1_b bc hbc
  by_cases hq2 : q = 2
  · subst hq2
    obtain ⟨u, hu, hdiv⟩ := two_adic ((8 * n + 1 : ℕ) : ℤ) (by push_cast; simp) k
    refine ⟨u.natAbs, 0, 0, 0, ?_, ?_⟩
    · rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
      rw [← Int.natCast_dvd]; exact_mod_cast hu
    · rw [Nat.modEq_iff_dvd]
      have hk : (2:ℤ) ^ k ∣ (2:ℤ) ^ (k + 3) := pow_dvd_pow 2 (by omega)
      have := (hk.trans hdiv).neg_right
      push_cast at this ⊢
      rw [sq_abs]
      obtain ⟨c, hc⟩ := this
      exact ⟨c, by linear_combination hc⟩
  · have : Fact q.Prime := ⟨hq⟩
    obtain ⟨s, x, y, hs, hxy⟩ := odd_zmod q hq2 bc.1 hb1 hb4 ((8 * n + 1 : ℕ) : ZMod q)
    set a : ℤ := ((8 * n + 1 : ℕ) : ℤ) - 8 * ((x.val : ℤ) ^ 3 + bc.1 * (y.val : ℤ) ^ 3)
      with ha
    have hv : ¬ (q:ℤ) ∣ (s.val : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa using hs
    have hva : (q:ℤ) ∣ (s.val : ℤ) ^ 2 - a := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ha]
      push_cast
      simp only [ZMod.natCast_val, ZMod.cast_id', id]
      have hxy' : (8 * (n : ZMod q) + 1) = s ^ 2 + 8 * x ^ 3 + 8 * (bc.1 : ZMod q) * y ^ 3 := by
        exact_mod_cast hxy
      rw [hxy']
      ring
    obtain ⟨u, hu, hdiv⟩ := odd_hensel q hq hq2 a s.val hv hva k
    refine ⟨u.natAbs, x.val, y.val, 0, ?_, ?_⟩
    · rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hq]
      rw [← Int.natCast_dvd]; exact hu
    · rw [Nat.modEq_iff_dvd]
      have hk : (q:ℤ) ^ k ∣ (q:ℤ) ^ (k + 1) := pow_dvd_pow _ (by omega)
      have := (hk.trans hdiv).neg_right
      push_cast at this ⊢
      rw [sq_abs]
      rw [ha] at this
      push_cast at this
      obtain ⟨c, hc⟩ := this
      exact ⟨c, by linear_combination hc⟩

end OMA.A262880H1

theorem OMA.solution : OMA.R_OeisA262880_conjecture_1_R3.H1 := OMA.A262880H1.h1_proof
