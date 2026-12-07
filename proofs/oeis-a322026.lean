import OMAStatements.S_oeis_a322026
import Mathlib

namespace OMA.S_oeis_a322026.Proof
open OMA.S_oeis_a322026 ArithmeticFunction
open scoped ArithmeticFunction.Moebius

private lemma a_eq_of_key {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (h : key i = key j) : a i = a j := by
  have aux : ∀ n m, 1 ≤ m → m ≤ n → key m = key n → a m = a n := fun n => by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro m hm hmn hk
      rcases eq_or_lt_of_le hmn with rfl | hlt; · rfl
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      set prev := (Finset.Icc 1 k).filter (key · = key (k + 1))
      have hm_mem : m ∈ prev := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm, by omega⟩, hk⟩
      have hne : prev.Nonempty := ⟨m, hm_mem⟩
      set j₀ := prev.min' hne
      have hj₀ := Finset.mem_filter.mp (Finset.min'_mem prev hne)
      have ha : a (k + 1) = a j₀ := by rw [a]; simp [prev, hne, j₀]
      rw [ha]; exact (ih m hlt j₀ (Finset.mem_Icc.mp hj₀.1).1 (Finset.min'_le prev m hm_mem) (hj₀.2.trans hk.symm)).symm
  rcases le_total i j with hij | hji
  · exact aux j i hi hij h
  · exact (aux i j hj hji h.symm).symm

private abbrev smooth (n : ℕ) : ℕ := 2 ^ padicValNat 2 n * 3 ^ padicValNat 3 n

private lemma smooth_pos (n : ℕ) : 1 ≤ smooth n := Nat.one_le_iff_ne_zero.mpr (by positivity)

private lemma smooth_dvd (n : ℕ) : smooth n ∣ n :=
  ((by decide : Nat.Coprime 2 3).pow _ _).mul_dvd_of_dvd_of_dvd pow_padicValNat_dvd pow_padicValNat_dvd

private lemma key_smooth (n : ℕ) : key (smooth n) = key n := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  unfold key; ext
  · dsimp only; rw [padicValNat.mul (by positivity) (by positivity), padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd (show ¬ 2 ∣ 3 ^ padicValNat 3 n from fun h => by have := Nat.prime_two.dvd_of_dvd_pow h; omega), add_zero]
  · dsimp only; rw [padicValNat.mul (by positivity) (by positivity), padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd (show ¬ 3 ∣ 2 ^ padicValNat 2 n from fun h => by have := Nat.prime_three.dvd_of_dvd_pow h; omega), zero_add]

private lemma coprime_six_rough {n : ℕ} (hn : n ≠ 0) : Nat.Coprime (n / smooth n) 6 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hmul : smooth n * (n / smooth n) = n := Nat.mul_div_cancel' (smooth_dvd n)
  have hne : n / smooth n ≠ 0 := fun h0 => hn (by rw [h0, mul_zero] at hmul; exact hmul.symm)
  have hnot2 : ¬ 2 ∣ n / smooth n := fun h2 => by
    have hv := congrArg (padicValNat 2) hmul
    rw [padicValNat.mul (Nat.pos_iff_ne_zero.mp (smooth_pos n)) hne] at hv
    have hs := congrArg Prod.fst (key_smooth n); dsimp [key] at hs
    have := one_le_padicValNat_of_dvd hne h2; omega
  have hnot3 : ¬ 3 ∣ n / smooth n := fun h3 => by
    have hv := congrArg (padicValNat 3) hmul
    rw [padicValNat.mul (Nat.pos_iff_ne_zero.mp (smooth_pos n)) hne] at hv
    have hs := congrArg Prod.snd (key_smooth n); dsimp [key] at hs
    have := one_le_padicValNat_of_dvd hne h3; omega
  exact (Nat.prime_two.coprime_iff_not_dvd.mpr hnot2).symm.mul_right (Nat.prime_three.coprime_iff_not_dvd.mpr hnot3).symm

private lemma key_mul_cop6 {m r : ℕ} (hm : m ≠ 0) (hr : Nat.Coprime r 6) : key (m * r) = key m := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hr0 : r ≠ 0 := fun h0 => by subst h0; simp at hr
  have hnot2 : ¬ 2 ∣ r := fun h2 => by have := Nat.dvd_gcd h2 (by decide : 2 ∣ 6); rw [hr.gcd_eq_one] at this; omega
  have hnot3 : ¬ 3 ∣ r := fun h3 => by have := Nat.dvd_gcd h3 (by decide : 3 ∣ 6); rw [hr.gcd_eq_one] at this; omega
  unfold key; ext
  · dsimp only; rw [padicValNat.mul hm hr0, padicValNat.eq_zero_of_not_dvd hnot2, add_zero]
  · dsimp only; rw [padicValNat.mul hm hr0, padicValNat.eq_zero_of_not_dvd hnot3, add_zero]

private lemma a_mul_cop6 {m r : ℕ} (hm : 1 ≤ m) (hr : Nat.Coprime r 6) : a (m * r) = a m :=
  a_eq_of_key (Nat.mul_pos hm (Nat.pos_of_ne_zero fun h => by subst h; simp at hr)) hm (key_mul_cop6 (by omega) hr)

private lemma div_split {n : ℕ} (hn : 1 ≤ n) : n.divisors = insert n n.properDivisors := by
  ext d; simp only [Finset.mem_insert, Nat.mem_divisors, Nat.mem_properDivisors]
  exact ⟨fun ⟨hd, _⟩ => (eq_or_lt_of_le (Nat.le_of_dvd (by omega) hd)).imp id fun h => ⟨hd, h⟩,
    fun h => h.elim (fun h => h ▸ ⟨dvd_rfl, by omega⟩) fun ⟨hd, _⟩ => ⟨hd, by omega⟩⟩

private lemma sum_a_dinv (n : ℕ) (hn : 1 ≤ n) :
    (∑ d ∈ n.divisors, (a (n / d) : ℤ) * dirichletInv d) = if n = 1 then 1 else 0 := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · simp [a, dirichletInv]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    rw [if_neg (by omega), div_split (by omega), Finset.sum_insert (by simp [Nat.mem_properDivisors]),
      Nat.div_self (by omega), show a 1 = 1 by simp [a], Nat.cast_one, one_mul, dirichletInv,
      Finset.sum_attach (k + 2).properDivisors (fun d => (a ((k + 2) / d) : ℤ) * dirichletInv d)]
    ring

private def hFunc (n : ℕ) : ℤ := if n = 0 then 0 else dirichletInv (smooth n) * μ (n / smooth n)

private lemma cop_smooth {x y : ℕ} (h : Nat.Coprime x 6) : Nat.Coprime x (smooth y) :=
  ((h.coprime_dvd_right (by decide : 2 ∣ 6)).pow_right _).mul_right ((h.coprime_dvd_right (by decide : 3 ∣ 6)).pow_right _)

private lemma sum_a_hFunc (n : ℕ) (hn : 1 ≤ n) :
    (∑ d ∈ n.divisors, (a (n / d) : ℤ) * hFunc d) = if n = 1 then 1 else 0 := by
  have hn0 : n ≠ 0 := by omega
  set m := smooth n; set r := n / smooth n
  have hm_pos : 1 ≤ m := smooth_pos n
  have hmr : m * r = n := Nat.mul_div_cancel' (smooth_dvd n)
  have hr6 : Nat.Coprime r 6 := coprime_six_rough hn0
  have hcop : Nat.Coprime m r := (cop_smooth hr6).symm
  have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero fun h0 => hn0 (by rw [h0, mul_zero] at hmr; exact hmr.symm)
  have hbij : (m * r).divisors = (m.divisors ×ˢ r.divisors).image fun p => p.1 * p.2 := by
    ext d; simp only [Finset.mem_image, Finset.mem_product, Nat.mem_divisors]
    refine ⟨fun ⟨hd, _⟩ => ⟨(Nat.gcd d m, Nat.gcd d r), ⟨⟨Nat.gcd_dvd_right _ _, by omega⟩, ⟨Nat.gcd_dvd_right _ _, by omega⟩⟩, ?_⟩,
      fun ⟨⟨x, y⟩, ⟨⟨hx, _⟩, ⟨hy, _⟩⟩, h⟩ => h ▸ ⟨mul_dvd_mul hx hy, by positivity⟩⟩
    rw [← hcop.gcd_mul d, Nat.gcd_eq_left hd]
  have hinj : ∀ p₁ ∈ m.divisors ×ˢ r.divisors, ∀ p₂ ∈ m.divisors ×ˢ r.divisors, p₁.1 * p₁.2 = p₂.1 * p₂.2 → p₁ = p₂ := by
    rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ heq
    simp only [Finset.mem_product, Nat.mem_divisors] at h₁ h₂
    have hx : x₁ = x₂ := Nat.dvd_antisymm
      (((hcop.coprime_dvd_left h₁.1.1).coprime_dvd_right h₂.2.1).dvd_of_dvd_mul_right ⟨y₁, by linarith⟩)
      (((hcop.coprime_dvd_left h₂.1.1).coprime_dvd_right h₁.2.1).dvd_of_dvd_mul_right ⟨y₂, by linarith⟩)
    exact Prod.ext hx (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_dvd_of_pos h₁.1.1 hm_pos) (hx ▸ heq))
  rw [← hmr, hbij, Finset.sum_image hinj, Finset.sum_product]
  have hsum : (∑ x ∈ m.divisors, ∑ y ∈ r.divisors, (a (m * r / (x * y)) : ℤ) * hFunc (x * y)) =
      (∑ x ∈ m.divisors, (a (m / x) : ℤ) * dirichletInv x) * ∑ y ∈ r.divisors, (μ y : ℤ) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun d₁ hd₁ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d₂ hd₂ => ?_
    have hd₁_dvd := (Nat.mem_divisors.mp hd₁).1; have hd₂_dvd := (Nat.mem_divisors.mp hd₂).1
    have hd₁_pos := Nat.pos_of_dvd_of_pos hd₁_dvd hm_pos; have hd₂_pos := Nat.pos_of_dvd_of_pos hd₂_dvd hr_pos
    have hd₁_sm : d₁ = smooth d₁ := by
      have hc := cop_smooth (y := n) (coprime_six_rough (by omega : d₁ ≠ 0))
      have h1 : d₁ / smooth d₁ = 1 := Nat.eq_one_of_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (dvd_trans (Nat.div_dvd_of_dvd (smooth_dvd d₁)) hd₁_dvd))
      have := Nat.mul_div_cancel' (smooth_dvd d₁); rw [h1, mul_one] at this; exact this.symm
    have hsm_d : smooth (d₁ * d₂) = d₁ := by
      have hk := key_mul_cop6 (by omega : d₁ ≠ 0) (hr6.coprime_dvd_left hd₂_dvd)
      have h1 := congrArg Prod.fst hk; have h2 := congrArg Prod.snd hk; dsimp [key] at h1 h2
      unfold smooth; rw [h1, h2]; exact hd₁_sm.symm
    have hquot : m * r / (d₁ * d₂) = (m / d₁) * (r / d₂) := by
      conv_lhs => rw [← Nat.mul_div_cancel' hd₁_dvd, ← Nat.mul_div_cancel' hd₂_dvd]
      rw [show d₁ * (m / d₁) * (d₂ * (r / d₂)) = (d₁ * d₂) * ((m / d₁) * (r / d₂)) by ring,
        Nat.mul_div_cancel_left _ (Nat.mul_pos hd₁_pos hd₂_pos)]
    have ha_eq : a (m * r / (d₁ * d₂)) = a (m / d₁) := by
      rw [hquot]; exact a_mul_cop6 (Nat.div_pos (Nat.le_of_dvd hm_pos hd₁_dvd) hd₁_pos) (hr6.coprime_dvd_left (Nat.div_dvd_of_dvd hd₂_dvd))
    have hh_eq : hFunc (d₁ * d₂) = dirichletInv d₁ * μ d₂ := by
      unfold hFunc; rw [if_neg (by positivity), hsm_d, Nat.mul_div_cancel_left _ hd₁_pos]
    rw [ha_eq, hh_eq]; ring
  rw [hsum, sum_a_dinv m hm_pos, show (∑ y ∈ r.divisors, (μ y : ℤ)) = if r = 1 then 1 else 0 by
    rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, ArithmeticFunction.one_apply]]
  by_cases hm1 : m = 1
  · by_cases hr1 : r = 1 <;> simp [hm1, hr1]
  · simp [hm1, show m * r ≠ 1 from fun h => hm1 (Nat.eq_one_of_mul_eq_one_right h)]

private lemma dirichletInv_eq_hFunc : ∀ n : ℕ, 1 ≤ n → dirichletInv n = hFunc n := fun n => by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    have hdiff : ∑ d ∈ n.divisors, (a (n / d) : ℤ) * (dirichletInv d - hFunc d) = 0 := by
      have : ∑ d ∈ n.divisors, (a (n / d) : ℤ) * (dirichletInv d - hFunc d) =
          (∑ d ∈ n.divisors, (a (n / d) : ℤ) * dirichletInv d) - ∑ d ∈ n.divisors, (a (n / d) : ℤ) * hFunc d := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [this, sum_a_dinv n hn, sum_a_hFunc n hn, sub_self]
    rw [div_split hn, Finset.sum_insert (by simp [Nat.mem_properDivisors]), Nat.div_self (by omega), show a 1 = 1 by simp [a],
      Finset.sum_eq_zero fun d hd => by
        rw [ih d (Nat.mem_properDivisors.mp hd).2 (Nat.pos_of_dvd_of_pos (Nat.mem_properDivisors.mp hd).1 (by omega)), sub_self, mul_zero],
      add_zero, Nat.cast_one, one_mul] at hdiff
    linarith

theorem main_proof : type_of% @OMA.S_oeis_a322026.main := fun n hn => by
  unfold a323884
  have hcop : Nat.Coprime 25 6 := by decide
  have hd0 : dirichletInv (25 * n) = 0 := by
    rw [dirichletInv_eq_hFunc (25 * n) (by omega)]; unfold hFunc; rw [if_neg (by omega)]
    have hk := key_mul_cop6 (by omega : n ≠ 0) hcop
    rw [mul_comm] at hk
    have hsm : smooth (25 * n) = smooth n := by
      have h1 := congrArg Prod.fst hk; have h2 := congrArg Prod.snd hk; dsimp [key] at h1 h2; unfold smooth; rw [h1, h2]
    rw [hsm, Nat.mul_div_assoc 25 (smooth_dvd n),
      moebius_eq_zero_of_not_squarefree fun hsq => (by decide : ¬ IsUnit (5 : ℕ)) (hsq 5 ⟨n / smooth n, by ring⟩), mul_zero]
  rw [hd0, add_zero, mul_comm, a_mul_cop6 hn hcop]

end OMA.S_oeis_a322026.Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a322026.main := OMA.S_oeis_a322026.Proof.main_proof
