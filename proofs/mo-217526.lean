import OMAStatements.S_mo_217526
namespace OMA.Sv
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

lemma sum_moeb (n : ℕ) : ∑ i ∈ n.divisors, (μ i : ℝ) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℝ => f n) (coe_moebius_mul_coe_zeta (R := ℝ))
  simp only [coe_mul_zeta_apply, one_apply] at h
  simpa using h

lemma moeb_sum (m l : ℕ) (hm : Squarefree m) (hl : l ∣ m) :
    ∑ d ∈ m.divisors.filter (l ∣ ·), (μ d : ℝ) = if l = m then (μ l : ℝ) else 0 := by
  have hm0 : m ≠ 0 := hm.ne_zero
  have hl0 : l ≠ 0 := by rintro rfl; simp at hl; exact hm0 hl
  obtain ⟨k, hk⟩ := hl
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk; exact hm0 hk
  have hcop : l.Coprime k := (Nat.squarefree_mul_iff.1 (hk ▸ hm)).1
  have himg : m.divisors.filter (l ∣ ·) = k.divisors.image (l * ·) := by
    ext d; simp only [mem_filter, Nat.mem_divisors, mem_image]
    constructor
    · rintro ⟨⟨hd, -⟩, e, rfl⟩
      refine ⟨e, ⟨?_, hk0⟩, rfl⟩
      rw [hk] at hd; exact Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_ne_zero hl0) hd
    · rintro ⟨e, ⟨he, -⟩, rfl⟩
      refine ⟨⟨?_, hm0⟩, dvd_mul_right _ _⟩
      rw [hk]; exact Nat.mul_dvd_mul_left l he
  rw [himg, sum_image (fun x _ y _ h => by simpa [hl0] using h)]
  have : ∀ e ∈ k.divisors, (μ (l * e) : ℝ) = μ l * μ e := by
    intro e he
    have hce : l.Coprime e := Nat.Coprime.coprime_dvd_right (Nat.dvd_of_mem_divisors he) hcop
    rw [isMultiplicative_moebius.map_mul_of_coprime hce]; push_cast; ring
  rw [sum_congr rfl this, ← mul_sum, sum_moeb]
  by_cases hlm : l = m
  · have : k = 1 := by
      rw [hlm] at hk
      have := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hm0) (hk.symm.trans (mul_one m).symm)
      exact this
    simp [this, hlm]
  · have : k ≠ 1 := by rintro rfl; simp at hk; exact hlm hk.symm
    simp [this, hlm]

section Sel
variable (s : BoundingSieve) (D : ℕ)

noncomputable def Gs : ℝ := ∑ l ∈ s.prodPrimes.divisors.filter (· ≤ D), s.selbergTerms l

noncomputable def ws (d : ℕ) : ℝ :=
  (μ d : ℝ) / s.nu d / Gs s D * ∑ m ∈ s.prodPrimes.divisors.filter (fun m => d ∣ m ∧ m ≤ D), s.selbergTerms m

lemma st_nonneg (l : ℕ) (hl : l ∈ s.prodPrimes.divisors) : 0 ≤ s.selbergTerms l :=
  (s.selbergTerms_pos (Nat.dvd_of_mem_divisors hl)).le

lemma Gs_pos (hD : 1 ≤ D) : 0 < Gs s D := by
  unfold Gs
  have h1 : 1 ∈ s.prodPrimes.divisors.filter (· ≤ D) := by
    simp [s.prodPrimes_ne_zero, hD]
  calc (0:ℝ) < s.selbergTerms 1 := by rw [s.selbergTerms_isMultiplicative.map_one]; norm_num
    _ ≤ _ := single_le_sum (fun l hl => st_nonneg s l (mem_filter.1 hl).1) h1

lemma ws_one (hD : 1 ≤ D) : ws s D 1 = 1 := by
  unfold ws
  have hG := Gs_pos s D hD
  have : s.prodPrimes.divisors.filter (fun m => 1 ∣ m ∧ m ≤ D) = s.prodPrimes.divisors.filter (· ≤ D) := by
    ext m; simp
  rw [this, ← Gs, s.nu_mult.map_one]
  simp only [moebius_apply_one, Int.cast_one, div_one]
  field_simp

lemma inner_moeb (l m : ℕ) (_hl : l ∈ s.prodPrimes.divisors) (hm : m ∈ s.prodPrimes.divisors) :
    ∑ d ∈ s.prodPrimes.divisors, (if l ∣ d ∧ d ∣ m then (μ d : ℝ) else 0) = if l = m then (μ l : ℝ) else 0 := by
  have hP := s.prodPrimes_ne_zero
  have hmP := Nat.dvd_of_mem_divisors hm
  have hmsq : Squarefree m := s.squarefree_of_dvd_prodPrimes hmP
  rw [← sum_filter]
  have : s.prodPrimes.divisors.filter (fun d => l ∣ d ∧ d ∣ m) = m.divisors.filter (l ∣ ·) := by
    ext d; simp only [mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨-, h1, h2⟩; exact ⟨⟨h2, hmsq.ne_zero⟩, h1⟩
    · rintro ⟨⟨h2, -⟩, h1⟩; exact ⟨⟨dvd_trans h2 hmP, hP⟩, h1, h2⟩
  rw [this]
  by_cases hlm : l ∣ m
  · exact moeb_sum m l hmsq hlm
  · have hne : l ≠ m := by rintro rfl; exact hlm dvd_rfl
    rw [if_neg hne]
    apply sum_eq_zero; intro d hd
    simp only [mem_filter, Nat.mem_divisors] at hd
    exact absurd (dvd_trans hd.2 hd.1.1) hlm

lemma ws_sum (_hD : 1 ≤ D) (l : ℕ) (hl : l ∈ s.prodPrimes.divisors) :
    ∑ d ∈ s.prodPrimes.divisors, (if l ∣ d then s.nu d * ws s D d else 0)
      = if l ≤ D then (μ l : ℝ) * s.selbergTerms l / Gs s D else 0 := by
  have step : ∀ d ∈ s.prodPrimes.divisors, (if l ∣ d then s.nu d * ws s D d else 0) =
      ∑ m ∈ s.prodPrimes.divisors, (if m ≤ D then s.selbergTerms m / Gs s D else 0) *
        (if l ∣ d ∧ d ∣ m then (μ d : ℝ) else 0) := by
    intro d hd
    have hnu := s.nu_ne_zero (Nat.dvd_of_mem_divisors hd)
    by_cases hld : l ∣ d
    · simp only [hld, true_and, if_true]
      unfold ws
      rw [Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro m _
      by_cases hdm : d ∣ m <;> by_cases hmD : m ≤ D <;> simp [hdm, hmD] <;> field_simp
    · simp [hld]
  rw [Finset.sum_congr rfl step, Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun m hm => by rw [inner_moeb s l m hl hm])]
  simp_rw [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]
  simp only [hl, if_true]
  split_ifs <;> ring

lemma mainSum_ws (hD : 1 ≤ D) : s.mainSum (BoundingSieve.lambdaSquared (ws s D)) = 1 / Gs s D := by
  rw [s.mainSum_lambdaSquared_eq_sum_mul_sum_sq]
  rw [Finset.sum_congr rfl (fun l hl => by rw [ws_sum s D hD l hl])]
  have hG := Gs_pos s D hD
  have key : ∀ l ∈ s.prodPrimes.divisors, (s.selbergTerms l)⁻¹ *
      (if l ≤ D then (μ l:ℝ) * s.selbergTerms l / Gs s D else 0)^2 =
      if l ≤ D then s.selbergTerms l / (Gs s D)^2 else 0 := by
    intro l hl
    split_ifs
    · have hsq := s.squarefree_of_mem_divisors_prodPrimes hl
      have hmu : (μ l : ℝ)^2 = 1 := by
        rw [← Int.cast_pow, moebius_sq_eq_one_of_squarefree hsq]; simp
      have hst := (s.selbergTerms_pos (Nat.dvd_of_mem_divisors hl)).ne'
      rw [div_pow, mul_pow, hmu]
      field_simp
    · simp
  rw [Finset.sum_congr rfl key, ← Finset.sum_filter, ← Finset.sum_div]
  change Gs s D / Gs s D ^ 2 = 1 / Gs s D
  field_simp

end Sel
end OMA.Sv

namespace OMA.Tr
open Finset
open scoped ArithmeticFunction.Moebius

def f (a n : ℕ) : ℕ := n * (n + a) * (n + 6)

def rho (a d : ℕ) : ℕ := ((range d).filter (fun r => d ∣ f a r)).card

lemma f_mod (a r m : ℕ) : f a (r % m) ≡ f a r [MOD m] := by
  have h : r % m ≡ r [MOD m] := Nat.mod_modEq r m
  unfold f
  exact (h.mul (h.add_right a)).mul (h.add_right 6)

lemma dvd_f_mod_iff (a r m : ℕ) : m ∣ f a (r % m) ↔ m ∣ f a r :=
  (f_mod a r m).dvd_iff dvd_rfl

lemma dvd_f_of_modEq (a r s m : ℕ) (h : r ≡ s [MOD m]) : m ∣ f a r ↔ m ∣ f a s := by
  have : f a r ≡ f a s [MOD m] := by unfold f; exact (h.mul (h.add_right a)).mul (h.add_right 6)
  exact this.dvd_iff dvd_rfl

lemma rho_mul (a m n : ℕ) (hm : 0 < m) (hn : 0 < n) (co : m.Coprime n) :
    rho a (m * n) = rho a m * rho a n := by
  unfold rho
  rw [← Finset.card_product]
  apply Finset.card_bij (fun r _ => (r % m, r % n))
  · intro r hr
    simp only [mem_filter, mem_range, mem_product] at hr ⊢
    refine ⟨⟨Nat.mod_lt _ hm, ?_⟩, Nat.mod_lt _ hn, ?_⟩
    · exact (dvd_f_mod_iff a r m).2 (dvd_trans (dvd_mul_right m n) hr.2)
    · exact (dvd_f_mod_iff a r n).2 (dvd_trans (dvd_mul_left n m) hr.2)
  · intro r1 h1 r2 h2 h
    simp only [mem_filter, mem_range, Prod.mk.injEq] at h1 h2 h
    have : r1 ≡ r2 [MOD m * n] := (Nat.modEq_and_modEq_iff_modEq_mul co).1 ⟨h.1, h.2⟩
    exact this.eq_of_lt_of_lt h1.1 h2.1
  · rintro ⟨x, y⟩ hxy
    simp only [mem_filter, mem_range, mem_product] at hxy
    obtain ⟨⟨hx, hfx⟩, hy, hfy⟩ := hxy
    set r := Nat.chineseRemainder co x y with hr
    have hr1 : (r:ℕ) ≡ x [MOD m] := r.2.1
    have hr2 : (r:ℕ) ≡ y [MOD n] := r.2.2
    refine ⟨r, ?_, ?_⟩
    · simp only [mem_filter, mem_range]
      refine ⟨Nat.chineseRemainder_lt_mul co x y hm.ne' hn.ne', ?_⟩
      exact Nat.Coprime.mul_dvd_of_dvd_of_dvd co ((dvd_f_of_modEq a _ _ m hr1).2 hfx)
        ((dvd_f_of_modEq a _ _ n hr2).2 hfy)
    · simp only [Prod.mk.injEq]
      exact ⟨by rw [hr1, Nat.mod_eq_of_lt hx], by rw [hr2, Nat.mod_eq_of_lt hy]⟩

lemma rho_prime (a p : ℕ) (ha : a = 2 ∨ a = 4) (hp : p.Prime) (h7 : 7 ≤ p) : rho a p = 3 := by
  unfold rho
  have ha4 : a ≤ 4 := by omega
  have : (range p).filter (fun r => p ∣ f a r) = {0, p - a, p - 6} := by
    ext r
    simp only [mem_filter, mem_range, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hr, hd⟩
      unfold f at hd
      rcases (Nat.Prime.dvd_mul hp).1 hd with hd | hd
      · rcases (Nat.Prime.dvd_mul hp).1 hd with hd | hd
        · left; exact Nat.eq_zero_of_dvd_of_lt hd hr
        · right; left
          obtain ⟨k, hk⟩ := hd
          rcases k with _ | _ | k
          · omega
          · omega
          · exfalso; have : p * (k+1+1) ≥ 2*p := by nlinarith
            omega
      · right; right
        obtain ⟨k, hk⟩ := hd
        rcases k with _ | _ | k
        · omega
        · omega
        · exfalso; have : p * (k+1+1) ≥ 2*p := by nlinarith
          omega
    · rintro (rfl | rfl | rfl)
      · exact ⟨by omega, by simp [f]⟩
      · refine ⟨by omega, ?_⟩
        unfold f
        exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (by rw [Nat.sub_add_cancel (by omega)]) _) _
      · refine ⟨by omega, ?_⟩
        unfold f
        exact Dvd.dvd.mul_left (by rw [Nat.sub_add_cancel (by omega)]) _
  rw [this]
  rw [Finset.card_insert_of_notMem, Finset.card_pair]
  · omega
  · simp only [mem_insert, mem_singleton]; omega

def Ps (Y : ℕ) : Finset ℕ := (Icc 7 Y).filter Nat.Prime
def PP (Y : ℕ) : ℕ := ∏ p ∈ Ps Y, p

lemma PP_sqf (Y : ℕ) : Squarefree (PP Y) := by
  unfold PP
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    have hp' := (mem_filter.1 hp).2
    have hq' := (mem_filter.1 hq).2
    exact Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes hp' hq').2 hpq)
  · intro p hp
    exact (mem_filter.1 hp).2.squarefree

lemma mem_Ps_of_dvd (Y p : ℕ) (hp : p.Prime) (h : p ∣ PP Y) : p ∈ Ps Y := by
  unfold PP at h
  obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 h
  have hq' := (mem_filter.1 hq).2
  rwa [(Nat.prime_dvd_prime_iff_eq hp hq').1 hpq]

lemma ge7_of_dvd (Y p : ℕ) (hp : p.Prime) (h : p ∣ PP Y) : 7 ≤ p :=
  (mem_Icc.1 (mem_filter.1 (mem_Ps_of_dvd Y p hp h)).1).1

lemma rho_one (a : ℕ) : rho a 1 = 1 := by
  simp [rho]

lemma rho_le (a d : ℕ) : rho a d ≤ d := by
  unfold rho
  exact (card_filter_le _ _).trans (by simp)

noncomputable def nuF (a : ℕ) : ArithmeticFunction ℝ := ⟨fun d => (rho a d : ℝ) / d, by simp⟩

lemma nuF_apply (a d : ℕ) : nuF a d = (rho a d : ℝ) / d := rfl

lemma nuF_mult (a : ℕ) : (nuF a).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [nuF_apply, rho_one], fun {m n} hm hn co => ?_⟩
  simp only [nuF_apply]
  rw [rho_mul a m n (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn) co]
  push_cast
  field_simp

lemma nuF_prime (a p : ℕ) (ha : a = 2 ∨ a = 4) (hp : p.Prime) (h7 : 7 ≤ p) : nuF a p = 3 / p := by
  rw [nuF_apply, rho_prime a p ha hp h7]; norm_num

noncomputable def sv (a X Y : ℕ) (ha : a = 2 ∨ a = 4) : BoundingSieve where
  support := (Icc X (2*X)).image (f a)
  prodPrimes := PP Y
  prodPrimes_squarefree := PP_sqf Y
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := X + 1
  nu := nuF a
  nu_mult := nuF_mult a
  nu_pos_of_prime := fun p hp hpd => by
    rw [nuF_prime a p ha hp (ge7_of_dvd Y p hp hpd)]
    have : (0:ℝ) < p := by exact_mod_cast hp.pos
    positivity
  nu_lt_one_of_prime := fun p hp hpd => by
    rw [nuF_prime a p ha hp (ge7_of_dvd Y p hp hpd)]
    have : (7:ℝ) ≤ p := by exact_mod_cast ge7_of_dvd Y p hp hpd
    rw [div_lt_one (by linarith)]; linarith

lemma f_strictMono (a : ℕ) : StrictMono (f a) := by
  intro x y h
  unfold f
  have h1 : x + a < y + a := by omega
  have h2 : x + 6 < y + 6 := by omega
  exact Nat.mul_lt_mul'' (Nat.mul_lt_mul'' h h1) h2

lemma block_sum (g : ℕ → ℕ) (d : ℕ) (hg : Function.Periodic g d) (Z : ℕ) :
    ∑ n ∈ Ico Z (Z+d), g n = ∑ n ∈ range d, g n := by
  induction Z with
  | zero => rw [zero_add, Finset.range_eq_Ico]
  | succ Z ih =>
    rw [← ih]
    have h1 := Finset.sum_eq_sum_Ico_succ_bot (show Z < Z + d + 1 by omega) g
    have h2 := Finset.sum_Ico_succ_top (show Z ≤ Z + d by omega) g
    have h3 : g (Z + d) = g Z := hg Z
    rw [show Z + 1 + d = Z + d + 1 by omega]
    omega

lemma block_mul (g : ℕ → ℕ) (d : ℕ) (hg : Function.Periodic g d) (Z k : ℕ) :
    ∑ n ∈ Ico Z (Z + d*k), g n = k * ∑ n ∈ range d, g n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Finset.sum_Ico_consecutive _ (show Z ≤ Z + d*k by omega) (show Z + d*k ≤ Z + d*(k+1) by
      rw [Nat.mul_succ]; omega), ih, show Z + d*(k+1) = (Z + d*k) + d by ring, block_sum g d hg]
    ring

lemma block_approx (g : ℕ → ℕ) (d : ℕ) (hd : 0 < d) (hg : Function.Periodic g d) (Z N : ℕ) :
    |(∑ n ∈ Ico Z (Z+N), (g n : ℝ)) - (N:ℝ) * (∑ n ∈ range d, (g n : ℝ)) / d| ≤ ∑ n ∈ range d, (g n : ℝ) := by
  set c := ∑ n ∈ range d, g n with hc
  have hcR : (∑ n ∈ range d, (g n : ℝ)) = (c:ℝ) := by rw [hc]; push_cast; rfl
  have hS : (∑ n ∈ Ico Z (Z+N), (g n : ℝ)) = ((∑ n ∈ Ico Z (Z+N), g n : ℕ) : ℝ) := by push_cast; rfl
  rw [hcR, hS]
  obtain ⟨q, hq⟩ : ∃ q, q = N / d := ⟨_, rfl⟩
  have hq1n : d * q ≤ N := by rw [hq, mul_comm]; exact Nat.div_mul_le_self N d
  have hq2n : N < d * (q+1) := by rw [hq]; exact Nat.lt_mul_div_succ N hd
  have hlo : q * c ≤ ∑ n ∈ Ico Z (Z+N), g n := by
    rw [← block_mul g d hg Z q]
    apply Finset.sum_le_sum_of_subset
    apply Finset.Ico_subset_Ico le_rfl
    omega
  have hhi : ∑ n ∈ Ico Z (Z+N), g n ≤ (q+1) * c := by
    rw [← block_mul g d hg Z (q+1)]
    apply Finset.sum_le_sum_of_subset
    apply Finset.Ico_subset_Ico le_rfl
    omega
  have hlo' : (q:ℝ) * c ≤ ((∑ n ∈ Ico Z (Z+N), g n : ℕ) : ℝ) := by exact_mod_cast hlo
  have hhi' : ((∑ n ∈ Ico Z (Z+N), g n : ℕ) : ℝ) ≤ ((q:ℝ)+1) * c := by exact_mod_cast hhi
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  have hq1 : (q:ℝ) * d ≤ N := by
    have : q * d ≤ N := by rw [mul_comm]; exact hq1n
    exact_mod_cast this
  have hq2 : (N:ℝ) < ((q:ℝ)+1) * d := by
    have : N < (q+1) * d := by rw [mul_comm]; exact hq2n
    exact_mod_cast this
  have hc0 : (0:ℝ) ≤ c := Nat.cast_nonneg _
  have e1 : (q:ℝ) * c ≤ (N:ℝ) * c / d := by
    rw [le_div_iff₀ hdR]; nlinarith
  have e2 : (N:ℝ) * c / d ≤ ((q:ℝ)+1) * c := by
    rw [div_le_iff₀ hdR]; nlinarith
  rw [abs_le]; constructor <;> nlinarith

lemma periodic_dvd_f (a d : ℕ) : Function.Periodic (fun n => if d ∣ f a n then 1 else 0) d := by
  intro n
  have := dvd_f_of_modEq a (n + d) n d (by simp [Nat.ModEq])
  by_cases h : d ∣ f a n
  · simp [h, this.2 h]
  · simp [h, mt this.1 h]

lemma multSum_sv (a X Y : ℕ) (ha : a = 2 ∨ a = 4) (d : ℕ) :
    (sv a X Y ha).multSum d = ∑ n ∈ Ico X (X + (X+1)), ((if d ∣ f a n then 1 else 0 : ℕ) : ℝ) := by
  unfold BoundingSieve.multSum
  change ∑ n ∈ (Icc X (2*X)).image (f a), (if d ∣ n then (1:ℝ) else 0) = _
  rw [Finset.sum_image (fun x _ y _ h => (f_strictMono a).injective h)]
  have : Icc X (2*X) = Ico X (X + (X+1)) := by
    ext n; simp only [mem_Icc, mem_Ico]; omega
  rw [this]
  apply Finset.sum_congr rfl; intro n _
  split_ifs <;> simp

lemma rem_sv (a X Y : ℕ) (ha : a = 2 ∨ a = 4) (d : ℕ) (hd : 0 < d) :
    |(sv a X Y ha).rem d| ≤ rho a d := by
  unfold BoundingSieve.rem
  rw [multSum_sv]
  have h := block_approx _ d hd (periodic_dvd_f a d) X (X+1)
  have hc : (∑ n ∈ range d, (((if d ∣ f a n then 1 else 0 : ℕ)) : ℝ)) = rho a d := by
    unfold rho
    rw [Finset.card_filter]; push_cast; rfl
  rw [hc] at h
  change |_ - nuF a d * ((X:ℝ) + 1)| ≤ _
  rw [nuF_apply]
  convert h using 3
  push_cast; ring

open OMA.Sv in
lemma ws_zero_of_gt (s : BoundingSieve) (D d : ℕ) (hd : D < d) : ws s D d = 0 := by
  unfold ws
  rw [Finset.sum_eq_zero, mul_zero]
  intro m hm
  simp only [mem_filter, Nat.mem_divisors] at hm
  exfalso
  have hm0 : m ≠ 0 := by rintro rfl; exact hm.1.2 (Nat.eq_zero_of_zero_dvd hm.1.1)
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hm.2.1
  omega

open OMA.Sv in
lemma ws_abs_le (s : BoundingSieve) (D d : ℕ) (hD : 1 ≤ D) (hd : d ∣ s.prodPrimes) :
    |ws s D d| ≤ 1 / s.nu d := by
  have hG := Gs_pos s D hD
  have hnu := s.nu_pos_of_dvd_prodPrimes hd
  unfold ws
  set S := ∑ m ∈ s.prodPrimes.divisors.filter (fun m => d ∣ m ∧ m ≤ D), s.selbergTerms m
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun m hm => st_nonneg s m (mem_filter.1 hm).1
  have hSG : S ≤ Gs s D := by
    unfold Gs
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro m hm; simp only [mem_filter] at hm ⊢; exact ⟨hm.1, hm.2.2⟩
    · intro m hm _; exact st_nonneg s m (mem_filter.1 hm).1
  have hmu : |(μ d : ℝ)| ≤ 1 := by
    have := ArithmeticFunction.abs_moebius_le_one (n := d)
    exact_mod_cast this
  rw [abs_mul, abs_div, abs_div, abs_of_pos hnu, abs_of_pos hG, abs_of_nonneg hS0]
  calc |(μ d : ℝ)| / s.nu d / Gs s D * S ≤ 1 / s.nu d / Gs s D * Gs s D := by gcongr
    _ = 1 / s.nu d := by field_simp

lemma lam_zero (w : ℕ → ℝ) (D : ℕ) (hw : ∀ e, D < e → w e = 0) (d : ℕ) (hd : D^2 < d) :
    BoundingSieve.lambdaSquared w d = 0 := by
  unfold BoundingSieve.lambdaSquared
  apply Finset.sum_eq_zero; intro d1 hd1
  apply Finset.sum_eq_zero; intro d2 hd2
  split_ifs with h
  · by_cases h1 : D < d1
    · rw [hw d1 h1, zero_mul]
    by_cases h2 : D < d2
    · rw [hw d2 h2, mul_zero]
    exfalso
    have : d1.lcm d2 ≤ d1 * d2 := Nat.le_of_dvd (by
      have := Nat.pos_of_mem_divisors hd1; have := Nat.pos_of_mem_divisors hd2; positivity)
      (Nat.lcm_dvd_mul d1 d2)
    have : d1 * d2 ≤ D * D := Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  · rfl

lemma lam_abs (w : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B) (d : ℕ) (hw : ∀ e ∈ d.divisors, |w e| ≤ B) :
    |BoundingSieve.lambdaSquared w d| ≤ (d.divisors.card : ℝ)^2 * B^2 := by
  unfold BoundingSieve.lambdaSquared
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ d1 ∈ d.divisors, |∑ d2 ∈ d.divisors, if d = d1.lcm d2 then w d1 * w d2 else 0| ≤
      d.divisors.card * B^2 := by
    intro d1 hd1
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ d2 ∈ d.divisors, |if d = d1.lcm d2 then w d1 * w d2 else 0| ≤ B^2 := by
      intro d2 hd2
      split_ifs
      · rw [abs_mul, sq]; exact mul_le_mul (hw d1 hd1) (hw d2 hd2) (abs_nonneg _) hB
      · simp; positivity
    refine (Finset.sum_le_sum this).trans ?_
    simp
  refine (Finset.sum_le_sum this).trans ?_
  simp; ring_nf; rfl

open OMA.Sv in
lemma ws_sv_le (a X Y D : ℕ) (ha : a = 2 ∨ a = 4) (hD : 1 ≤ D) (e : ℕ) (he : e ∣ PP Y) :
    |ws (sv a X Y ha) D e| ≤ D := by
  by_cases h : D < e
  · rw [ws_zero_of_gt _ D e h]; simp
  push Not at h
  have h1 := ws_abs_le (sv a X Y ha) D e hD he
  have hnu := (sv a X Y ha).nu_pos_of_dvd_prodPrimes he
  change |_| ≤ 1 / nuF a e at h1
  change 0 < nuF a e at hnu
  rw [nuF_apply] at h1 hnu
  have he0 : 0 < e := Nat.pos_of_dvd_of_pos he (Nat.pos_of_ne_zero (PP_sqf Y).ne_zero)
  have hr : 0 < rho a e := by
    by_contra hc; push Not at hc
    have : rho a e = 0 := by omega
    rw [this] at hnu; simp at hnu
  have hrR : (1:ℝ) ≤ rho a e := by exact_mod_cast hr
  have heR : (0:ℝ) < e := by exact_mod_cast he0
  calc |ws (sv a X Y ha) D e| ≤ 1 / ((rho a e : ℝ) / e) := h1
    _ = e / rho a e := by field_simp
    _ ≤ e := div_le_self heR.le hrR
    _ ≤ D := by exact_mod_cast h

open OMA.Sv in
lemma err_bound (a X Y D : ℕ) (ha : a = 2 ∨ a = 4) (hD : 1 ≤ D) :
    (sv a X Y ha).errSum (BoundingSieve.lambdaSquared (ws (sv a X Y ha) D)) ≤ ((D:ℝ)^2+1)^5 := by
  unfold BoundingSieve.errSum
  set s := sv a X Y ha
  have hDR : (1:ℝ) ≤ D := by exact_mod_cast hD
  have hterm : ∀ d ∈ s.prodPrimes.divisors,
      |BoundingSieve.lambdaSquared (ws s D) d| * |s.rem d| ≤ if d ≤ D^2 then (D:ℝ)^8 else 0 := by
    intro d hd
    have hdP : d ∣ PP Y := Nat.dvd_of_mem_divisors hd
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    split_ifs with hdD
    · have hl := lam_abs (ws s D) D (by positivity) d (fun e he =>
        ws_sv_le a X Y D ha hD e (dvd_trans (Nat.dvd_of_mem_divisors he) hdP))
      have hr := rem_sv a X Y ha d hd0
      have hrd : (rho a d : ℝ) ≤ d := by exact_mod_cast rho_le a d
      have hcd : (d.divisors.card : ℝ) ≤ d := by exact_mod_cast Nat.card_divisors_le_self d
      have hdD' : (d:ℝ) ≤ (D:ℝ)^2 := by exact_mod_cast hdD
      calc |BoundingSieve.lambdaSquared (ws s D) d| * |s.rem d|
          ≤ ((d.divisors.card : ℝ)^2 * (D:ℝ)^2) * d := by
            apply mul_le_mul hl (hr.trans hrd) (abs_nonneg _); positivity
        _ ≤ (((D:ℝ)^2)^2 * (D:ℝ)^2) * (D:ℝ)^2 := by gcongr; exact hcd.trans hdD'
        _ = (D:ℝ)^8 := by ring
    · rw [lam_zero (ws s D) D (fun e he => ws_zero_of_gt s D e he) d (by omega)]; simp
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_filter]
  have hsub : s.prodPrimes.divisors.filter (· ≤ D^2) ⊆ range (D^2+1) := by
    intro d hd; simp only [mem_filter, mem_range] at hd ⊢; omega
  have hcard := Finset.card_le_card hsub
  rw [Finset.sum_const, nsmul_eq_mul, card_range] at *
  have hc : ((s.prodPrimes.divisors.filter (· ≤ D^2)).card : ℝ) ≤ (D:ℝ)^2 + 1 := by
    exact_mod_cast hcard
  calc ((s.prodPrimes.divisors.filter (· ≤ D^2)).card : ℝ) * (D:ℝ)^8 ≤ ((D:ℝ)^2+1) * (D:ℝ)^8 := by
        gcongr
    _ ≤ ((D:ℝ)^2+1) * ((D:ℝ)^2+1)^4 := by
        gcongr
        calc (D:ℝ)^8 = ((D:ℝ)^2)^4 := by ring
          _ ≤ _ := by gcongr; linarith
    _ = _ := by ring

open OMA.Sv in
lemma sifted_bound (a X Y D : ℕ) (ha : a = 2 ∨ a = 4) (hD : 1 ≤ D) :
    (sv a X Y ha).siftedSum ≤ ((X:ℝ)+1) / Gs (sv a X Y ha) D + ((D:ℝ)^2+1)^5 := by
  have h := (sv a X Y ha).siftedSum_le_mainSum_errSum_of_upperMoebius _
    (BoundingSieve.upperMoebius_lambdaSquared _ (ws_one (sv a X Y ha) D hD))
  rw [mainSum_ws _ _ hD] at h
  have he := err_bound a X Y D ha hD
  change _ ≤ ((X:ℝ)+1) * (1 / _) + _ at h
  rw [mul_one_div] at h
  linarith

lemma geom_bound (p : ℕ) (hp : 7 ≤ p) (E : Finset (ℕ×ℕ×ℕ)) (hE : (0,0,0) ∉ E) :
    ∑ e ∈ E, (1/(p:ℝ))^(e.1+e.2.1+e.2.2) ≤ 3/((p:ℝ)-3) := by
  have hpR : (7:ℝ) ≤ p := by exact_mod_cast hp
  set x : ℝ := 1/(p:ℝ) with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x < 1 := by rw [hx, div_lt_one (by linarith)]; linarith
  obtain ⟨M, hM⟩ : ∃ M, M = E.sup (fun e : ℕ×ℕ×ℕ => e.1+e.2.1+e.2.2) + 1 := ⟨_, rfl⟩
  have hsub : E ⊆ (range M ×ˢ (range M ×ˢ range M)).erase (0,0,0) := by
    intro e he
    have h' : e.1+e.2.1+e.2.2 ≤ E.sup (fun e : ℕ×ℕ×ℕ => e.1+e.2.1+e.2.2) :=
      Finset.le_sup (f := fun e : ℕ×ℕ×ℕ => e.1+e.2.1+e.2.2) he
    simp only [mem_erase, mem_product, mem_range]
    refine ⟨fun h => hE (h ▸ he), ?_, ?_, ?_⟩ <;> omega
  have h1 : ∑ e ∈ E, x^(e.1+e.2.1+e.2.2) ≤
      ∑ e ∈ (range M ×ˢ (range M ×ˢ range M)).erase (0,0,0), x^(e.1+e.2.1+e.2.2) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have h2 : ∑ e ∈ (range M ×ˢ (range M ×ˢ range M)).erase (0,0,0), x^(e.1+e.2.1+e.2.2) =
      (∑ i ∈ range M, x^i)^3 - 1 := by
    have hmem : ((0:ℕ),(0:ℕ),(0:ℕ)) ∈ range M ×ˢ (range M ×ˢ range M) := by
      simp [hM]
    rw [Finset.sum_erase_eq_sub hmem]
    have : ∑ e ∈ range M ×ˢ (range M ×ˢ range M), x^(e.1+e.2.1+e.2.2) = (∑ i ∈ range M, x^i)^3 := by
      have hc : ∀ i j k : ℕ, x^(i+j+k) = x^i * (x^j * x^k) := fun i j k => by
        rw [pow_add, pow_add]; ring
      rw [Finset.sum_product]
      simp_rw [Finset.sum_product, hc, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    rw [this]
    simp
  have hp1pos : (0:ℝ) < (p:ℝ) - 1 := by linarith
  have hS : ∑ i ∈ range M, x^i ≤ (p:ℝ)/((p:ℝ)-1) := by
    rw [geom_sum_eq hx1.ne]
    have hxp : 0 ≤ x^M := by positivity
    have e : (p:ℝ)/((p:ℝ)-1) = 1/(1-x) := by
      have h1' := hp1pos.ne'
      have h0' : (p:ℝ) ≠ 0 := by linarith
      rw [hx]
      field_simp
    have e2 : (x^M - 1)/(x-1) = (1 - x^M)/(1-x) := by
      rw [div_eq_div_iff (by linarith) (by linarith)]; ring
    rw [e, e2]
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  have hS0 : 0 ≤ ∑ i ∈ range M, x^i := Finset.sum_nonneg (fun _ _ => by positivity)
  have h3 : (∑ i ∈ range M, x^i)^3 ≤ ((p:ℝ)/((p:ℝ)-1))^3 := pow_le_pow_left₀ hS0 hS 3
  have h4 : ((p:ℝ)/((p:ℝ)-1))^3 - 1 ≤ 3/((p:ℝ)-3) := by
    rw [div_pow, div_sub_one (pow_pos hp1pos 3).ne', div_le_div_iff₀ (pow_pos hp1pos 3) (by linarith)]
    nlinarith [sq_nonneg (p:ℝ), mul_pos (show (0:ℝ) < p by linarith) (show (0:ℝ) < p by linarith)]
  linarith

lemma pf_ordCompl (n p : ℕ) (hp : p.Prime) (hn : n ≠ 0) :
    (n / p ^ n.factorization p).primeFactors = n.primeFactors.erase p := by
  ext q
  simp only [Nat.mem_primeFactors, mem_erase]
  have hc := Nat.ordCompl_pos p hn
  have hnd := Nat.not_dvd_ordCompl hp hn
  constructor
  · rintro ⟨hq, hqd, -⟩
    refine ⟨fun h => hnd (h ▸ hqd), hq, dvd_trans hqd (Nat.ordCompl_dvd n p), hn⟩
  · rintro ⟨hqp, hq, hqd, -⟩
    refine ⟨hq, ?_, hc.ne'⟩
    have := Nat.ordProj_mul_ordCompl_eq_self n p
    rw [← this] at hqd
    rcases (Nat.Prime.dvd_mul hq).1 hqd with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow h)) hqp
    · exact h

lemma fiber_le (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime ∧ 7 ≤ p) (F : Finset (ℕ×ℕ×ℕ))
    (hF : ∀ t ∈ F, t.1 ≠ 0 ∧ t.2.1 ≠ 0 ∧ t.2.2 ≠ 0 ∧ (t.1 * t.2.1 * t.2.2).primeFactors = Q) :
    ∑ t ∈ F, 1/((t.1 * t.2.1 * t.2.2 : ℕ) : ℝ) ≤ ∏ p ∈ Q, 3/((p:ℝ)-3) := by
  induction Q using Finset.induction_on generalizing F with
  | empty =>
    have hsub : F ⊆ {(1,1,1)} := by
      intro t ht
      obtain ⟨h1, h2, h3, h4⟩ := hF t ht
      rw [Nat.primeFactors_eq_empty] at h4
      rcases h4 with h4 | h4
      · simp_all
      · rw [mul_eq_one, mul_eq_one] at h4
        obtain ⟨⟨a1, a2⟩, a3⟩ := h4
        rw [mem_singleton]; ext <;> simp [a1, a2, a3]
    calc ∑ t ∈ F, 1/((t.1 * t.2.1 * t.2.2 : ℕ) : ℝ) ≤ ∑ t ∈ ({(1,1,1)} : Finset (ℕ×ℕ×ℕ)), 1/((t.1 * t.2.1 * t.2.2 : ℕ) : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = _ := by simp
  | insert p Q' hpQ ih =>
    have hp := (hQ p (mem_insert_self p Q')).1
    have hp7 := (hQ p (mem_insert_self p Q')).2
    have hQ' : ∀ q ∈ Q', q.Prime ∧ 7 ≤ q := fun q hq => hQ q (mem_insert_of_mem hq)
    have hP' : 0 ≤ ∏ q ∈ Q', 3/((q:ℝ)-3) := by
      apply Finset.prod_nonneg; intro q hq
      have : (7:ℝ) ≤ q := by exact_mod_cast (hQ' q hq).2
      apply div_nonneg (by norm_num) (by linarith)
    let v : ℕ×ℕ×ℕ → ℕ×ℕ×ℕ := fun t => (t.1.factorization p, t.2.1.factorization p, t.2.2.factorization p)
    let c : ℕ×ℕ×ℕ → ℕ×ℕ×ℕ := fun t => (t.1 / p ^ t.1.factorization p,
      t.2.1 / p ^ t.2.1.factorization p, t.2.2 / p ^ t.2.2.factorization p)
    have hval : ∀ t ∈ F, 1/((t.1 * t.2.1 * t.2.2 : ℕ) : ℝ) =
        (1/(p:ℝ))^((v t).1 + (v t).2.1 + (v t).2.2) * (1/(((c t).1 * (c t).2.1 * (c t).2.2 : ℕ) : ℝ)) := by
      intro t _
      have e1 := Nat.ordProj_mul_ordCompl_eq_self t.1 p
      have e2 := Nat.ordProj_mul_ordCompl_eq_self t.2.1 p
      have e3 := Nat.ordProj_mul_ordCompl_eq_self t.2.2 p
      have : t.1 * t.2.1 * t.2.2 = p^((v t).1 + (v t).2.1 + (v t).2.2) * ((c t).1 * (c t).2.1 * (c t).2.2) := by
        simp only [v, c]
        conv_lhs => rw [← e1, ← e2, ← e3]
        ring
      rw [this]; push_cast
      rw [one_div_pow, one_div_mul_one_div]
    have hcF : ∀ t ∈ F, (c t).1 ≠ 0 ∧ (c t).2.1 ≠ 0 ∧ (c t).2.2 ≠ 0 ∧
        ((c t).1 * (c t).2.1 * (c t).2.2).primeFactors = Q' := by
      intro t ht
      obtain ⟨h1, h2, h3, h4⟩ := hF t ht
      have c1 := (Nat.ordCompl_pos p h1).ne'
      have c2 := (Nat.ordCompl_pos p h2).ne'
      have c3 := (Nat.ordCompl_pos p h3).ne'
      refine ⟨c1, c2, c3, ?_⟩
      simp only [c]
      rw [Nat.primeFactors_mul (mul_ne_zero c1 c2) c3, Nat.primeFactors_mul c1 c2,
        pf_ordCompl _ _ hp h1, pf_ordCompl _ _ hp h2, pf_ordCompl _ _ hp h3,
        ← Finset.erase_union_distrib, ← Finset.erase_union_distrib,
        ← Nat.primeFactors_mul h1 h2, ← Nat.primeFactors_mul (mul_ne_zero h1 h2) h3, h4,
        Finset.erase_insert hpQ]
    have hv0 : ∀ t ∈ F, v t ≠ (0,0,0) := by
      intro t ht h
      obtain ⟨h1, h2, h3, h4⟩ := hF t ht
      simp only [v, Prod.mk.injEq] at h
      obtain ⟨a1, a2, a3⟩ := h
      rw [Nat.factorization_eq_zero_iff] at a1 a2 a3
      have hpm : p ∈ (t.1 * t.2.1 * t.2.2).primeFactors := by rw [h4]; exact mem_insert_self p Q'
      have hdvd := Nat.dvd_of_mem_primeFactors hpm
      rcases (Nat.Prime.dvd_mul hp).1 hdvd with hd | hd
      · rcases (Nat.Prime.dvd_mul hp).1 hd with hd | hd
        · rcases a1 with a | a | a <;> contradiction
        · rcases a2 with a | a | a <;> contradiction
      · rcases a3 with a | a | a <;> contradiction
    rw [← Finset.sum_fiberwise_of_maps_to (g := v) (t := F.image v) (fun x hx => mem_image_of_mem v hx)]
    calc ∑ e ∈ F.image v, ∑ t ∈ F with v t = e, 1/((t.1 * t.2.1 * t.2.2 : ℕ) : ℝ)
        ≤ ∑ e ∈ F.image v, (1/(p:ℝ))^(e.1+e.2.1+e.2.2) * ∏ q ∈ Q', 3/((q:ℝ)-3) := by
          apply Finset.sum_le_sum; intro e _
          rw [Finset.sum_congr rfl (fun t ht => by
            rw [hval t (mem_filter.1 ht).1, (mem_filter.1 ht).2])]
          rw [← Finset.mul_sum]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hinj : Set.InjOn c (F.filter (fun t => v t = e) : Set (ℕ×ℕ×ℕ)) := by
            intro t1 ht1 t2 ht2 h
            simp only [coe_filter, Set.mem_ofPred_eq] at ht1 ht2
            have hv : v t1 = v t2 := ht1.2.trans ht2.2.symm
            simp only [v, c, Prod.mk.injEq] at hv h
            have e1 := Nat.ordProj_mul_ordCompl_eq_self t1.1 p
            have e2 := Nat.ordProj_mul_ordCompl_eq_self t1.2.1 p
            have e3 := Nat.ordProj_mul_ordCompl_eq_self t1.2.2 p
            have f1 := Nat.ordProj_mul_ordCompl_eq_self t2.1 p
            have f2 := Nat.ordProj_mul_ordCompl_eq_self t2.2.1 p
            have f3 := Nat.ordProj_mul_ordCompl_eq_self t2.2.2 p
            refine Prod.ext ?_ (Prod.ext ?_ ?_)
            · exact e1.symm.trans (by rw [h.1, hv.1]; exact f1)
            · exact e2.symm.trans (by rw [h.2.1, hv.2.1]; exact f2)
            · exact e3.symm.trans (by rw [h.2.2, hv.2.2]; exact f3)
          rw [← Finset.sum_image (f := fun u : ℕ×ℕ×ℕ => 1/((u.1 * u.2.1 * u.2.2 : ℕ) : ℝ)) hinj]
          apply ih hQ'
          intro u hu
          obtain ⟨t, ht, rfl⟩ := mem_image.1 hu
          exact hcF t (mem_filter.1 ht).1
      _ = (∑ e ∈ F.image v, (1/(p:ℝ))^(e.1+e.2.1+e.2.2)) * ∏ q ∈ Q', 3/((q:ℝ)-3) := by
          rw [Finset.sum_mul]
      _ ≤ 3/((p:ℝ)-3) * ∏ q ∈ Q', 3/((q:ℝ)-3) := by
          apply mul_le_mul_of_nonneg_right _ hP'
          apply geom_bound p hp7
          intro h
          obtain ⟨t, ht, h⟩ := mem_image.1 h
          exact hv0 t ht h
      _ = ∏ q ∈ insert p Q', 3/((q:ℝ)-3) := by rw [Finset.prod_insert hpQ]

lemma pf_ge7 (k p : ℕ) (hp : p.Prime) (hd : p ∣ 30*k+1) : 7 ≤ p := by
  by_contra h
  push Not at h
  have h2 := hp.two_le
  interval_cases p <;> omega

lemma st_sv (a X Y : ℕ) (ha : a = 2 ∨ a = 4) (l : ℕ) (hl : l ∣ PP Y) :
    (sv a X Y ha).selbergTerms l = ∏ p ∈ l.primeFactors, 3/((p:ℝ)-3) := by
  rw [BoundingSieve.selbergTerms_apply, ← (sv a X Y ha).prod_primeFactors_nu hl,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl; intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have h7 := ge7_of_dvd Y p hpp (dvd_trans (Nat.dvd_of_mem_primeFactors hp) hl)
  change nuF a p * (1 - nuF a p)⁻¹ = _
  rw [nuF_prime a p ha hpp h7]
  have : (7:ℝ) ≤ p := by exact_mod_cast h7
  have h1 : (1:ℝ) - 3/p = ((p:ℝ)-3)/p := by field_simp
  have h3 : (p:ℝ) - 3 ≠ 0 := by linarith
  have h0 : (p:ℝ) ≠ 0 := by linarith
  rw [h1, inv_div]
  field_simp

open OMA.Sv in
lemma G_lower (a X Y K D : ℕ) (ha : a = 2 ∨ a = 4) (hK : 30*K ≤ Y) (hD : Y^3 ≤ D) :
    (∑ k ∈ range K, 1/((30*k+1 : ℕ):ℝ))^3 ≤ Gs (sv a X Y ha) D := by
  have hcube : (∑ k ∈ range K, 1/((30*k+1 : ℕ):ℝ))^3 =
      ∑ t ∈ range K ×ˢ (range K ×ˢ range K),
        1/(((30*t.1+1) * (30*t.2.1+1) * (30*t.2.2+1) : ℕ):ℝ) := by
    have hc : ∀ i j k : ℕ, 1/(((30*i+1) * (30*j+1) * (30*k+1) : ℕ):ℝ) =
        1/((30*i+1 : ℕ):ℝ) * (1/((30*j+1 : ℕ):ℝ) * (1/((30*k+1 : ℕ):ℝ))) := by
      intro i j k; push_cast; field_simp
    rw [Finset.sum_product]
    simp_rw [Finset.sum_product, hc, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  rw [hcube]
  have hPP : PP Y ≠ 0 := (PP_sqf Y).ne_zero
  have hA : ∀ k ∈ range K, 30*k+1 < Y := by
    intro k hk; rw [mem_range] at hk; omega
  have hmaps : ∀ t ∈ range K ×ˢ (range K ×ˢ range K),
      (fun t : ℕ×ℕ×ℕ => ∏ p ∈ ((30*t.1+1) * (30*t.2.1+1) * (30*t.2.2+1)).primeFactors, p) t ∈
        (sv a X Y ha).prodPrimes.divisors.filter (· ≤ D) := by
    intro t ht
    simp only [mem_product] at ht
    obtain ⟨h1, h2, h3⟩ := ht
    have b1 := hA _ h1; have b2 := hA _ h2; have b3 := hA _ h3
    set n := (30*t.1+1) * (30*t.2.1+1) * (30*t.2.2+1) with hn
    have hn0 : n ≠ 0 := by positivity
    simp only [mem_filter, Nat.mem_divisors]
    refine ⟨⟨?_, hPP⟩, ?_⟩
    · change _ ∣ PP Y
      unfold PP
      apply Finset.prod_dvd_prod_of_subset
      intro q hq
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hqd := Nat.dvd_of_mem_primeFactors hq
      have hq7 : 7 ≤ q ∧ q < Y := by
        rcases (Nat.Prime.dvd_mul hqp).1 hqd with hd | hd
        · rcases (Nat.Prime.dvd_mul hqp).1 hd with hd | hd
          · exact ⟨pf_ge7 _ q hqp hd, lt_of_le_of_lt (Nat.le_of_dvd (by omega) hd) b1⟩
          · exact ⟨pf_ge7 _ q hqp hd, lt_of_le_of_lt (Nat.le_of_dvd (by omega) hd) b2⟩
        · exact ⟨pf_ge7 _ q hqp hd, lt_of_le_of_lt (Nat.le_of_dvd (by omega) hd) b3⟩
      simp only [Ps, mem_filter, mem_Icc]
      exact ⟨⟨hq7.1, hq7.2.le⟩, hqp⟩
    · have h1 : ∏ p ∈ n.primeFactors, p ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.prod_primeFactors_dvd n)
      have h2 : n ≤ Y * Y * Y := by
        rw [hn]; exact Nat.mul_le_mul (Nat.mul_le_mul b1.le b2.le) b3.le
      calc _ ≤ n := h1
        _ ≤ Y * Y * Y := h2
        _ = Y^3 := by ring
        _ ≤ D := hD
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  unfold Gs
  apply Finset.sum_le_sum; intro l hl
  have hlP : l ∣ PP Y := Nat.dvd_of_mem_divisors (mem_filter.1 hl).1
  rw [st_sv a X Y ha l hlP]
  have hinj : Set.InjOn (fun t : ℕ×ℕ×ℕ => (30*t.1+1, 30*t.2.1+1, 30*t.2.2+1))
      ((range K ×ˢ (range K ×ˢ range K)).filter (fun t =>
        ∏ p ∈ ((30*t.1+1) * (30*t.2.1+1) * (30*t.2.2+1)).primeFactors, p = l) : Set (ℕ×ℕ×ℕ)) := by
    intro t1 _ t2 _ h
    simp only [Prod.mk.injEq] at h
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> omega
  rw [← Finset.sum_image (f := fun u : ℕ×ℕ×ℕ => 1/((u.1*u.2.1*u.2.2 : ℕ):ℝ)) hinj]
  apply fiber_le
  · intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    exact ⟨hpp, ge7_of_dvd Y p hpp (dvd_trans (Nat.dvd_of_mem_primeFactors hp) hlP)⟩
  · intro u hu
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hu
    have hφ := (mem_filter.1 ht).2
    refine ⟨by positivity, by positivity, by positivity, ?_⟩
    rw [← hφ, Nat.primeFactors_prod_primeFactors]

noncomputable def Tc (a X : ℕ) : ℝ :=
  (((Icc X (2*X)).filter (fun p => p.Prime ∧ (p+a).Prime ∧ (p+6).Prime)).card : ℝ)

lemma coprime_PP_of_prime (Y q : ℕ) (hq : q.Prime) (hqY : Y < q) : Nat.Coprime (PP Y) q := by
  apply Nat.Coprime.symm
  rw [Nat.Prime.coprime_iff_not_dvd hq]
  intro h
  have := mem_Ps_of_dvd Y q hq h
  have := (Finset.mem_Icc.1 (Finset.mem_filter.1 this).1).2
  omega

lemma Tc_le_sifted (a X Y : ℕ) (ha : a = 2 ∨ a = 4) (hXY : Y < X) :
    Tc a X ≤ (sv a X Y ha).siftedSum := by
  unfold BoundingSieve.siftedSum Tc
  change _ ≤ ∑ d ∈ (Icc X (2*X)).image (f a), if Nat.Coprime (PP Y) d then (1:ℝ) else 0
  rw [Finset.sum_image (fun x _ y _ h => (f_strictMono a).injective h), Finset.sum_boole]
  have : ((Icc X (2*X)).filter (fun p => p.Prime ∧ (p+a).Prime ∧ (p+6).Prime)).card ≤
      ((Icc X (2*X)).filter (fun n => (PP Y).Coprime (f a n))).card := by
    apply Finset.card_le_card
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    obtain ⟨⟨h1, h2⟩, hp1, hp2, hp3⟩ := hp
    refine ⟨⟨h1, h2⟩, ?_⟩
    unfold f
    exact Nat.Coprime.mul_right (Nat.Coprime.mul_right (coprime_PP_of_prime Y p hp1 (by omega))
      (coprime_PP_of_prime Y _ hp2 (by omega))) (coprime_PP_of_prime Y _ hp3 (by omega))
  exact_mod_cast this

lemma H_lower (K : ℕ) : Real.log (K+1) / 30 ≤ ∑ k ∈ range K, 1/((30*k+1 : ℕ):ℝ) := by
  have h1 := log_add_one_le_harmonic K
  rw [harmonic_eq_sum_Icc] at h1
  push_cast at h1
  have h2 : ∀ K : ℕ, ∑ i ∈ Icc 1 K, ((i:ℝ))⁻¹ = ∑ k ∈ range K, 1/((k:ℝ)+1) := by
    intro K
    induction K with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]
      push_cast; simp [one_div]
  rw [h2 K] at h1
  rw [div_le_iff₀ (by norm_num), Finset.sum_mul]
  refine h1.trans (Finset.sum_le_sum fun k _ => ?_)
  push_cast
  rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith


open OMA.Sv in
lemma Tc_bound (a X Y : ℕ) (ha : a = 2 ∨ a = 4) (hY : 60 ≤ Y) (hXY : Y < X) :
    Tc a X ≤ ((X:ℝ)+1) * 27000 / (Real.log ((Y:ℝ)/30))^3 + ((Y:ℝ)^6+1)^5 := by
  have hK : 30*(Y/30) ≤ Y := Nat.mul_div_le Y 30
  have hG := G_lower a X Y (Y/30) (Y^3) ha hK le_rfl
  have hH := H_lower (Y/30)
  have hYR : (60:ℝ) ≤ Y := by exact_mod_cast hY
  have hK1n : Y < 30 * (Y/30 + 1) := by omega
  have hK1 : (Y:ℝ)/30 ≤ ((Y/30 : ℕ):ℝ) + 1 := by
    have : (Y:ℝ) < 30 * (((Y/30 : ℕ):ℝ) + 1) := by exact_mod_cast hK1n
    linarith
  have hlog : Real.log ((Y:ℝ)/30) ≤ Real.log (((Y/30 : ℕ):ℝ) + 1) :=
    Real.log_le_log (by positivity) hK1
  have hL : 0 < Real.log ((Y:ℝ)/30) := Real.log_pos (by linarith)
  have hHl : Real.log ((Y:ℝ)/30) / 30 ≤ ∑ k ∈ range (Y/30), 1/((30*k+1 : ℕ):ℝ) := by
    linarith [div_le_div_of_nonneg_right hlog (show (0:ℝ) ≤ 30 by norm_num)]
  have hG3 : (Real.log ((Y:ℝ)/30) / 30)^3 ≤ Gs (sv a X Y ha) (Y^3) :=
    (pow_le_pow_left₀ (by positivity) hHl 3).trans hG
  have hD : 1 ≤ Y^3 := Nat.one_le_pow _ _ (by omega)
  have hs := sifted_bound a X Y (Y^3) ha hD
  have ht := Tc_le_sifted a X Y ha hXY
  have e : ((((Y^3 : ℕ)):ℝ)^2 + 1)^5 = ((Y:ℝ)^6+1)^5 := by push_cast; ring
  rw [e] at hs
  have h1 : ((X:ℝ)+1) / Gs (sv a X Y ha) (Y^3) ≤ ((X:ℝ)+1) * 27000 / (Real.log ((Y:ℝ)/30))^3 := by
    calc ((X:ℝ)+1) / Gs (sv a X Y ha) (Y^3) ≤ ((X:ℝ)+1) / (Real.log ((Y:ℝ)/30) / 30)^3 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hG3
      _ = _ := by field_simp; ring
  linarith

def Yf (X : ℕ) : ℕ := Nat.findGreatest (fun y => y^32 ≤ X) X

lemma Yf_spec (X : ℕ) : (Yf X)^32 ≤ X ∧ X < (Yf X + 1)^32 := by
  constructor
  · exact Nat.findGreatest_spec (P := fun y => y^32 ≤ X) (m := 0) (Nat.zero_le _) (by simp)
  · by_contra h
    push Not at h
    by_cases h2 : Yf X + 1 ≤ X
    · exact Nat.findGreatest_is_greatest (P := fun y => y^32 ≤ X) (Nat.lt_succ_self _) h2 h
    · have := Nat.le_self_pow (n := 32) (by norm_num) (Yf X + 1)
      omega

lemma Yf_tendsto : Filter.Tendsto Yf Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  refine ⟨b^32 + b, fun X hX => ?_⟩
  exact Nat.le_findGreatest (P := fun y => y^32 ≤ X) (by omega) (by omega)


lemma log_sq_le (y : ℝ) (hy : 1 ≤ y) : (Real.log y)^2 ≤ 4 * y := by
  have hs : 0 < Real.sqrt y := Real.sqrt_pos.2 (by linarith)
  have h1 := Real.log_le_sub_one_of_pos hs
  rw [Real.log_sqrt (by linarith)] at h1
  have h0 : 0 ≤ Real.log y := Real.log_nonneg hy
  have h2 : Real.log y ≤ 2 * Real.sqrt y := by linarith
  have h3 : (Real.sqrt y)^2 = y := Real.sq_sqrt (by linarith)
  nlinarith

lemma real_bound (x y T : ℝ) (hy900 : 900 ≤ y) (hyx : y^32 ≤ x) (hxy : x < (y+1)^32) (_hTn : 0 ≤ T)
    (hT : T ≤ (x+1)*27000/(Real.log (y/30))^3 + (y^6+1)^5) :
    T / (x / (Real.log x)^2) ≤ 1769472000 / Real.log y + 524288 / y := by
  have hx1 : 1 < x := by
    have : (1:ℝ) < y^32 := one_lt_pow₀ (by linarith) (by norm_num)
    linarith
  have hxpos : 0 < x := by linarith
  set Lx := Real.log x with hLxdef
  set Ly := Real.log y with hLydef
  have hLxpos : 0 < Lx := Real.log_pos hx1
  have hLypos : 0 < Ly := Real.log_pos (by linarith)
  have hLx : Lx ≤ 64 * Ly := by
    have a1 : Lx < Real.log ((y+1)^32) := Real.log_lt_log hxpos hxy
    rw [Real.log_pow] at a1
    have a2 : Real.log (y+1) ≤ Real.log (y^2) := Real.log_le_log (by linarith) (by nlinarith)
    rw [Real.log_pow] at a2
    push_cast at a1 a2
    linarith
  set L30 := Real.log (y/30) with hL30def
  have hL30 : Ly / 2 ≤ L30 := by
    rw [hL30def, Real.log_div (by linarith) (by norm_num)]
    have : Real.log 900 ≤ Ly := Real.log_le_log (by norm_num) hy900
    have e : Real.log 900 = 2 * Real.log 30 := by
      rw [show (900:ℝ) = 30^2 by norm_num, Real.log_pow]; norm_num
    linarith
  have hL30pos : 0 < L30 := by linarith
  rw [div_div_eq_mul_div]
  have step1 : T * Lx^2 / x ≤ ((x+1)*27000/L30^3 + (y^6+1)^5) * Lx^2 / x := by
    gcongr
  refine step1.trans ?_
  rw [add_mul, add_div]
  have hLx2 : Lx^2 ≤ 4096 * Ly^2 := by nlinarith
  have hLy3 : Ly^3 ≤ 8 * L30^3 := by
    have := pow_le_pow_left₀ (by positivity) hL30 3
    nlinarith
  have tA : (x+1)*27000/L30^3 * Lx^2 / x ≤ 1769472000 / Ly := by
    rw [div_mul_eq_mul_div, div_div, div_le_div_iff₀ (by positivity) hLypos]
    calc (x+1)*27000*Lx^2*Ly ≤ (2*x)*27000*(4096*Ly^2)*Ly := by gcongr; linarith
      _ = 221184000 * x * Ly^3 := by ring
      _ ≤ 221184000 * x * (8 * L30^3) := by gcongr
      _ = 1769472000 * (L30^3 * x) := by ring
  have hLy2 : Ly^2 ≤ 4 * y := log_sq_le y (by linarith)
  have tB : (y^6+1)^5 * Lx^2 / x ≤ 524288 / y := by
    rw [div_le_div_iff₀ hxpos (by linarith)]
    have hy6 : (y^6+1)^5 ≤ 32 * y^30 := by
      have : y^6 + 1 ≤ 2 * y^6 := by
        have : (1:ℝ) ≤ y^6 := one_le_pow₀ (by linarith)
        linarith
      calc (y^6+1)^5 ≤ (2*y^6)^5 := by gcongr
        _ = 32 * y^30 := by ring
    calc (y^6+1)^5 * Lx^2 * y ≤ (32 * y^30) * (4096 * (4 * y)) * y := by
          gcongr
          linarith
      _ = 524288 * y^32 := by ring
      _ ≤ 524288 * x := by gcongr
  linarith

lemma ratio_bound (a X : ℕ) (ha : a = 2 ∨ a = 4) (hY : 900 ≤ Yf X) :
    Tc a X / OMA.S_mo_217526.scale X ≤ 1769472000 / Real.log (Yf X) + 524288 / (Yf X : ℝ) := by
  obtain ⟨h1, h2⟩ := Yf_spec X
  generalize Yf X = Y at h1 h2 hY ⊢
  have hYY : Y < Y^32 := by
    have h2Y : 1 < Y := by omega
    calc Y = Y^1 := (pow_one Y).symm
      _ < Y^32 := Nat.pow_lt_pow_right h2Y (by norm_num)
  have hXY : Y < X := lt_of_lt_of_le hYY h1
  have hT := Tc_bound a X Y ha (by omega) hXY
  have hTn : 0 ≤ Tc a X := Nat.cast_nonneg _
  have hscale : OMA.S_mo_217526.scale X = (X:ℝ) / (Real.log X)^2 := rfl
  rw [hscale]
  have c1 : (900:ℝ) ≤ (Y:ℝ) := by exact_mod_cast hY
  have c2 : (Y:ℝ)^32 ≤ (X:ℝ) := by
    have : ((Y^32 : ℕ) : ℝ) ≤ (X:ℝ) := Nat.cast_le.2 h1
    simpa only [Nat.cast_pow] using this
  have c3 : (X:ℝ) < ((Y:ℝ)+1)^32 := by
    have : (X:ℝ) < (((Y+1)^32 : ℕ) : ℝ) := Nat.cast_lt.2 h2
    simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_one] using this
  exact real_bound _ _ _ c1 c2 c3 hTn hT

lemma gaps2_eq (X : ℕ) : OMA.S_mo_217526.gaps 2 X = OMA.S_mo_217526.pairs 2 X := by
  unfold OMA.S_mo_217526.gaps OMA.S_mo_217526.pairs OMA.S_mo_217526.cnt
  apply le_antisymm
  · apply Nat.cast_le.2
    apply Finset.card_le_card
    intro p hp
    simp only [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, trivial⟩
  · apply Nat.cast_le.2
    apply Finset.card_le_card
    intro p hp
    simp only [Finset.mem_filter] at hp ⊢
    obtain ⟨hI, h6, b, c, -⟩ := hp
    refine ⟨hI, h6, b, c, ?_⟩
    intro j hj1 hj2 hj
    have : j = 1 := by omega
    subst this
    rcases b.eq_two_or_odd' with h | h
    · subst h; norm_num at c
    · have he : Even (p+1) := h.add_one
      have := (hj.even_iff).1 he
      have := b.two_le
      omega

lemma gaps6_le (X : ℕ) : OMA.S_mo_217526.gaps 6 X ≤ OMA.S_mo_217526.pairs 6 X := by
  unfold OMA.S_mo_217526.gaps OMA.S_mo_217526.pairs OMA.S_mo_217526.cnt
  apply Nat.cast_le.2
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter] at hp ⊢
  exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, trivial⟩

lemma key6 (X : ℕ) : OMA.S_mo_217526.pairs 6 X ≤ OMA.S_mo_217526.gaps 6 X + Tc 2 X + Tc 4 X := by
  classical
  unfold OMA.S_mo_217526.gaps OMA.S_mo_217526.pairs OMA.S_mo_217526.cnt Tc
  beta_reduce
  refine le_trans (Nat.cast_le.2 (Finset.card_le_card (t :=
    (Finset.Icc X (2*X)).filter (fun p => p+6 ≤ 2*X ∧ p.Prime ∧ (p+6).Prime ∧ ∀ j : ℕ, 0 < j → j < 6 → ¬(p+j).Prime) ∪
    (Finset.Icc X (2*X)).filter (fun p => p.Prime ∧ (p+2).Prime ∧ (p+6).Prime) ∪
    (Finset.Icc X (2*X)).filter (fun p => p.Prime ∧ (p+4).Prime ∧ (p+6).Prime)) ?_)) ?_
  rotate_left
  · have h2 := Finset.card_union_le ((Finset.Icc X (2*X)).filter (fun p => p+6 ≤ 2*X ∧ p.Prime ∧ (p+6).Prime ∧ ∀ j : ℕ, 0 < j → j < 6 → ¬(p+j).Prime) ∪
      (Finset.Icc X (2*X)).filter (fun p => p.Prime ∧ (p+2).Prime ∧ (p+6).Prime))
      ((Finset.Icc X (2*X)).filter (fun p => p.Prime ∧ (p+4).Prime ∧ (p+6).Prime))
    have h3 := Finset.card_union_le ((Finset.Icc X (2*X)).filter (fun p => p+6 ≤ 2*X ∧ p.Prime ∧ (p+6).Prime ∧ ∀ j : ℕ, 0 < j → j < 6 → ¬(p+j).Prime))
      ((Finset.Icc X (2*X)).filter (fun p => p.Prime ∧ (p+2).Prime ∧ (p+6).Prime))
    exact_mod_cast h2.trans (Nat.add_le_add_right h3 _)
  intro p hp
  simp only [Finset.mem_filter] at hp
  obtain ⟨hI, h6, a, c, -⟩ := hp
  by_cases hg : ∀ j : ℕ, 0 < j → j < 6 → ¬(p+j).Prime
  · rw [Finset.mem_union, Finset.mem_union]; left; left
    exact Finset.mem_filter.2 ⟨hI, h6, a, c, hg⟩
  · push Not at hg
    obtain ⟨j, hj1, hj2, hj⟩ := hg
    rcases a.eq_two_or_odd' with h | h
    · subst h; norm_num at c
    have hp2 := a.two_le
    have hp3 : p ≠ 3 := by rintro rfl; norm_num at c
    have hjo : ¬ Even (p+j) := fun he => by have := (hj.even_iff).1 he; omega
    have hj24 : j = 2 ∨ j = 4 := by
      rcases Nat.even_or_odd j with hje | hje
      · obtain ⟨r, hr⟩ := hje; omega
      · exact absurd (h.add_odd hje) hjo
    rw [Finset.mem_union, Finset.mem_union]
    rcases hj24 with rfl | rfl
    · left; right; exact Finset.mem_filter.2 ⟨hI, a, hj, c⟩
    · right; exact Finset.mem_filter.2 ⟨hI, a, hj, c⟩


end OMA.Tr

open OMA.Tr Filter Topology in
lemma Tc_tendsto (a : ℕ) (ha : a = 2 ∨ a = 4) :
    Tendsto (fun X => Tc a X / OMA.S_mo_217526.scale X) atTop (𝓝 0) := by
  have hY : Tendsto (fun X => ((Yf X : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp Yf_tendsto
  have hB : Tendsto (fun X => 1769472000 / Real.log (Yf X) + 524288 / (Yf X : ℝ)) atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := (1769472000:ℝ))).div_atTop (Real.tendsto_log_atTop.comp hY)
    have h2 := (tendsto_const_nhds (x := (524288:ℝ))).div_atTop hY
    simpa using this.add h2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB
  · exact Eventually.of_forall fun X => div_nonneg (Nat.cast_nonneg _)
      (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  · filter_upwards [Yf_tendsto.eventually_ge_atTop 900] with X hX
    exact ratio_bound a X ha hX

open OMA.Tr Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_217526.main := by
  intro A hA h2 h6
  open OMA.S_mo_217526 in
  have hE : Tendsto (fun X => (pairs 6 X - gaps 6 X) / scale X) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (Tc_tendsto 2 (Or.inl rfl)).add (Tc_tendsto 4 (Or.inr rfl)))
    · exact Eventually.of_forall fun X => div_nonneg (sub_nonneg.2 (gaps6_le X))
        (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
    · exact Eventually.of_forall fun X => by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by linarith [key6 X])
          (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  have hlim : Tendsto (fun X => (pairs 6 X / scale X - (pairs 6 X - gaps 6 X) / scale X) /
      (pairs 2 X / scale X)) atTop (𝓝 ((2*A - 0) / A)) :=
    (h6.sub hE).div h2 hA.ne'
  rw [show (2*A - 0)/A = 2 by field_simp; ring] at hlim
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop 2] with X hX
  have hs : scale X ≠ 0 := by
    unfold scale
    have hX1 : (1:ℝ) < X := by exact_mod_cast hX
    have := Real.log_pos hX1
    positivity
  rw [gaps2_eq]
  rw [← sub_div, div_div_div_cancel_right₀ hs]
  ring_nf
