import OMAReductions.R_Erdos734_erdos_734_R1_H2_R1
import Mathlib

/-!
# Exact-size restriction and binomial moments

The factorial-moment argument follows Cinna Davis's
[restriction theorem](https://itsdavis.com/solved-conjectures/results/erdos-block-size-multiplicity/restriction/)
and [square-window estimate](https://itsdavis.com/solved-conjectures/results/erdos-block-size-multiplicity/windows/).
-/

open Finset

namespace Erdos734Restriction

noncomputable section

private def mass (p : ℝ) (l a : ℕ) : ℝ :=
  (l.choose a : ℝ) * p ^ a * (1 - p) ^ (l - a)

private def weight {α : Type*} (p : ℝ) (U S : Finset α) : ℝ :=
  p ^ S.card * (1 - p) ^ (U.card - S.card)

private theorem weight_nonneg {α : Type*} {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1)
    (U S : Finset α) : 0 ≤ weight p U S := by
  unfold weight
  positivity

private theorem mass_nonneg {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (l a : ℕ) :
    0 ≤ mass p l a := by
  unfold mass
  positivity

private theorem weight_total {α : Type*} [DecidableEq α] (p : ℝ) (U : Finset α) :
    ∑ S ∈ U.powerset, weight p U S = 1 := by
  calc
    _ = ∑ S ∈ U.powerset, (∏ _x ∈ S, p) * ∏ _x ∈ U \ S, (1 - p) := by
      apply sum_congr rfl
      intro S hS
      simp [weight, card_sdiff_of_subset (mem_powerset.mp hS)]
    _ = ∏ _x ∈ U, (p + (1 - p)) := (prod_add _ _ _).symm
    _ = 1 := by simp

private theorem weight_exact {α : Type*} [DecidableEq α] (p : ℝ) (U : Finset α) (a : ℕ) :
    (∑ S ∈ U.powerset, weight p U S * (if S.card = a then 1 else 0)) = mass p U.card a := by
  simp_rw [mul_ite, mul_one, mul_zero]
  rw [← sum_filter, ← powersetCard_eq_filter]
  rw [sum_congr rfl (fun S hS => show weight p U S = p ^ a * (1 - p) ^ (U.card - a) by
    rw [weight, (mem_powersetCard.mp hS).2])]
  simp [mass, mul_assoc]

private theorem weight_split {α : Type*} [DecidableEq α] (p : ℝ)
    {U V : Finset α} (hd : Disjoint U V) (f : Finset α → ℝ) :
    (∑ S ∈ (U ∪ V).powerset, weight p (U ∪ V) S * f S) =
      ∑ A ∈ U.powerset, weight p U A * ∑ B ∈ V.powerset, weight p V B * f (A ∪ B) := by
  classical
  simp_rw [mul_sum]
  have hr :
      (∑ A ∈ U.powerset, ∑ B ∈ V.powerset, weight p U A * (weight p V B * f (A ∪ B))) =
        ∑ z ∈ U.powerset ×ˢ V.powerset, weight p U z.1 * (weight p V z.2 * f (z.1 ∪ z.2)) :=
    (sum_product U.powerset V.powerset (fun z => weight p U z.1 * (weight p V z.2 * f (z.1 ∪ z.2)))).symm
  rw [hr]
  refine sum_bij' (fun S _ => (S ∩ U, S ∩ V)) (fun z _ => z.1 ∪ z.2) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
      mem_powerset.mpr inter_subset_right⟩
  · intro z hz
    obtain ⟨ha, hb⟩ := mem_product.mp hz
    exact mem_powerset.mpr (union_subset_union (mem_powerset.mp ha) (mem_powerset.mp hb))
  · intro S hS
    rw [← inter_union_distrib_left, inter_eq_left.mpr (mem_powerset.mp hS)]
  · rintro ⟨A, B⟩ hz
    obtain ⟨ha, hb⟩ := mem_product.mp hz
    have hA := mem_powerset.mp ha
    have hB := mem_powerset.mp hb
    have hBU : Disjoint B U := hd.symm.mono_left hB
    have hAV : Disjoint A V := hd.mono_left hA
    simp [union_inter_distrib_right, inter_eq_left.mpr hA, inter_eq_left.mpr hB,
      disjoint_iff_inter_eq_empty.mp hBU, disjoint_iff_inter_eq_empty.mp hAV]
  · intro S hS
    have hA := card_le_card (inter_subset_right : S ∩ U ⊆ U)
    have hB := card_le_card (inter_subset_right : S ∩ V ⊆ V)
    have disj : Disjoint (S ∩ U) (S ∩ V) := hd.mono inter_subset_right inter_subset_right
    have eq : S = (S ∩ U) ∪ (S ∩ V) := by
      rw [← inter_union_distrib_left, inter_eq_left.mpr (mem_powerset.mp hS)]
    have hc : S.card = (S ∩ U).card + (S ∩ V).card := by
      conv_lhs => rw [eq]
      exact card_union_of_disjoint disj
    have hsub : (U ∪ V).card - S.card =
        (U.card - (S ∩ U).card) + (V.card - (S ∩ V).card) := by
      rw [card_union_of_disjoint hd]
      omega
    dsimp only
    rw [← eq]
    unfold weight
    rw [hsub, hc, pow_add, pow_add]
    ring

private theorem mass_le_one {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (l a : ℕ) :
    mass p l a ≤ 1 := by
  let U : Finset (Fin l) := univ
  have hU : U.card = l := by simp [U]
  rw [← hU, ← weight_exact]
  calc
    _ ≤ ∑ S ∈ U.powerset, weight p U S := sum_le_sum fun S _ =>
      mul_le_of_le_one_right (weight_nonneg hp hq _ _) (by split <;> norm_num)
    _ = 1 := weight_total p U

private theorem weight_card_filter {α : Type*} [DecidableEq α] (p : ℝ)
    (U : Finset α) (n : ℕ) (Q : Finset α → Prop) [DecidablePred Q] :
    (∑ S ∈ U.powerset, weight p U S * (if S.card = n ∧ Q S then 1 else 0)) =
      ((U.powersetCard n).filter Q).card * (p ^ n * (1 - p) ^ (U.card - n)) := by
  simp_rw [mul_ite, mul_one, mul_zero]
  rw [← sum_filter]
  have heq : U.powerset.filter (fun S => S.card = n ∧ Q S) = (U.powersetCard n).filter Q := by
    rw [powersetCard_eq_filter, filter_filter]
  rw [heq]
  rw [sum_congr rfl (fun S hS => show weight p U S = p ^ n * (1 - p) ^ (U.card - n) by
    rw [weight, (mem_powersetCard.mp (mem_filter.mp hS).1).2])]
  simp

open Real

/-- Stirling's formula at the mean, with the exponential factors canceled. -/
private theorem central_identity (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    let l := a + b
    mass ((a : ℝ) / l) l a *
      (Stirling.stirlingSeq a * sqrt (2 * a)) * (Stirling.stirlingSeq b * sqrt (2 * b)) =
        Stirling.stirlingSeq l * sqrt (2 * l) := by
  dsimp only
  let l := a + b
  change mass ((a : ℝ) / l) l a * _ * _ = Stirling.stirlingSeq l * _
  have hl : (l : ℝ) ≠ 0 := by positivity
  have he : exp 1 ≠ 0 := (exp_pos _).ne'
  have scale (x : ℕ) (hx : 0 < x) :
      Stirling.stirlingSeq x * sqrt (2 * (x : ℝ)) * ((x : ℝ) / l) ^ x =
        (x.factorial : ℝ) * (exp 1 / l) ^ x := by
    have hxp : (0 : ℝ) < x := by exact_mod_cast hx
    have heq : ((x : ℝ) / l) = ((x : ℝ) / exp 1) * (exp 1 / l) := by
      field_simp
    rw [Stirling.stirlingSeq, heq, mul_pow]
    field_simp
  have hb' : (1 : ℝ) - (a : ℝ) / l = (b : ℝ) / l := by
    field_simp
    simp [l]
  have hsub : l - a = b := by omega
  have hc : (l.choose a : ℝ) * (a.factorial : ℝ) * (b.factorial : ℝ) = l.factorial := by
    have hh := Nat.choose_mul_factorial_mul_factorial (n := l) (k := a) (by omega)
    rw [hsub] at hh
    exact_mod_cast hh
  calc
    _ = (l.choose a : ℝ) *
        (Stirling.stirlingSeq a * sqrt (2 * a) * ((a : ℝ) / l) ^ a) *
        (Stirling.stirlingSeq b * sqrt (2 * b) * ((b : ℝ) / l) ^ b) := by
      rw [mass, hb', hsub]
      ring
    _ = (l.factorial : ℝ) * (exp 1 / l) ^ l := by
      rw [scale a ha, scale b hb, pow_add, ← hc]
      ring
    _ = _ := by
      rw [← scale l (by omega), div_self hl, one_pow, mul_one]

private theorem central_bounds :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ a b : ℕ, 0 < a → 0 < b →
      c * sqrt ((a + b : ℕ) : ℝ) ≤ mass ((a : ℝ) / (a + b : ℕ)) (a + b) a * (sqrt a * sqrt b) ∧
      mass ((a : ℝ) / (a + b : ℕ)) (a + b) a * (sqrt a * sqrt b) ≤ C * sqrt ((a + b : ℕ) : ℝ) := by
  obtain ⟨d, hd, hlow⟩ := Stirling.stirlingSeq'_bounded_by_pos_constant
  let D := Stirling.stirlingSeq 1
  have hD : 0 < D := Stirling.stirlingSeq'_pos 0
  have lower (x : ℕ) (hx : 0 < x) : d ≤ Stirling.stirlingSeq x := by
    obtain ⟨y, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hx.ne'
    exact hlow y
  have upper (x : ℕ) (hx : 0 < x) : Stirling.stirlingSeq x ≤ D := by
    obtain ⟨y, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hx.ne'
    exact Stirling.stirlingSeq'_antitone (Nat.zero_le y)
  refine ⟨d / (sqrt 2 * D^2), D / (sqrt 2 * d^2), by positivity, by positivity, ?_⟩
  intro a b ha hb
  let l := a + b
  let M := mass ((a : ℝ) / l) l a * (sqrt a * sqrt b)
  have hl : 0 < l := by omega
  have hp : (0 : ℝ) ≤ a / l := by positivity
  have hp' : (a : ℝ) / l ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.le_add_right a b)
  have hm : 0 ≤ M := mul_nonneg (mass_nonneg hp hp' _ _) (by positivity)
  have htwo : sqrt (2 : ℝ) ^ 2 = 2 := sq_sqrt (by norm_num)
  have id := central_identity a b ha hb
  change mass ((a : ℝ) / l) l a * _ * _ = Stirling.stirlingSeq l * _ at id
  simp only [sqrt_mul (show (0 : ℝ) ≤ 2 by norm_num)] at id
  have heq : M * (sqrt 2 * (Stirling.stirlingSeq a * Stirling.stirlingSeq b)) =
      Stirling.stirlingSeq l * sqrt l := by
    apply mul_left_cancel₀ (a := sqrt (2 : ℝ)) (by positivity)
    calc
      _ = mass ((a : ℝ) / l) l a * (Stirling.stirlingSeq a * (sqrt 2 * sqrt a)) *
          (Stirling.stirlingSeq b * (sqrt 2 * sqrt b)) := by dsimp [M]; ring
      _ = _ := by rw [id]; ring
  change _ ≤ M ∧ M ≤ _
  refine ⟨?_, ?_⟩
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    calc
      _ ≤ Stirling.stirlingSeq l * sqrt l := mul_le_mul_of_nonneg_right (lower l hl) (by positivity)
      _ = M * (sqrt 2 * (Stirling.stirlingSeq a * Stirling.stirlingSeq b)) := heq.symm
      _ ≤ _ := by
        rw [sq]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul (upper a ha) (upper b hb) (hd.le.trans (lower b hb)) hD.le)
            (by positivity)) hm
  · rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    calc
      _ ≤ M * (sqrt 2 * (Stirling.stirlingSeq a * Stirling.stirlingSeq b)) := by
        rw [sq]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul (lower a ha) (lower b hb) hd.le (hd.le.trans (lower a ha)))
            (by positivity)) hm
      _ = Stirling.stirlingSeq l * sqrt l := heq
      _ ≤ _ := mul_le_mul_of_nonneg_right (upper l hl) (by positivity)

private theorem power_tilt (x L : ℝ) (hx : 0 ≤ x) (hL : 0 < L) (a : ℕ) :
    x ^ a ≤ ((a : ℝ) / L) ^ a * exp (2 * sqrt a * (sqrt (x * L) - sqrt a)) := by
  by_cases ha : a = 0
  · simp [ha]
  have ha' : (0 : ℝ) < a := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha)
  let r := sqrt (x * L) / sqrt (a : ℝ)
  have hr : 0 ≤ r := by positivity
  have ha2 := sq_sqrt ha'.le
  have hx2 := sq_sqrt (mul_nonneg hx hL.le)
  have h1 : x = (a : ℝ) / L * r ^ 2 := by
    dsimp [r]
    rw [div_pow, hx2, ha2]
    field_simp
  have h2 : r ≤ exp (r - 1) := by linarith [add_one_le_exp (r - 1)]
  have he : (2 * a : ℝ) * (r - 1) = 2 * sqrt a * (sqrt (x * L) - sqrt a) := by
    dsimp [r]
    field_simp
    nlinarith only [ha2, congrArg (fun z : ℝ => z * sqrt (x * L)) ha2,
      congrArg (fun z : ℝ => z * sqrt (a : ℝ)) ha2]
  calc
    _ = ((a : ℝ) / L) ^ a * (r ^ a) ^ 2 := by
      conv_lhs => rw [h1, mul_pow, ← pow_mul, Nat.mul_comm, pow_mul]
    _ ≤ ((a : ℝ) / L) ^ a * ((exp (r - 1)) ^ a) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg hr _) (pow_le_pow_left₀ hr h2 _) _) (by positivity)
    _ = _ := by
      rw [← exp_nat_mul, ← exp_nat_mul, ← he]
      push_cast
      congr 2
      ring

/-- Changing the parameter from the empirical density gives exponential decay away from the mean. -/
private theorem mass_tilt {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) {l a : ℕ} (hl : 0 < l) (ha : a ≤ l) :
    mass p l a ≤ mass ((a : ℝ) / l) l a * exp (-((a : ℝ) - p * l)^2 / (4 * l)) := by
  let b := l - a
  have hEq : (a : ℝ) + b = l := by exact_mod_cast Nat.add_sub_of_le ha
  have hl' : (0 : ℝ) < l := by positivity
  have hq' : 0 ≤ 1 - p := sub_nonneg.mpr hq
  have hb : (1 : ℝ) - (a : ℝ) / l = (b : ℝ) / l := by
    field_simp
    linarith
  have eq1 := sq_sqrt (show (0 : ℝ) ≤ a by positivity)
  have eq2 := sq_sqrt (show (0 : ℝ) ≤ b by positivity)
  have eq3 := sq_sqrt (mul_nonneg hp hl'.le)
  have eq4 := sq_sqrt (mul_nonneg hq' hl'.le)
  have rootA : sqrt (a : ℝ) ≤ sqrt l := sqrt_le_sqrt (by exact_mod_cast ha)
  have rootP : sqrt (p * l) ≤ sqrt l := sqrt_le_sqrt (mul_le_of_le_one_left hl'.le hq)
  have sumSq : (sqrt (a : ℝ) + sqrt (p * l))^2 ≤ 4 * (l : ℝ) := by
    have hh := pow_le_pow_left₀ (show 0 ≤ sqrt (a : ℝ) + sqrt (p * l) by positivity)
      (show sqrt (a : ℝ) + sqrt (p * l) ≤ 2 * sqrt l by linarith) 2
    nlinarith only [hh, sq_sqrt hl'.le]
  have delta : ((a : ℝ) - p*l)^2 / (4*l) ≤ (sqrt (a : ℝ) - sqrt (p*l))^2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    calc
      _ = (sqrt (a : ℝ) - sqrt (p*l))^2 * (sqrt (a : ℝ) + sqrt (p*l))^2 := by
        rw [← mul_pow]
        congr 1
        nlinarith only [eq1, eq3]
      _ ≤ _ := mul_le_mul_of_nonneg_left sumSq (sq_nonneg _)
  have expLe : 2 * sqrt a * (sqrt (p*l) - sqrt a) +
      2 * sqrt b * (sqrt ((1-p)*l) - sqrt b) ≤ -((a : ℝ) - p*l)^2 / (4*l) := by
    rw [neg_div]
    nlinarith only [delta, hEq, eq1, eq2, eq3, eq4, sq_nonneg (sqrt (b : ℝ) - sqrt ((1-p)*l))]
  have h1 := power_tilt p l hp hl' a
  have h2 := power_tilt (1-p) l hq' hl' b
  unfold mass
  rw [hb]
  change ((l.choose a : ℝ) * p ^ a * (1 - p) ^ b) ≤ _
  calc
    _ = (l.choose a : ℝ) * (p ^ a * (1-p)^b) := by ring
    _ ≤ (l.choose a : ℝ) * ((((a : ℝ) / l)^a * exp (2 * sqrt a * (sqrt (p*l) - sqrt a))) *
        (((b : ℝ) / l)^b * exp (2 * sqrt b * (sqrt ((1-p)*l) - sqrt b)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (by positivity) (by positivity)) (by positivity)
    _ = (l.choose a : ℝ) * ((a : ℝ) / l)^a * ((b : ℝ) / l)^b *
        exp (2 * sqrt a * (sqrt (p*l) - sqrt a) + 2 * sqrt b * (sqrt ((1-p)*l) - sqrt b)) := by
      rw [exp_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr expLe) (by positivity)

private theorem mass_bounds (e : ℝ) (he : 0 < e) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      (∀ v n : ℕ, 0 < n → n < v →
        c / sqrt ((v : ℝ) + 1) ≤ mass ((n : ℝ) / v) v n) ∧
      (∀ p : ℝ, e ≤ p → p ≤ 1 - e → ∀ l a : ℕ,
        mass p l a ≤ C / (sqrt ((l : ℝ) + 1) * (1 + ((a : ℝ) - p*l)^2 / (l + 1)))) := by
  obtain ⟨c, K, hc, hK, central⟩ := central_bounds
  let M := 1 + max (4 * K / e) (32 / e^2)
  have hM : 1 ≤ M := by
    exact le_add_of_nonneg_right ((show 0 ≤ 4*K/e by positivity).trans (le_max_left _ _))
  refine ⟨c, 8*M, hc, by positivity, ?_, ?_⟩
  · intro v n hn hnv
    let b := v - n
    have hnv' : n + b = v := Nat.add_sub_of_le hnv.le
    have hb : 0 < b := by omega
    have h := (central n b hn hb).1
    rw [hnv'] at h
    let p : ℝ := n / v
    have hv : 0 < (v : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm := mass_nonneg (p := p) (show 0 ≤ p by dsimp [p]; positivity)
      ((div_le_one hv).mpr (by exact_mod_cast hnv.le)) v n
    have hs : sqrt (n : ℝ) * sqrt (b : ℝ) ≤ v := by
      have hh := mul_le_mul (sqrt_le_sqrt (show (n : ℝ) ≤ v by exact_mod_cast hnv.le))
        (sqrt_le_sqrt (show (b : ℝ) ≤ v by exact_mod_cast Nat.sub_le v n))
        (sqrt_nonneg _) (sqrt_nonneg _)
      simpa only [mul_self_sqrt (Nat.cast_nonneg v)] using hh
    have huv : c * sqrt (v : ℝ) ≤ mass p v n * (sqrt (v : ℝ) * sqrt v) := by
      rw [mul_self_sqrt (Nat.cast_nonneg v)]
      exact h.trans (mul_le_mul_of_nonneg_left hs hm)
    apply (div_le_iff₀ (by positivity : 0 < sqrt ((v : ℝ) + 1))).mpr
    calc
      c ≤ mass p v n * sqrt v := by
        apply le_of_mul_le_mul_right _ (show 0 < sqrt (v : ℝ) by positivity)
        simpa only [mul_assoc] using huv
      _ ≤ _ := mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by linarith)) hm
  · intro p hp hq l a
    have hp0 : 0 ≤ p := he.le.trans hp
    have hq0 : p ≤ 1 := by linarith
    have hdpos : 0 < sqrt ((l : ℝ) + 1) * (1 + ((a : ℝ) - p*l)^2 / (l+1)) := by positivity
    apply (le_div_iff₀ hdpos).mpr
    by_cases ha : a ≤ l
    swap
    · simp [mass, Nat.choose_eq_zero_of_lt (by omega : l < a)]
      positivity
    by_cases hl : l = 0
    · have ha' : a = 0 := by omega
      simp [hl, ha', mass]
      linarith
    have hl' : 0 < (l : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hl)
    have hl1 : 1 ≤ (l : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hl
    let b := l - a
    let d := (a : ℝ) - p*l
    let x := d^2 / (4*l)
    let r : ℝ := a / l
    have hb : a + b = l := Nat.add_sub_of_le ha
    have hb' : (a : ℝ) + b = l := by exact_mod_cast hb
    have hr0 : 0 ≤ r := by positivity
    have hr1 : r ≤ 1 := (div_le_one hl').mpr (by exact_mod_cast ha)
    have hmass := mass_nonneg hr0 hr1 l a
    have hx : 0 ≤ x := by positivity
    have hxEq : d^2 = x * (4*l) := (div_mul_cancel₀ _ (by positivity)).symm
    have ht := mass_tilt hp0 hq0 (Nat.pos_of_ne_zero hl) ha
    rw [neg_div] at ht
    change mass p l a ≤ mass r l a * exp (-x) at ht
    have hdev : 1 + d^2 / ((l : ℝ)+1) ≤ 8 * (1 + x/2) := by
      have heq : d^2 / (l : ℝ) = 4*x := by rw [hxEq]; field_simp
      have hh := div_le_div_of_nonneg_left (sq_nonneg d) hl' (show (l : ℝ) ≤ l+1 by linarith)
      rw [heq] at hh
      calc
        _ ≤ 1 + 4*x := add_le_add le_rfl hh
        _ ≤ _ := by linarith only
    have hexp : (1 + x/2)^2 ≤ exp x := by
      have he : 1 + x/2 ≤ exp (x/2) := by rw [add_comm]; exact add_one_le_exp (x/2)
      have hh := pow_le_pow_left₀ (show 0 ≤ 1+x/2 by positivity) he 2
      rw [sq (exp _), ← exp_add, show x/2 + x/2 = x by ring] at hh
      exact hh
    have hm : mass r l a * sqrt ((l : ℝ) + 1) ≤ M * (1 + x/2) := by
      by_cases hnear : e*l/2 ≤ (a : ℝ) ∧ e*l/2 ≤ (b : ℝ)
      · have ha' : 0 < a := Nat.cast_pos.mp ((by positivity : 0 < e*(l : ℝ)/2).trans_le hnear.1)
        have hb0 : 0 < b := Nat.cast_pos.mp ((by positivity : 0 < e*(l : ℝ)/2).trans_le hnear.2)
        have h := (central a b ha' hb0).2
        rw [hb] at h
        have hprod : e*l/2 ≤ sqrt (a : ℝ) * sqrt (b : ℝ) := by
          calc
            _ = sqrt (e*l/2) * sqrt (e*l/2) := (mul_self_sqrt (by positivity)).symm
            _ ≤ _ := mul_le_mul (sqrt_le_sqrt hnear.1) (sqrt_le_sqrt hnear.2)
              (sqrt_nonneg _) (sqrt_nonneg _)
        have hs : sqrt ((l : ℝ) + 1) ≤ 2 * sqrt l := by
          have hh := sqrt_le_sqrt (show (l : ℝ) + 1 ≤ 4*l by linarith)
          rw [sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show sqrt (4 : ℝ) = 2 by norm_num] at hh
          exact hh
        have hscaled : mass r l a * (e * (l : ℝ)/2) ≤ K * sqrt l :=
          (mul_le_mul_of_nonneg_left hprod hmass).trans h
        have hcancel : mass r l a * sqrt l ≤ 2*K/e := by
          have hsqrt : 0 < sqrt (l : ℝ) := sqrt_pos.2 hl'
          rw [le_div_iff₀ he]
          apply le_of_mul_le_mul_right _ hsqrt
          rw [show (mass r l a * sqrt l * e) * sqrt l = mass r l a * (e * (sqrt l)^2) by ring,
            sq_sqrt hl'.le]
          linarith
        calc
          _ ≤ 2 * (mass r l a * sqrt l) := by
            rw [mul_left_comm]
            exact mul_le_mul_of_nonneg_left hs hmass
          _ ≤ 2 * (2*K/e) := mul_le_mul_of_nonneg_left hcancel (by norm_num)
          _ = 4*K/e := by ring
          _ ≤ M := by
            have hh := le_max_left (4*K/e) (32/e^2)
            dsimp [M]
            linarith
          _ ≤ _ := by nlinarith only [hM, hx, mul_nonneg (show 0 ≤ M by positivity) hx]
      · have hd : (e*l/2)^2 ≤ d^2 := by
          by_cases hA : e*l/2 ≤ (a : ℝ)
          · have hB : (b : ℝ) < e*l/2 := lt_of_not_ge (fun h => hnear ⟨hA,h⟩)
            have hh := mul_le_mul_of_nonneg_right (show p ≤ 1 - e by exact hq) hl'.le
            apply pow_le_pow_left₀ (by positivity)
            dsimp [d]
            linarith
          · have hh := mul_le_mul_of_nonneg_right hp hl'.le
            have ht : e*l/2 ≤ -d := by dsimp [d]; linarith only [lt_of_not_ge hA, hh]
            simpa using pow_le_pow_left₀ (show 0 ≤ e*l/2 by positivity) ht 2
        have hxl : (l : ℝ) ≤ (16 / e^2) * x := by
          have hh : e^2 * (l : ℝ) ≤ 16*x := by
            apply le_of_mul_le_mul_right _ hl'
            rw [hxEq] at hd
            nlinarith only [hd]
          rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos he)]
          linarith
        have hs : sqrt ((l : ℝ) + 1) ≤ (l : ℝ) + 1 := by
          apply (sqrt_le_iff).mpr
          exact ⟨by positivity, by nlinarith only [hl1, sq_nonneg (l : ℝ)]⟩
        have hm' : 1 + (32 / e^2) ≤ M := add_le_add le_rfl (le_max_right _ _)
        calc
          _ ≤ sqrt ((l : ℝ) + 1) := mul_le_of_le_one_left (by positivity) (mass_le_one hr0 hr1 _ _)
          _ ≤ 1 + (16 / e^2) * x := by linarith
          _ ≤ M * (1 + x/2) := by
            calc
              _ ≤ (1 + 32/e^2) * (1+x/2) := by
                apply sub_nonneg.mp
                calc
                  _ = 32/e^2 + x/2 := by ring
                  _ ≥ 0 := by positivity
              _ ≤ _ := mul_le_mul_of_nonneg_right hm' (by positivity)
    calc
      _ ≤ (mass r l a * exp (-x)) * (sqrt ((l : ℝ)+1) * (1+d^2/(l+1))) :=
        mul_le_mul_of_nonneg_right ht hdpos.le
      _ = (mass r l a * sqrt ((l : ℝ)+1)) * (1+d^2/(l+1)) * exp (-x) := by ring
      _ ≤ (M * (1+x/2)) * (8 * (1+x/2)) * exp (-x) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul hm hdev (by positivity) (by positivity)) (by positivity)
      _ = (8*M) * ((1+x/2)^2 * exp (-x)) := by ring
      _ ≤ (8*M) * (exp x * exp (-x)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp (by positivity)) (by positivity)
      _ = _ := by rw [← exp_add]; simp

/-- Sampling independently on disjoint sets factors the exact intersection counts. -/
private theorem weight_disjoint {α β : Type*} [DecidableEq α] [DecidableEq β]
    (p : ℝ) (D : Finset α) (T : Finset β) (F : β → Finset α) (a : β → ℕ)
    (hD : ∀ B ∈ T, F B ⊆ D) (hd : (T : Set β).PairwiseDisjoint F) :
    (∑ S ∈ D.powerset, weight p D S * (if ∀ B ∈ T, (F B ∩ S).card = a B then 1 else 0)) =
      ∏ B ∈ T, mass p (F B).card (a B) := by
  classical
  induction T using Finset.induction_on generalizing D with
  | empty => simpa using weight_total p D
  | @insert b T hb ih =>
    let U := F b
    let V := D \ U
    have hu : U ⊆ D := hD b (mem_insert_self _ _)
    have hUV : U ∪ V = D := union_sdiff_of_subset hu
    have disj : Disjoint U V := disjoint_sdiff_self_right
    have hT : ∀ B ∈ T, F B ⊆ V := by
      intro B hB x hx
      refine mem_sdiff.mpr ⟨hD B (mem_insert_of_mem hB) hx, ?_⟩
      have ne : B ≠ b := fun he => hb (he ▸ hB)
      exact fun h => (disjoint_left.mp (hd (mem_insert_of_mem hB : B ∈ insert b T)
        (mem_insert_self b T) ne)) hx h
    have hdT : (T : Set β).PairwiseDisjoint F := by
      intro B hB C hC ne
      exact hd (mem_insert_of_mem hB) (mem_insert_of_mem hC) ne
    have hh := weight_split p disj
      (fun S => if ∀ B ∈ insert b T, (F B ∩ S).card = a B then 1 else 0)
    rw [hUV] at hh
    rw [hh, prod_insert hb, ← ih V hT hdT, ← weight_exact]
    rw [sum_mul]
    apply sum_congr rfl
    intro X hX
    rw [mul_assoc]
    congr 1
    conv_rhs => rw [mul_sum]
    apply sum_congr rfl
    intro Y hY
    have hX' := mem_powerset.mp hX
    have hY' := mem_powerset.mp hY
    have h1 : F b ∩ (X ∪ Y) = X := by
      rw [inter_union_distrib_left, inter_eq_right.mpr hX',
        disjoint_iff_inter_eq_empty.mp (disj.mono_right hY'), union_empty]
    have h2 (B) (hB : B ∈ T) : F B ∩ (X ∪ Y) = F B ∩ Y := by
      rw [inter_union_distrib_left,
        disjoint_iff_inter_eq_empty.mp (disj.symm.mono (hT B hB) hX'), empty_union]
    have heq : (∀ B ∈ insert b T, (F B ∩ (X ∪ Y)).card = a B) ↔
        X.card = a b ∧ ∀ B ∈ T, (F B ∩ Y).card = a B := by
      simp only [forall_mem_insert, h1]
      exact and_congr_right (fun _ => forall₂_congr fun B hB => by rw [h2 B hB])
    rw [if_congr heq rfl rfl]
    by_cases h : X.card = a b <;> simp [h]

private theorem weighted_exact_le {α : Type*} [DecidableEq α] {p : ℝ}
    (hp : 0 ≤ p) (hq : p ≤ 1) {U V : Finset α} (hd : Disjoint U V) (n : ℕ)
    (Q : Finset α → Prop) [DecidablePred Q]
    (locality : ∀ X ⊆ U, ∀ Y ⊆ V, Q (X ∪ Y) ↔ Q X)
    (d : ℝ) (hd' : ∀ a, mass p V.card a ≤ d) :
    (((U ∪ V).powersetCard n).filter Q).card *
        (p^n * (1-p)^((U ∪ V).card - n)) ≤
      d * ∑ X ∈ U.powerset, weight p U X * (if Q X then 1 else 0) := by
  classical
  rw [← weight_card_filter, weight_split p hd, mul_sum]
  apply sum_le_sum
  intro X hX
  have hx := mem_powerset.mp hX
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (weight_nonneg hp hq _ _)
  by_cases hQ : Q X
  · rw [if_pos hQ, mul_one]
    calc
      _ ≤ ∑ Y ∈ V.powerset, weight p V Y * (if Y.card = n-X.card then 1 else 0) := by
        apply sum_le_sum
        intro Y hY
        apply mul_le_mul_of_nonneg_left _ (weight_nonneg hp hq _ _)
        have h := (locality X hx Y (mem_powerset.mp hY)).mpr hQ
        simp only [h, and_true]
        split_ifs with h1 h2
        · exact le_rfl
        · rw [card_union_of_disjoint (hd.mono hx (mem_powerset.mp hY))] at h1
          omega
        · norm_num
        · exact le_rfl
      _ = mass p V.card (n - X.card) := weight_exact p V _
      _ ≤ _ := hd' _
  · rw [if_neg hQ, mul_zero]
    apply le_of_eq
    apply sum_eq_zero
    intro Y hY
    have h : ¬Q (X ∪ Y) := fun h => hQ ((locality X hx Y (mem_powerset.mp hY)).mp h)
    simp [h]

private theorem weighted_hits_le {v : ℕ} {H : Finset (Finset (Fin v))}
    (hd : H.IsPairwiseBalancedDesign) (T : Finset (Finset (Fin v))) (hT : T ⊆ H)
    {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (t : ℕ) (w : Finset (Fin v) → ℝ)
    (hw : ∀ B ∈ T, 0 ≤ w B) (hMass : ∀ B ∈ T, ∀ j ≤ min T.card B.card, j ≤ t →
      mass p (B.card - min T.card B.card) (t-j) ≤ w B) :
    let U := T.biUnion id
    (∑ S ∈ U.powerset, weight p U S * (if ∀ B ∈ T, (B ∩ S).card = t then 1 else 0)) ≤
      ∏ B ∈ T, w B := by
  classical
  dsimp only
  let U := T.biUnion id
  obtain ⟨E, hE, hExp, hDisj⟩ := DesignRestriction.expose_tuple hd T hT
  let D := U \ E
  have hED : E ∪ D = U := union_sdiff_of_subset hE
  have disj : Disjoint E D := disjoint_sdiff_self_right
  have hBD : ∀ B ∈ T, B \ E ⊆ D := fun B hB =>
    sdiff_subset_sdiff (subset_biUnion_of_mem id hB) Subset.rfl
  have hs := weight_split p disj (fun S => if ∀ B ∈ T, (B ∩ S).card = t then 1 else 0)
  rw [hED] at hs
  change (∑ S ∈ U.powerset, _) ≤ _
  have hprod : (∑ X ∈ E.powerset, weight p E X * ∏ B ∈ T, w B) = ∏ B ∈ T, w B := by
    rw [← sum_mul, weight_total, one_mul]
  rw [hs, ← hprod]
  apply sum_le_sum
  intro X hX
  apply mul_le_mul_of_nonneg_left _ (weight_nonneg hp hq _ _)
  let a := fun B : Finset (Fin v) => (B ∩ X).card
  have heq (B : Finset (Fin v)) {Y : Finset (Fin v)} (hY : Y ⊆ D) :
      (B ∩ (X ∪ Y)).card = a B + ((B \ E) ∩ Y).card := by
    have haux : B ∩ Y = (B \ E) ∩ Y := by
      ext z
      simp only [mem_inter, mem_sdiff]
      exact ⟨fun h => ⟨⟨h.1, (mem_sdiff.mp (hY h.2)).2⟩, h.2⟩,
        fun h => ⟨h.1.1, h.2⟩⟩
    rw [inter_union_distrib_left, haux, card_union_of_disjoint]
    exact disj.mono (inter_subset_right.trans (mem_powerset.mp hX)) (inter_subset_right.trans hY)
  by_cases hall : ∀ B ∈ T, a B ≤ t
  · calc
      _ = ∑ Y ∈ D.powerset, weight p D Y *
          (if ∀ B ∈ T, ((B \ E) ∩ Y).card = t - a B then 1 else 0) := by
        apply sum_congr rfl
        intro Y hY
        congr 1
        apply if_congr _ rfl rfl
        refine forall₂_congr fun B hB => ?_
        rw [heq B (mem_powerset.mp hY)]
        have hh := hall B hB
        omega
      _ = ∏ B ∈ T, mass p (B \ E).card (t - a B) :=
        by
          refine Eq.trans ?_ (weight_disjoint p D T (fun B => B \ E) (fun B => t - a B) hBD hDisj)
          apply sum_congr rfl
          intro Y hY
          by_cases h : ∀ B ∈ T, ((B \ E) ∩ Y).card = t - a B <;> simp [h]
      _ ≤ _ := prod_le_prod (fun B _ => mass_nonneg hp hq _ _) fun B hB => by
        have hcap : a B ≤ min T.card B.card := by
          rw [← hExp B hB]
          exact card_le_card (inter_subset_inter (Subset.rfl) (mem_powerset.mp hX))
        have hsz : (B \ E).card = B.card - min T.card B.card := by
          have hh := card_sdiff_add_card_inter B E
          rw [hExp B hB] at hh
          omega
        rw [hsz]
        exact hMass B hB (a B) hcap (hall B hB)
  · push Not at hall
    obtain ⟨B,hB,hout⟩ := hall
    have hz : (∑ Y ∈ D.powerset, weight p D Y *
        (if ∀ C ∈ T, (C ∩ (X ∪ Y)).card = t then 1 else 0)) = 0 := by
      apply sum_eq_zero
      intro Y hY
      have hno : ¬ ∀ C ∈ T, (C ∩ (X ∪ Y)).card = t := by
        intro hh
        have eq := hh B hB
        rw [heq B (mem_powerset.mp hY)] at eq
        omega
      simp [hno]
    rw [hz]
    exact prod_nonneg hw

private def windowWeight (K p : ℝ) (t s : ℕ) : ℝ :=
  if s < t then 0 else K / (sqrt s * (1 + (sqrt s - sqrt ((t : ℝ)/p))^2))

private theorem windowWeight_nonneg {K : ℝ} (hK : 0 ≤ K) (p : ℝ) (t s : ℕ) :
    0 ≤ windowWeight K p t s := by
  unfold windowWeight
  split <;> positivity

/-- Revealing at most a constant times the square root of the block size preserves
a summable bound in the square-root coordinate. -/
private theorem windowWeight_bound {e C M : ℝ} (he : 0 < e) (hC : 0 < C)
    (upper : ∀ p : ℝ, e ≤ p → p ≤ 1-e → ∀ l a : ℕ,
      mass p l a ≤ C / (sqrt ((l : ℝ)+1) * (1+((a : ℝ)-p*l)^2/(l+1)))) :
    ∃ K : ℝ, 0 < K ∧ ∀ {p : ℝ}, e ≤ p → p ≤ 1-e → ∀ {t s h j : ℕ},
      1 ≤ t → h ≤ s → (h : ℝ) ≤ M * sqrt s → j ≤ h → j ≤ t →
      mass p (s-h) (t-j) ≤ windowWeight K p t s := by
  let L : ℝ := 1 + 4/e^2 + 2*M^2/e^2
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨C * (sqrt (2+M^2) * L), by positivity, ?_⟩
  intro p hp hq t s h j ht hhs hh hj hjt
  have hp0 : 0 < p := he.trans_le hp
  have hq0 : p ≤ 1 := by linarith
  by_cases hst : s < t
  · have hlt : s - h < t - j := by omega
    simp [windowWeight, hst, mass, Nat.choose_eq_zero_of_lt hlt]
  have hs : (1 : ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
  let l := s-h
  let a := t-j
  let r := sqrt (s : ℝ)
  let x := sqrt ((t : ℝ)/p)
  let d := (a : ℝ)-p*l
  let u := d^2/((l : ℝ)+1)
  let z := (j : ℝ)-p*h
  have hr : r^2 = (s : ℝ) := sq_sqrt (by positivity)
  have hx : x^2 = (t : ℝ)/p := sq_sqrt (by positivity)
  have hlEq : (l : ℝ) + h = s := by exact_mod_cast Nat.sub_add_cancel hhs
  have haEq : (a : ℝ) + j = t := by exact_mod_cast Nat.sub_add_cancel hjt
  have hj' : (j : ℝ) ≤ h := by exact_mod_cast hj
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have huEq : d^2 = u * ((l : ℝ)+1) := (div_mul_cancel₀ _ (by positivity)).symm
  have hmass := mass_nonneg hp0.le hq0 l a
  have hprob := upper p hp hq l a
  change mass p l a ≤ C / (sqrt ((l : ℝ)+1) * (1+u)) at hprob
  have hprob' := (le_div_iff₀ (by positivity : 0 < sqrt ((l : ℝ)+1) * (1+u))).mp hprob
  have hsize : r ≤ sqrt (2+M^2) * sqrt ((l : ℝ)+1) := by
    rw [← sqrt_mul (by positivity : 0 ≤ 2+M^2)]
    apply sqrt_le_sqrt
    nlinarith only [hlEq, hh, hr, sq_nonneg (M-r), show 0 ≤ M^2 * (l : ℝ) by positivity]
  have hz : z^2 ≤ M^2 * (s : ℝ) := by
    have hz' : |z| ≤ h := by
      have hh' := mul_le_of_le_one_left (show 0 ≤ (h : ℝ) by positivity) hq0
      have hh'' : 0 ≤ p * (h : ℝ) := by positivity
      exact abs_le.mpr ⟨by dsimp [z]; linarith, by dsimp [z]; linarith⟩
    have h1 := pow_le_pow_left₀ (abs_nonneg z) hz' 2
    have h2 := pow_le_pow_left₀ (show 0 ≤ (h : ℝ) by positivity) hh 2
    rw [sq_abs] at h1
    rw [mul_pow, hr] at h2
    exact h1.trans h2
  have hdEq : (t : ℝ)-p*s = d+z := by
    dsimp [d,z]
    rw [← haEq, ← hlEq]
    ring
  have hd2 : ((t : ℝ)-p*s)^2 ≤ 2*d^2+2*M^2*s := by
    rw [hdEq]
    nlinarith only [sq_nonneg (d-z), hz]
  have hdelta : e^2 * (s : ℝ) * (r-x)^2 ≤ ((t : ℝ)-p*s)^2 := by
    have hrx : (s : ℝ) ≤ (r+x)^2 := by
      nlinarith only [hr, sq_nonneg x, show 0 ≤ r*x by dsimp [r,x]; positivity]
    calc
      _ ≤ p^2 * (r+x)^2 * (r-x)^2 := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (pow_le_pow_left₀ he.le hp 2) hrx (by positivity) (sq_nonneg _)) (sq_nonneg _)
      _ = (p * (r^2-x^2))^2 := by ring
      _ = _ := by
        rw [hr, hx]
        rw [mul_sub, show p*((t : ℝ)/p) = t by field_simp]
        ring
  have hld : (l : ℝ) + 1 ≤ 2*s := by linarith [show (0 : ℝ) ≤ h by positivity]
  have hcore : e^2*(r-x)^2 ≤ 4*u+2*M^2 := by
    apply le_of_mul_le_mul_right _ (show (0 : ℝ) < s by linarith)
    have hmul := mul_le_mul_of_nonneg_left hld hu
    rw [huEq] at hd2
    nlinarith only [hdelta, hd2, hmul]
  have hpoly : 1+(r-x)^2 ≤ L * (1+u) := by
    have hh := (le_div_iff₀ (sq_pos_of_pos he)).mpr (by nlinarith only [hcore] :
      (r-x)^2*e^2 ≤ 4*u+2*M^2)
    calc
      _ ≤ 1+(4*u+2*M^2)/e^2 := add_le_add le_rfl hh
      _ = 1 + (4/e^2)*u + 2*M^2/e^2 := by ring
      _ ≤ _ := by
        apply sub_nonneg.mp
        calc
          _ = 4/e^2 + u + (2*M^2/e^2)*u := by dsimp [L]; ring
          _ ≥ 0 := by positivity
  rw [windowWeight, if_neg hst]
  change mass p l a ≤ _ / (r * (1+(r-x)^2))
  apply (le_div_iff₀ (by dsimp [r]; positivity)).mpr
  calc
    _ ≤ mass p l a * ((sqrt (2+M^2)*sqrt ((l : ℝ)+1)) * (L*(1+u))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hsize hpoly (by positivity) (by positivity)) hmass
    _ = (mass p l a * (sqrt ((l : ℝ)+1) * (1+u))) * (sqrt (2+M^2)*L) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hprob' (by positivity)

private def kernel (z : ℤ) : ℝ := 1/(1+(z : ℝ)^2)

private theorem kernel_nonneg (z : ℤ) : 0 ≤ kernel z := by unfold kernel; positivity

private theorem kernel_summable : Summable kernel := by
  classical
  have hp : Summable (fun z : ℤ => 1/(z : ℝ)^2) := Real.summable_one_div_int_pow.mpr (by decide)
  have hs : Summable (fun z : ℤ => if z = 0 then (1 : ℝ) else 0) := by
    apply summable_of_hasFiniteSupport
    apply (Set.finite_singleton (0 : ℤ)).subset
    intro z hz
    by_contra hn
    simp_all [Function.mem_support]
  refine Summable.of_nonneg_of_le kernel_nonneg (fun z => ?_) (hs.add hp)
  by_cases hz : z = 0
  · simp [hz, kernel]
  · have hz' : (z : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hz
    simp only [kernel, if_neg hz, zero_add]
    exact div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_ne_zero hz') (by linarith)

private theorem sum_kernel (J : Finset ℕ) (c : ℕ) :
    (∑ j ∈ J, kernel ((j : ℤ)-c)) ≤ ∑' z : ℤ, kernel z := by
  let f : ℕ → ℤ := fun j => (j : ℤ)-c
  have hinj : Function.Injective f := by
    intro a b h
    dsimp [f] at h
    omega
  calc
    _ = ∑ z ∈ J.image f, kernel z := (sum_image hinj.injOn).symm
    _ ≤ _ := kernel_summable.sum_le_tsum _ (fun z _ => kernel_nonneg z)

private theorem window_histogram {v A : ℕ} {H F : Finset (Finset (Fin v))}
    (hd : H.IsPairwiseBalancedDesign) (hF : F ⊆ H)
    (hwin : ∀ j : ℕ, (H.filter (fun B => j^2 ≤ B.card ∧ B.card < (j+1)^2)).card^2 ≤
      A*v*(2*j+1)^2) {K p : ℝ} (hK : 0 ≤ K) (hp : 0 < p) {t : ℕ} (ht : 1 ≤ t) :
    (∑ B ∈ F, windowWeight K p t B.card) ≤
      (12*K*sqrt A*(∑' z : ℤ, kernel z)) * sqrt v := by
  classical
  let x := sqrt ((t : ℝ)/p)
  let c := ⌊x⌋₊
  let J := Icc 1 v
  have hcx : (c : ℝ) ≤ x := Nat.floor_le (by positivity)
  have hxc : x < (c : ℝ)+1 := Nat.lt_floor_add_one _
  have bound (j s : ℕ) (hj : 0 < j) (hs : j = Nat.sqrt s) :
      windowWeight K p t s ≤ (4*K/(j : ℝ))*kernel ((j : ℤ)-c) := by
    have hj' : (0 : ℝ) < j := by exact_mod_cast hj
    by_cases hst : s < t
    · simp [windowWeight, hst]
      exact mul_nonneg (by positivity) (kernel_nonneg _)
    have hLower : (j : ℝ) ≤ sqrt s := le_sqrt_of_sq_le (by exact_mod_cast (Nat.eq_sqrt'.mp hs).1)
    have hUpper : sqrt s < (j : ℝ)+1 := by
      apply (sqrt_lt' (by positivity)).mpr
      exact_mod_cast (Nat.eq_sqrt'.mp hs).2
    let a := sqrt (s : ℝ)-x
    let b := ((j : ℝ)-c) - a
    have hbs : b^2 ≤ 1 := by
      have hb : |b| ≤ 1 := abs_le.mpr ⟨by dsimp [b,a]; linarith, by dsimp [b,a]; linarith⟩
      have hh := pow_le_pow_left₀ (abs_nonneg b) hb 2
      simpa only [sq_abs, one_pow] using hh
    have hsq : 1+((j : ℝ)-c)^2 ≤ 4*(1+(sqrt s-x)^2) := by
      change 1+((j : ℝ)-c)^2 ≤ 4*(1+a^2)
      have id : (j : ℝ)-c = a+b := by dsimp [b]; ring
      rw [id]
      nlinarith only [sq_nonneg (a-b), sq_nonneg a, hbs]
    have hprod : (j : ℝ) * (1+((j : ℝ)-c)^2) ≤ 4*(sqrt s * (1+(sqrt s-x)^2)) := by
      calc
        _ ≤ sqrt s * (4*(1+(sqrt s-x)^2)) :=
          mul_le_mul hLower hsq (by positivity) (sqrt_nonneg _)
        _ = _ := by ring
    simp only [windowWeight, if_neg hst, kernel, Int.cast_sub, Int.cast_natCast]
    have hpos : 0 < sqrt (s : ℝ) * (1+(sqrt s-x)^2) := by
      exact mul_pos (hj'.trans_le hLower) (by positivity)
    change K / (sqrt s * (1+(sqrt s-x)^2)) ≤ _
    rw [show (4*K/(j : ℝ))*(1/(1+((j : ℝ)-c)^2)) =
        4*K/((j : ℝ)*(1+((j : ℝ)-c)^2)) by rw [mul_one_div, div_div]]
    apply (div_le_div_iff₀ hpos (by positivity)).mpr
    calc
      _ ≤ K*(4*(sqrt s * (1+(sqrt s-x)^2))) := mul_le_mul_of_nonneg_left hprod hK
      _ = _ := by ring
  have hmap : ∀ B ∈ F, Nat.sqrt B.card ∈ J := by
    intro B hB
    have hb2 := hd.1 B (hF hB)
    have hbv : B.card ≤ v := by simpa using card_le_univ B
    exact mem_Icc.mpr ⟨Nat.sqrt_pos.mpr (by omega), (Nat.sqrt_le_self _).trans hbv⟩
  rw [← sum_fiberwise_of_maps_to hmap]
  have hJ (j : ℕ) (hj : j ∈ J) :
      ∑ B ∈ F with Nat.sqrt B.card = j, windowWeight K p t B.card ≤
        (12*K*sqrt A*sqrt v) * kernel ((j : ℤ)-c) := by
    let F' := F.filter (fun B => Nat.sqrt B.card = j)
    have hj0 : 0 < j := (mem_Icc.mp hj).1
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast (mem_Icc.mp hj).1
    have incl : F' ⊆ H.filter (fun B => j^2 ≤ B.card ∧ B.card < (j+1)^2) := by
      intro B hB
      exact mem_filter.mpr ⟨hF (mem_filter.mp hB).1, Nat.eq_sqrt'.mp (mem_filter.mp hB).2.symm⟩
    have hcount : (F'.card : ℝ) ≤ sqrt A * sqrt v * (2*(j : ℝ)+1) := by
      have hh := Nat.pow_le_pow_left (card_le_card incl) 2 |>.trans (hwin j)
      have hreal : (F'.card : ℝ)^2 ≤ (A : ℝ)*v*(2*(j : ℝ)+1)^2 := by exact_mod_cast hh
      have hs : (F'.card : ℝ) ≤ sqrt ((A : ℝ)*v*(2*(j : ℝ)+1)^2) := le_sqrt_of_sq_le hreal
      rw [sqrt_mul (by positivity : 0 ≤ (A : ℝ)*v), sqrt_mul (by positivity : 0 ≤ (A : ℝ)),
        sqrt_sq (by positivity)] at hs
      exact hs
    have hc : 0 ≤ (4*K/(j : ℝ))*kernel ((j : ℤ)-c) :=
      mul_nonneg (by positivity) (kernel_nonneg _)
    change ∑ B ∈ F', _ ≤ _
    calc
      _ ≤ ∑ _B ∈ F', (4*K/(j : ℝ))*kernel ((j : ℤ)-c) :=
        sum_le_sum fun B hB => bound j B.card hj0 (mem_filter.mp hB).2.symm
      _ = (F'.card : ℝ) * ((4*K/(j : ℝ))*kernel ((j : ℤ)-c)) := by simp
      _ ≤ (sqrt A * sqrt v * (2*(j : ℝ)+1)) * ((4*K/(j : ℝ))*kernel ((j : ℤ)-c)) :=
        mul_le_mul_of_nonneg_right hcount hc
      _ = (4*K*sqrt A*sqrt v) * ((2*(j : ℝ)+1)/j) * kernel ((j : ℤ)-c) := by ring
      _ ≤ _ := by
        have hratio : (2*(j : ℝ)+1)/j ≤ 3 := (div_le_iff₀ (by positivity)).mpr (by linarith)
        calc
          _ ≤ (4*K*sqrt A*sqrt v) * 3 * kernel ((j : ℤ)-c) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio (by positivity)) (kernel_nonneg _)
          _ = _ := by ring
  calc
    _ ≤ ∑ j ∈ J, (12*K*sqrt A*sqrt v) * kernel ((j : ℤ)-c) := sum_le_sum hJ
    _ = (12*K*sqrt A*sqrt v) * ∑ j ∈ J, kernel ((j : ℤ)-c) := by rw [mul_sum]
    _ ≤ (12*K*sqrt A*sqrt v) * ∑' z : ℤ, kernel z :=
      mul_le_mul_of_nonneg_left (sum_kernel J c) (by positivity)
    _ = _ := by ring

/-- Allowing repeated blocks in an ordered sample bounds the elementary symmetric sum. -/
private theorem factorial_sum_bound {β : Type*} [DecidableEq β] (F : Finset β)
    (w : β → ℝ) (hw : ∀ B ∈ F, 0 ≤ w B) (k : ℕ) :
    (k.factorial : ℝ) * (∑ T ∈ F.powersetCard k, ∏ B ∈ T, w B) ≤ (∑ B ∈ F, w B)^k := by
  let e := fun k => ∑ T ∈ F.powersetCard k, ∏ B ∈ T, w B
  let W := ∑ B ∈ F, w B
  have hW : 0 ≤ W := sum_nonneg hw
  change (k.factorial : ℝ) * e k ≤ W^k
  induction k with
  | zero => simp [e]
  | succ k ih =>
    have pairs :
        (∑ T ∈ F.powersetCard (k+1), ∑ _B ∈ T, ∏ C ∈ T, w C) =
          ∑ T ∈ F.powersetCard k, ∑ B ∈ F \ T, w B * ∏ C ∈ T, w C := by
      calc
        _ = ∑ z ∈ (F.powersetCard (k+1)).sigma id, ∏ C ∈ z.1, w C := sum_sigma' _ _ _
        _ = ∑ z ∈ (F.powersetCard k).sigma (fun T => F \ T),
            w z.2 * ∏ C ∈ z.1, w C := by
          refine sum_bij' (fun z _ => ⟨z.1.erase z.2,z.2⟩)
            (fun z _ => ⟨insert z.2 z.1,z.2⟩) ?_ ?_ ?_ ?_ ?_
          · rintro ⟨T, B⟩ hz
            obtain ⟨hT, hB⟩ := mem_sigma.mp hz
            have hh := mem_powersetCard.mp hT
            refine mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset _ _).trans hh.1, ?_⟩,
              mem_sdiff.mpr ⟨hh.1 hB, notMem_erase _ _⟩⟩
            change (T.erase B).card = k
            have hB' : B ∈ T := hB
            have hcard : T.card = k+1 := hh.2
            rw [card_erase_of_mem hB', hcard]
            omega
          · rintro ⟨T, B⟩ hz
            obtain ⟨hT, hB⟩ := mem_sigma.mp hz
            have hh := mem_powersetCard.mp hT
            have h := mem_sdiff.mp hB
            exact mem_sigma.mpr ⟨mem_powersetCard.mpr
              ⟨insert_subset h.1 hh.1, by rw [card_insert_of_notMem h.2, hh.2]⟩,
              mem_insert_self _ _⟩
          · rintro ⟨T,B⟩ hz
            exact congrArg (fun S : Finset β => (⟨S, B⟩ : Sigma (fun _ : Finset β => β)))
              (insert_erase ((mem_sigma.mp hz).2 : B ∈ T))
          · rintro ⟨T,B⟩ hz
            exact congrArg (fun S : Finset β => (⟨S, B⟩ : Sigma (fun _ : Finset β => β)))
              (erase_insert ((mem_sdiff.mp (mem_sigma.mp hz).2).2 : B ∉ T))
          · rintro ⟨T,B⟩ hz
            exact (mul_prod_erase _ _ (mem_sigma.mp hz).2).symm
        _ = _ := (sum_sigma' (F.powersetCard k) (fun T => F \ T) (fun T B => w B * ∏ C ∈ T, w C)).symm
    have step : ((k : ℝ)+1) * e (k+1) ≤ W * e k := by
      calc
        _ = ∑ T ∈ F.powersetCard (k+1), ∑ _B ∈ T, ∏ C ∈ T, w C := by
          change ((k : ℝ)+1) * (∑ T ∈ F.powersetCard (k+1), ∏ C ∈ T, w C) = _
          rw [mul_sum]
          apply sum_congr rfl
          intro T hT
          rw [sum_const, nsmul_eq_mul, (mem_powersetCard.mp hT).2, Nat.cast_add, Nat.cast_one]
        _ = _ := pairs
        _ ≤ ∑ T ∈ F.powersetCard k, ∑ B ∈ F, w B * ∏ C ∈ T, w C := by
          apply sum_le_sum
          intro T hT
          refine sum_le_sum_of_subset_of_nonneg sdiff_subset (fun B hB _ => ?_)
          exact mul_nonneg (hw B hB) (prod_nonneg fun C hC => hw C ((mem_powersetCard.mp hT).1 hC))
        _ = _ := by
          simp_rw [← sum_mul]
          change (∑ T ∈ F.powersetCard k, W * ∏ C ∈ T, w C) = _
          rw [← mul_sum]
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    calc
      _ = (k.factorial : ℝ)*(((k : ℝ)+1)*e (k+1)) := by ring
      _ ≤ (k.factorial : ℝ)*(W*e k) := mul_le_mul_of_nonneg_left step (by positivity)
      _ = W * ((k.factorial : ℝ)*e k) := by ring
      _ ≤ W * W^k := mul_le_mul_of_nonneg_left ih hW
      _ = _ := by rw [pow_succ']

private theorem marked_card {v n : ℕ} (W : Finset (Fin v)) (hW : W.card = 3) (hn : 3 ≤ n) :
    (((univ : Finset (Fin v)).powersetCard n).filter (fun S => W ⊆ S)).card =
      (v-3).choose (n-3) := by
  let U := (univ : Finset (Fin v)) \ W
  have hU : U.card = v-3 := by
    dsimp [U]
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hW]
  rw [← hU, ← card_powersetCard]
  refine card_bij' (fun S _ => S \ W) (fun S _ => S ∪ W) ?_ ?_ ?_ ?_
  · intro S hS
    obtain ⟨hh, hw⟩ := mem_filter.mp hS
    have hcard := (mem_powersetCard.mp hh).2
    exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff (subset_univ _) Subset.rfl,
      by rw [card_sdiff_of_subset hw, hcard, hW]⟩
  · intro S hS
    have hh := mem_powersetCard.mp hS
    have hd : Disjoint S W := disjoint_sdiff_self_left.mono_left hh.1
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,
      by rw [card_union_of_disjoint hd,hh.2,hW]; omega⟩,subset_union_right⟩
  · intro S hS
    exact sdiff_union_of_subset (mem_filter.mp hS).2
  · intro S hS
    have hd : Disjoint S W := disjoint_sdiff_self_left.mono_left (mem_powersetCard.mp hS).1
    ext x
    have h' : x ∈ S → x ∈ W → False := fun hx hw => (disjoint_left.mp hd) hx hw
    simp only [mem_sdiff,mem_union]
    tauto

private theorem marked_fraction {v n : ℕ} (W : Finset (Fin v)) (hW : W.card = 3)
    (hn : 4 ≤ n) (hnv : n ≤ v) {e : ℝ} (he : 0 < e) (hp : e ≤ (n : ℝ)/v) :
    let P := (univ : Finset (Fin v)).powersetCard n
    (e/2)^3 * (P.card : ℝ) ≤ ((P.filter (fun S => W ⊆ S)).card : ℝ) := by
  dsimp only
  rw [marked_card W hW (by omega), card_powersetCard, card_univ, Fintype.card_fin]
  have hv : 0 < (v : ℝ) := Nat.cast_pos.mpr (by omega)
  have he' : e*(v : ℝ) ≤ n := (le_div_iff₀ hv).mp hp
  have hnum : ((e/2) * v)^3 ≤ (n.descFactorial 3 : ℝ) := by
    have hh : ((n+1-3 : ℕ) : ℝ) = (n : ℝ)-2 := by
      rw [show n+1-3 = n-2 by omega, Nat.cast_sub (by omega : 2 ≤ n)]
      norm_num
    have h := pow_le_pow_left₀ (show 0 ≤ (e/2)*(v : ℝ) by positivity)
      (show (e/2)*(v : ℝ) ≤ ((n+1-3 : ℕ) : ℝ) by
        rw [hh]
        have hn' : 4 ≤ (n : ℝ) := by exact_mod_cast hn
        linarith only [he',hn']) 3
    exact h.trans (by exact_mod_cast Nat.pow_sub_le_descFactorial n 3)
  have hden : (v.descFactorial 3 : ℝ) ≤ (v : ℝ)^3 := by
    exact_mod_cast Nat.descFactorial_le_pow v 3
  have hchoose : (v.choose n : ℝ) * (n.descFactorial 3 : ℝ) =
      ((v-3).choose (n-3) : ℝ) * (v.descFactorial 3 : ℝ) := by
    have hh : (v.choose n : ℝ) * (n.choose 3 : ℝ) =
        (v.choose 3 : ℝ) * ((v-3).choose (n-3) : ℝ) := by
      exact_mod_cast Nat.choose_mul (n := v) (k := n) (s := 3) (by omega)
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    calc
      _ = (Nat.factorial 3 : ℝ) * ((v.choose n : ℝ) * (n.choose 3 : ℝ)) := by ring
      _ = _ := by rw [hh]; ring
  apply le_of_mul_le_mul_right _ (show 0 < (v.descFactorial 3 : ℝ) by
    exact_mod_cast Nat.descFactorial_pos.mpr (by omega : 3 ≤ v))
  calc
    _ ≤ ((e/2)^3 * (v.choose n : ℝ)) * (v : ℝ)^3 :=
      mul_le_mul_of_nonneg_left hden (by positivity)
    _ = (v.choose n : ℝ) * ((e/2)*v)^3 := by ring
    _ ≤ (v.choose n : ℝ) * (n.descFactorial 3 : ℝ) := mul_le_mul_of_nonneg_left hnum (by positivity)
    _ = _ := hchoose

private def momentOrder (h t : ℕ) : ℕ := h + Nat.log 2 t * 2

private theorem order_bound (h : ℕ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ t : ℕ, 1 ≤ t →
      (momentOrder h t : ℝ) ≤ M * (t : ℝ) ^ (1/8 : ℝ) := by
  have hlog : 0 < log 2 := log_pos (by norm_num)
  let M := 1+(h : ℝ)+16/log 2
  have hM : 1 ≤ M := by
    dsimp [M]
    have h0 : 0 ≤ (h : ℝ) + 16/log 2 := by positivity
    linarith only [h0]
  refine ⟨M, hM, ?_⟩
  intro t ht
  have ht' : 1 ≤ (t : ℝ) := by exact_mod_cast ht
  have hx : 1 ≤ (t : ℝ)^(1/8 : ℝ) := one_le_rpow ht' (by norm_num)
  have hh : (2 : ℝ)^Nat.log 2 t ≤ t := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : t ≠ 0)
  have hl := log_le_log (by positivity) hh
  rw [log_pow] at hl
  have hl' : (Nat.log 2 t : ℝ) ≤ (8/log 2)*(t : ℝ)^(1/8 : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog]
    have hle := Real.log_natCast_le_rpow_div t (ε := (1/8 : ℝ)) (by norm_num)
    exact hl.trans (hle.trans_eq (by ring))
  rw [momentOrder, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  calc
    _ ≤ (h : ℝ) + ((8/log 2)*(t : ℝ)^(1/8 : ℝ))*2 := by gcongr
    _ ≤ (h : ℝ)*(t : ℝ)^(1/8 : ℝ) + ((8/log 2)*(t : ℝ)^(1/8 : ℝ))*2 := by
      exact add_le_add (le_mul_of_one_le_right (by positivity) hx) le_rfl
    _ ≤ _ := by
      apply sub_nonneg.mp
      calc
        _ = (t : ℝ) ^ (1/8 : ℝ) := by dsimp [M]; ring
        _ ≥ 0 := by positivity

private theorem order_decay (h t : ℕ) (ht : 0 < t) :
    (1/2 : ℝ) ^ momentOrder h t ≤ (1/2 : ℝ)^h * (4/(t : ℝ)^2) := by
  rw [momentOrder, pow_add, pow_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hh : (t : ℝ) ≤ 2^(Nat.log 2 t + 1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) t).le
  have hs := pow_le_pow_left₀ (show 0 ≤ (t : ℝ) by positivity) hh 2
  rw [pow_add, pow_one, mul_pow] at hs
  rw [div_pow, one_pow, div_pow, one_pow]
  apply (div_le_div_iff₀ (by positivity) (sq_pos_of_pos (Nat.cast_pos.mpr ht))).mpr
  linarith only [hs]

private def seriesBound : ℝ := 1 + ∑' t : ℕ, 4 / (t : ℝ)^2

private theorem series_summable : Summable (fun t : ℕ => 4 / (t : ℝ)^2) := by
  have hh : Summable (fun t : ℕ => 1 / (t : ℝ)^2) := Real.summable_one_div_nat_pow.mpr (by decide)
  simpa only [mul_one_div] using hh.mul_left 4

private theorem seriesBound_pos : 0 < seriesBound := by
  have hh : 0 ≤ ∑' t : ℕ, 4 / (t : ℝ)^2 := tsum_nonneg fun _ => by positivity
  unfold seriesBound
  linarith

private theorem sum_order_decay (J : Finset ℕ) (h : ℕ) (hJ : ∀ t ∈ J, 0 < t) :
    (∑ t ∈ J, (1/2 : ℝ)^momentOrder h t) ≤ (1/2 : ℝ)^h * seriesBound := by
  calc
    _ ≤ ∑ t ∈ J, (1/2 : ℝ)^h * (4/(t : ℝ)^2) := sum_le_sum fun t ht => order_decay h t (hJ t ht)
    _ = (1/2 : ℝ)^h * ∑ t ∈ J, 4/(t : ℝ)^2 := by rw [mul_sum]
    _ ≤ (1/2 : ℝ)^h * ∑' t : ℕ, 4/(t : ℝ)^2 :=
      mul_le_mul_of_nonneg_left (series_summable.sum_le_tsum _ (fun _ _ => by positivity)) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (by unfold seriesBound; linarith) (by positivity)

/-- If the tuple uses at most half the ground set, conditioning on the sample size
costs a bounded factor. -/
private theorem joint_count_bound {v n : ℕ} {H : Finset (Finset (Fin v))}
    (hd : H.IsPairwiseBalancedDesign) (T : Finset (Finset (Fin v))) (hT : T ⊆ H)
    (t : ℕ) (w : Finset (Fin v) → ℝ) (hw : ∀ B ∈ T, 0 ≤ w B)
    {p c C : ℝ} (hp : 0 < p) (hq : p < 1) (hc : 0 < c) (hC : 0 < C)
    (hMass : ∀ B ∈ T, ∀ j ≤ min T.card B.card, j ≤ t →
      mass p (B.card - min T.card B.card) (t-j) ≤ w B)
    (hU : 2*(T.biUnion id).card ≤ v)
    (lower : c / sqrt ((v : ℝ)+1) ≤ mass p v n)
    (upper : ∀ l a : ℕ, mass p l a ≤ C / sqrt ((l : ℝ)+1)) :
    let P := (univ : Finset (Fin v)).powersetCard n
    ((P.filter (fun S => ∀ B ∈ T, (B ∩ S).card = t)).card : ℝ) ≤
      (2*C/c) * (P.card : ℝ) * ∏ B ∈ T, w B := by
  classical
  dsimp only
  let U := T.biUnion id
  let V := (univ : Finset (Fin v)) \ U
  let P := (univ : Finset (Fin v)).powersetCard n
  let Q : Finset (Fin v) → Prop := fun S => ∀ B ∈ T, (B ∩ S).card = t
  let base := p^n * (1-p)^(v-n)
  have hbase : 0 < base := by dsimp [base]; positivity
  have hprob : mass p v n = (P.card : ℝ) * base := by
    simp [mass, P, base, mul_assoc]
  have hUV : U ∪ V = univ := union_sdiff_of_subset (subset_univ U)
  have hdis : Disjoint U V := disjoint_sdiff_self_right
  have hV : V.card = v - U.card := by
    dsimp [V]
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  change 2*U.card ≤ v at hU
  have hV' : (v : ℝ)+1 ≤ 4*((V.card : ℝ)+1) := by
    exact_mod_cast (show v+1 ≤ 4*(V.card+1) by omega)
  have hroot : sqrt ((v : ℝ)+1) ≤ 2 * sqrt ((V.card : ℝ)+1) := by
    have hh := sqrt_le_sqrt hV'
    rw [sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show sqrt (4 : ℝ) = 2 by norm_num] at hh
    exact hh
  have hfactor : C / sqrt ((V.card : ℝ)+1) ≤ (2*C/c) * mass p v n := by
    calc
      _ ≤ 2*C/sqrt ((v : ℝ)+1) :=
        (div_le_div_iff₀ (by positivity) (by positivity)).mpr
          (by nlinarith only [mul_le_mul_of_nonneg_left hroot hC.le])
      _ = (2*C/c) * (c/sqrt ((v : ℝ)+1)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left lower (by positivity)
  have loc : ∀ X ⊆ U, ∀ Y ⊆ V, Q (X ∪ Y) ↔ Q X := by
    intro X hX Y hY
    apply forall₂_congr
    intro B hB
    have hb : B ⊆ U := subset_biUnion_of_mem id hB
    rw [inter_union_distrib_left, disjoint_iff_inter_eq_empty.mp (hdis.mono hb hY), union_empty]
  have h1 := weighted_exact_le hp.le hq.le hdis n Q loc (C/sqrt ((V.card : ℝ)+1)) (upper _)
  rw [hUV, card_univ, Fintype.card_fin] at h1
  have h2 := weighted_hits_le hd T hT hp.le hq.le t w hw hMass
  change ((P.filter Q).card : ℝ) ≤ _
  apply le_of_mul_le_mul_right _ hbase
  calc
    _ ≤ (C/sqrt ((V.card : ℝ)+1)) *
        ∑ S ∈ U.powerset, weight p U S * (if Q S then 1 else 0) := h1
    _ ≤ (C/sqrt ((V.card : ℝ)+1)) * ∏ B ∈ T, w B := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact h2
    _ ≤ ((2*C/c)*mass p v n) * ∏ B ∈ T, w B := mul_le_mul_of_nonneg_right hfactor (prod_nonneg hw)
    _ = _ := by rw [hprob]; ring

/-- The factor of the factorial in the moment cancels the one in the denominator. -/
private theorem normalized_moment_le {β : Type*} [DecidableEq β] (F : Finset β)
    (w : β → ℝ) (hw : ∀ B ∈ F, 0 ≤ w B) (count : Finset β → ℕ)
    (k m : ℕ) (hk : k ≤ m) {d L : ℝ} (hd : 0 ≤ d) (hL : 0 < L)
    (hwSum : ∑ B ∈ F, w B ≤ L) (hm : 2*L ≤ ((m+1-k : ℕ) : ℝ))
    (hCount : ∀ T ∈ F.powersetCard k, (count T : ℝ) ≤ d * ∏ B ∈ T, w B) :
    (((∑ T ∈ F.powersetCard k, count T) / (m.choose k) : ℕ) : ℝ) ≤ d * (1/2 : ℝ)^k := by
  let X := ∑ T ∈ F.powersetCard k, count T
  let b := m.choose k
  have hfac : 0 < (k.factorial : ℝ) := by positivity
  have hb : 0 < (b : ℝ) := by exact_mod_cast Nat.choose_pos hk
  have hden : (2*L)^k ≤ (k.factorial : ℝ) * b := by
    have hs : (((m+1-k : ℕ) : ℝ)^k) ≤ (m.descFactorial k : ℝ) := by
      exact_mod_cast Nat.pow_sub_le_descFactorial m k
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul] at hs
    exact (pow_le_pow_left₀ (by positivity) hm k).trans hs
  have hsum : (X : ℝ) ≤ d * ∑ T ∈ F.powersetCard k, ∏ B ∈ T, w B := by
    dsimp [X]
    push_cast
    rw [mul_sum]
    exact sum_le_sum hCount
  have hdiv : ((X / b : ℕ) : ℝ) * (b : ℝ) ≤ (X : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self X b
  change ((X/b : ℕ) : ℝ) ≤ _
  apply le_of_mul_le_mul_right _ (mul_pos hfac hb)
  calc
    _ = (k.factorial : ℝ) * (((X/b : ℕ) : ℝ) * b) := by ring
    _ ≤ (k.factorial : ℝ) * X := mul_le_mul_of_nonneg_left hdiv hfac.le
    _ ≤ (k.factorial : ℝ) * (d * ∑ T ∈ F.powersetCard k, ∏ B ∈ T, w B) :=
      mul_le_mul_of_nonneg_left hsum hfac.le
    _ = d * ((k.factorial : ℝ) * ∑ T ∈ F.powersetCard k, ∏ B ∈ T, w B) := by ring
    _ ≤ d * (∑ B ∈ F, w B)^k := mul_le_mul_of_nonneg_left (factorial_sum_bound F w hw k) hd
    _ ≤ d * L^k := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg hw) hwSum k) hd
    _ = (d * (1/2 : ℝ)^k) * (2*L)^k := by
      rw [mul_assoc, ← mul_pow, show (1/2 : ℝ)*(2*L) = L by ring]
    _ ≤ _ := mul_le_mul_of_nonneg_left hden (mul_nonneg hd (by positivity))

end
end Erdos734Restriction

open Erdos734Restriction Real

theorem OMA.solution : OMA.R_Erdos734_erdos_734_R1_H2_R1.H2 := by
  classical
  unfold OMA.R_Erdos734_erdos_734_R1_H2_R1.H2
  intro A R
  let r := max 2 R
  let e : ℝ := 1/(r : ℝ)
  have hr : 2 ≤ r := le_max_left _ _
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have he : 0 < e := one_div_pos.mpr hr'
  have hehalf : e ≤ 1/2 := by
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hr)
  obtain ⟨c,C,hc,hC,lower,upper⟩ := mass_bounds e he
  let D : ℝ := 2*C/c
  have hD : 0 < D := by dsimp [D]; positivity
  obtain ⟨h0,h0bound⟩ := exists_pow_lt_of_lt_one
    (show 0 < (e/2)^3 / (D*seriesBound) by positivity [seriesBound_pos])
    (show (1/2 : ℝ) < 1 by norm_num)
  have hdecay : D * (1/2 : ℝ)^h0 * seriesBound < (e/2)^3 := by
    have hh := (lt_div_iff₀ (mul_pos hD seriesBound_pos)).mp h0bound
    calc
      _ = (1/2 : ℝ)^h0 * (D*seriesBound) := by ring
      _ < _ := hh
  obtain ⟨M,hM,orderLe⟩ := order_bound h0
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  obtain ⟨K,hK,windowLe⟩ := windowWeight_bound (M := M) he hC upper
  let L : ℝ := 1 + 12*K*sqrt A*(∑' z : ℤ, kernel z)
  have hL : 0 < L := by
    have hs : 0 ≤ ∑' z : ℤ, kernel z := tsum_nonneg kernel_nonneg
    dsimp [L]
    positivity
  let G := ⌈(M + 2*L + 1)^2⌉₊
  let V := max (4*r) ⌈(2*M)^8⌉₊
  refine ⟨G, V, ?_⟩
  intro v n hv hn2 hvR H hd hwin W hW
  dsimp only
  have hvr : v ≤ r*n := hvR.trans (Nat.mul_le_mul_right n (le_max_right _ _))
  have hn4 : 4 ≤ n := by
    have h : 4*r ≤ r*n := (le_max_left _ _ : 4*r ≤ V).trans (hv.trans hvr)
    apply le_of_mul_le_mul_left _ (show 0 < r by omega)
    rwa [Nat.mul_comm r 4]
  have hnv : n < v := by omega
  have hv0 : 0 < (v : ℝ) := Nat.cast_pos.mpr (by omega)
  have hv1 : 1 ≤ (v : ℝ) := by exact_mod_cast (show 1 ≤ v by omega)
  let p : ℝ := n/v
  have hp : e ≤ p := by
    apply (div_le_div_iff₀ hr' hv0).mpr
    rw [one_mul, mul_comm]
    exact_mod_cast hvr
  have hhalf : p ≤ 1/2 := by
    apply (div_le_iff₀ hv0).mpr
    have hh : (2 : ℝ)*(n : ℝ) ≤ v := by exact_mod_cast hn2
    linarith only [hh]
  have hq : p ≤ 1-e := by linarith only [hhalf,hehalf]
  have hp0 := he.trans_le hp
  have hq1 : p < 1 := by linarith only [hhalf]
  let P := (univ : Finset (Fin v)).powersetCard n
  let F := H.filter (fun B => B.card^4 ≤ v^3)
  let m := ⌈(M + 2*L)*sqrt v⌉₊
  let k := momentOrder h0
  let J := Icc 2 n
  have hF : F ⊆ H := filter_subset _ _
  have hmlo : (M+2*L)*sqrt v ≤ (m : ℝ) := Nat.le_ceil _
  have hmhi : (m : ℝ) ≤ (M+2*L+1)*sqrt v := by
    have h1 := (Nat.ceil_lt_add_one (show 0 ≤ (M+2*L)*sqrt v by positivity)).le
    have h2 := one_le_sqrt.mpr hv1
    nlinarith only [h1,h2]
  have hm : m^2 ≤ G*v := by
    have hh : (m : ℝ)^2 ≤ (G : ℝ)*v := calc
      _ ≤ ((M+2*L+1)*sqrt v)^2 := pow_le_pow_left₀ (by positivity) hmhi 2
      _ = (M+2*L+1)^2*v := by rw [mul_pow, sq_sqrt hv0.le]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) hv0.le
    exact_mod_cast hh
  have hpow : 2*M ≤ (v : ℝ)^(1/8 : ℝ) := by
    have hV : ((2*M)^8 : ℝ) ≤ v :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _ : ⌈(2*M)^8⌉₊ ≤ V).trans hv)
    calc
      _ = ((2*M)^8 : ℝ)^(1/8 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ 2*M)]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hV (by norm_num)
  have kLe (t : ℕ) (ht : t ∈ J) : (k t : ℝ) ≤ M*(v : ℝ)^(1/8 : ℝ) := by
    have hh := mem_Icc.mp ht
    apply (orderLe t (by omega)).trans
    apply mul_le_mul_of_nonneg_left _ hM0
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hh.2.trans hnv.le) (by norm_num)
  have kSqrt (t : ℕ) (ht : t ∈ J) : (k t : ℝ) ≤ M*sqrt v := by
    apply (kLe t ht).trans
    apply mul_le_mul_of_nonneg_left _ hM0
    rw [sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hv1 (by norm_num)
  have hk : ∀ t ∈ J, k t ≤ m := by
    intro t ht
    have hh : (k t : ℝ) ≤ m := (kSqrt t ht).trans
      ((mul_le_mul_of_nonneg_right (by linarith only [hL] : M ≤ M+2*L) (sqrt_nonneg _)).trans hmlo)
    exact_mod_cast hh
  have hden (t : ℕ) (ht : t ∈ J) : 2*(L*sqrt v) ≤ ((m+1-k t : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by have := hk t ht; omega), Nat.cast_add, Nat.cast_one]
    nlinarith only [kSqrt t ht, hmlo]
  let count (t : ℕ) (T : Finset (Finset (Fin v))) :=
    (P.filter (fun S => ∀ B ∈ T, (B ∩ S).card = t)).card
  let term (t : ℕ) := (∑ T ∈ F.powersetCard (k t), count t T)/(m.choose (k t))
  refine ⟨m, hm, k, hk, ?_⟩
  change (∑ t ∈ J, term t) < (P.filter (fun S => W ⊆ S)).card
  have huniform (l a : ℕ) : mass p l a ≤ C / sqrt ((l : ℝ)+1) := by
    apply (upper p hp hq l a).trans
    apply div_le_div_of_nonneg_left hC.le (by positivity)
    exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))
  have hsum (t : ℕ) (htt : t ∈ J) : (term t : ℝ) ≤
      (D * (P.card : ℝ)) * (1/2 : ℝ)^k t := by
    have ht : 1 ≤ t := (by have := (mem_Icc.mp htt).1; omega)
    let w := fun B : Finset (Fin v) => windowWeight K p t B.card
    have hw (B : Finset (Fin v)) : 0 ≤ w B := windowWeight_nonneg hK.le p t B.card
    have hwSum : ∑ B ∈ F, w B ≤ L*sqrt v := by
      apply (window_histogram hd hF hwin hK.le hp0 ht).trans
      exact mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) (sqrt_nonneg _)
    apply normalized_moment_le F w (fun B _ => hw B) (count t) _ _ (hk t htt)
      (by positivity) (by positivity) hwSum (hden t htt)
    intro T hT
    obtain ⟨hTF, hcard⟩ := mem_powersetCard.mp hT
    have hB (B : Finset (Fin v)) (hBT : B ∈ T) : (B.card : ℝ) ≤ (v : ℝ)^(3/4 : ℝ) := by
      apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by positivity)
      rw [← Real.rpow_mul_natCast hv0.le, show (3/4 : ℝ)*(4 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
      exact_mod_cast (mem_filter.mp (hTF hBT)).2
    have hU : 2*(T.biUnion id).card ≤ v := by
      have hh : ((T.biUnion id).card : ℝ) ≤ (k t : ℝ)*(v : ℝ)^(3/4 : ℝ) := calc
        _ ≤ ∑ B ∈ T, (B.card : ℝ) := by
          exact_mod_cast (card_biUnion_le : (T.biUnion id).card ≤ ∑ B ∈ T, B.card)
        _ ≤ ∑ _B ∈ T, (v : ℝ)^(3/4 : ℝ) := sum_le_sum hB
        _ = _ := by rw [sum_const, nsmul_eq_mul, hcard]
      have hreal : 2*((T.biUnion id).card : ℝ) ≤ v := calc
        _ ≤ 2*((M*(v : ℝ)^(1/8 : ℝ))*(v : ℝ)^(3/4 : ℝ)) :=
          mul_le_mul_of_nonneg_left (hh.trans
            (mul_le_mul_of_nonneg_right (kLe t htt) (by positivity))) (by norm_num)
        _ = (2*M)*((v : ℝ)^(1/8 : ℝ)*(v : ℝ)^(3/4 : ℝ)) := by ring
        _ ≤ (v : ℝ)^(1/8 : ℝ)*((v : ℝ)^(1/8 : ℝ)*(v : ℝ)^(3/4 : ℝ)) :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
        _ = _ := by
          rw [← Real.rpow_add hv0, ← Real.rpow_add hv0, show (1/8 : ℝ)+(1/8+3/4) = 1 by norm_num,
            Real.rpow_one]
      exact_mod_cast hreal
    apply joint_count_bound hd T (hTF.trans hF) t w (fun B _ => hw B) hp0 hq1 hc hC
      _ hU (lower v n (by omega) hnv) huniform
    intro B hBT j hj hjt
    let s := B.card
    let h := min T.card s
    have hhs : h ≤ s := min_le_right _ _
    by_cases hst : s < t
    · have hlt : s-h < t-j := by change j ≤ h at hj; omega
      change mass p (s-h) (t-j) ≤ windowWeight K p t s
      simp [windowWeight, hst, mass, Nat.choose_eq_zero_of_lt hlt]
    have hs : (1 : ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
    have hsmall : (t : ℝ)^(1/8 : ℝ) ≤ sqrt s := calc
      _ ≤ (s : ℝ)^(1/8 : ℝ) := Real.rpow_le_rpow (by positivity)
        (by exact_mod_cast le_of_not_gt hst) (by norm_num)
      _ ≤ _ := by
        rw [sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le hs (by norm_num)
    have hh : (h : ℝ) ≤ M*sqrt s := calc
      _ ≤ (k t : ℝ) := by
        have hle : h ≤ k t := (min_le_left T.card s).trans_eq hcard
        exact_mod_cast hle
      _ ≤ M*(t : ℝ)^(1/8 : ℝ) := orderLe t ht
      _ ≤ _ := mul_le_mul_of_nonneg_left hsmall hM0
    exact windowLe hp hq ht hhs hh hj hjt
  have hpos : 0 < (P.card : ℝ) := by
    have hh : 0 < P.card := by
      simpa [P, card_powersetCard] using Nat.choose_pos hnv.le
    exact_mod_cast hh
  have htarget : ((∑ t ∈ J, term t : ℕ) : ℝ) <
      ((P.filter (fun S => W ⊆ S)).card : ℝ) := by
    push_cast
    calc
      _ ≤ ∑ t ∈ J, (D*(P.card : ℝ))*(1/2 : ℝ)^k t := sum_le_sum hsum
      _ = (D*(P.card : ℝ)) * ∑ t ∈ J, (1/2 : ℝ)^momentOrder h0 t := by rw [mul_sum]
      _ ≤ (D*(P.card : ℝ)) * ((1/2 : ℝ)^h0 * seriesBound) :=
        mul_le_mul_of_nonneg_left (sum_order_decay J h0 (fun t ht => by have := (mem_Icc.mp ht).1; omega))
          (by positivity)
      _ = (D*(1/2 : ℝ)^h0 * seriesBound) * (P.card : ℝ) := by ring
      _ < (e/2)^3 * (P.card : ℝ) := mul_lt_mul_of_pos_right hdecay hpos
      _ ≤ _ := marked_fraction W hW hn4 hnv.le he hp
  exact_mod_cast htarget
