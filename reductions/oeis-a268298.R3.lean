import OMAStatements.S_oeis_a268298

-- Credit: @Ethant35
-- A268298: geometric separation and prime-power obstructions.
-- This reduction proves the divisor formula and all cases with cofactor
-- 1, p or p squared. For higher even powers it forces an exact valuation.
-- In the mixed case a failure must pass size, sign and divisibility tests.
namespace OMA.R_oeis_a268298_R3
open Finset OMA.S_oeis_a268298

lemma fixed_row_growth (N r d : ℕ) (h : 8 * (r+d+1) ≤ N) :
    7^d * N.choose r ≤ N.choose (r+d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, mul_right_comm, ← Nat.add_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_right _ (ih (by omega)))
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos (r+d))
    rw [Nat.choose_succ_right_eq, mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)

lemma exp_eight_sevenths : Real.exp (8 / 7) ≤ 7 / 2 := by
  have h := Real.add_one_le_exp (-(1 / 7))
  rw [Real.exp_neg] at h
  have hpos := Real.exp_pos (1 / 7)
  rw [← one_div, le_div_iff₀ hpos] at h
  rw [show (8:ℝ)/7 = 1 + 1/7 by norm_num, Real.exp_add]
  nlinarith [Real.exp_one_lt_three]

lemma moving_top {s d L N : ℕ} (hs : 0 < s) (hn : 8 * (s+d) ≤ N)
    (he : s * L = (s+d) * N) :
    (L.choose (s-1) : ℝ) ≤ (7/2:ℝ)^d * (N.choose (s-1) : ℝ) := by
  have hNL : N ≤ L := by
    apply Nat.le_of_mul_le_mul_left _ hs
    rw [he]
    exact Nat.mul_le_mul_right _ (by omega)
  let c : ℝ := d * (8 / 7) / s
  have hsr : (0:ℝ) < s := by exact_mod_cast hs
  have hr : (s : ℝ) * L = ((s:ℝ)+d) * N := by exact_mod_cast he
  have hstep (i : ℕ) (hi : i ∈ range (s-1)) :
      ((L-i : ℕ) : ℝ) ≤ Real.exp c * ((N-i : ℕ) : ℝ) := by
    have hii := mem_range.mp hi
    have hni : 8 * i ≤ N := by omega
    have hi' : (8:ℝ) * i ≤ N := by exact_mod_cast hni
    rw [Nat.cast_sub (by omega : i ≤ L), Nat.cast_sub (by omega : i ≤ N)]
    apply le_trans _ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp c)
      (sub_nonneg.mpr (by exact_mod_cast (show i ≤ N by omega))))
    unfold c
    field_simp
    nlinarith only [hr, mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (sub_nonneg.mpr hi')]
  have hpow : Real.exp c ^ (s-1) ≤ (7/2:ℝ)^d := by
    have hc : 0 ≤ c := by unfold c; positivity
    calc
      _ ≤ Real.exp c ^ s := pow_le_pow_right₀ (Real.one_le_exp_iff.mpr hc) (by omega)
      _ = Real.exp (8/7) ^ d := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
        congr 1
        unfold c
        field_simp
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le exp_eight_sevenths _
  have hp := prod_le_prod (fun i _ => Nat.cast_nonneg (α := ℝ) (L-i)) hstep
  rw [prod_mul_distrib, prod_const, card_range, ← Nat.cast_prod, ← Nat.cast_prod,
    ← Nat.descFactorial_eq_prod_range, ← Nat.descFactorial_eq_prod_range,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul, Nat.cast_mul] at hp
  have hfac : (0:ℝ) < (s-1).factorial := by positivity
  apply le_of_mul_le_mul_left _ hfac
  rw [mul_left_comm _ ((7/2:ℝ)^d)]
  exact hp.trans (mul_le_mul_of_nonneg_right hpow (by positivity))

lemma factor_gap {s t L N : ℕ} (hs : 0 < s) (hst : s < t)
    (hn : 8 * t ≤ N) (he : s*L = t*N) :
    2 * L.choose (s-1) ≤ N.choose (t-1) := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hst.le
  subst t
  have hp := moving_top hs hn he
  have hg := fixed_row_growth N (s-1) d (by omega)
  rw [show s-1+d=s+d-1 by omega] at hg
  have h2 : (2:ℝ) ≤ 2^d := by
    simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show 1 ≤ d by omega)
  have hc : (2:ℝ) * (L.choose (s-1) : ℝ) ≤ ((N.choose (s+d-1)) : ℝ) := by
    calc
      _ ≤ (2:ℝ)^d * ((7/2:ℝ)^d * (N.choose (s-1) : ℝ)) :=
        mul_le_mul h2 hp (by positivity) (by positivity)
      _ = (7:ℝ)^d * (N.choose (s-1) : ℝ) := by rw [← mul_assoc, ← mul_pow]; norm_num
      _ ≤ _ := by exact_mod_cast hg
  exact_mod_cast hc

lemma sum_small {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℤ)
    (hpos : ∀ a ∈ S, 0 < |f a|)
    (hgap : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → 2*|f a| ≤ |f b| ∨ 2*|f b| ≤ |f a|) :
    ∀ a ∈ S, (∀ b ∈ S, |f b| ≤ |f a|) → ∑ b ∈ S.erase a, |f b| < |f a| := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro a ha hmax
    by_cases h : (S.erase a).Nonempty
    · obtain ⟨b,hb,hbmax⟩ := exists_max_image (S.erase a) (fun x => |f x|) h
      have hsub := erase_subset a S
      have hba := mem_erase.mp hb
      have hi := ih (S.erase a) (erase_ssubset ha) (fun i hi => hpos _ (hsub hi))
        (fun i hi j hj => hgap i (hsub hi) j (hsub hj)) b hb hbmax
      have he : 2*|f b| ≤ |f a| := by
        rcases hgap b hba.2 a ha hba.1 with hg | hg
        · exact hg
        · linarith [hmax b hba.2, hpos a ha]
      rw [← sum_erase_add _ _ hb]
      linarith
    · rw [not_nonempty_iff_eq_empty.mp h, sum_empty]
      exact hpos _ ha

lemma sum_ne_zero_of_gaps {α : Type*} [DecidableEq α] {S : Finset α} {f : α → ℤ}
    (hs : S.Nonempty) (hpos : ∀ a ∈ S, 0 < |f a|)
    (hgap : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → 2*|f a| ≤ |f b| ∨ 2*|f b| ≤ |f a|) :
    ∑ a ∈ S, f a ≠ 0 := by
  obtain ⟨a,ha,hmax⟩ := exists_max_image S (fun x => |f x|) hs
  have hh := (Finset.abs_sum_le_sum_abs f (S.erase a)).trans_lt (sum_small S f hpos hgap a ha hmax)
  intro he
  rw [← sum_erase_add _ _ ha] at he
  rw [eq_neg_of_add_eq_zero_left he, abs_neg] at hh
  exact (lt_irrefl _ hh)

lemma opposing_mass {α : Type*} [DecidableEq α] {S : Finset α} {f : α → ℤ}
    (he : ∑ a ∈ S, f a = 0) (a : α) (ha : a ∈ S) :
    |f a| ≤ ∑ b ∈ S with f a * f b < 0, |f b| := by
  have h (g : α → ℤ) (hzero : ∑ x ∈ S, g x = 0) (hp : 0 < g a) :
      g a ≤ ∑ b ∈ S with g a * g b < 0, |g b| := by
    rw [← sum_erase_add _ _ ha] at hzero
    rw [sum_filter]
    have hbound : ∑ b ∈ S.erase a, (-g b) ≤
        ∑ b ∈ S.erase a, (if g a * g b < 0 then |g b| else 0) := by
      apply sum_le_sum
      intro b _
      split_ifs with hneg
      · exact neg_le_abs _
      · exact neg_nonpos.mpr (nonneg_of_mul_nonneg_right (le_of_not_gt hneg) hp)
    rw [sum_neg_distrib] at hbound
    rw [← sum_erase_add _ _ ha]
    simp only [not_lt.mpr (mul_self_nonneg (g a)), ↓reduceIte, add_zero]
    linarith
  rcases lt_trichotomy (f a) 0 with hlt | heq | hgt
  · have hh := h (fun i => -f i) (by simp [he]) (neg_pos.mpr hlt)
    simpa [abs_of_neg hlt] using hh
  · rw [heq, abs_zero]
    exact sum_nonneg fun _ _ => abs_nonneg _
  · rw [abs_of_pos hgt]
    exact h f he hgt


lemma equal_products {x y u v : ℕ} (hx : 0 < x) (hu : 0 < u) (he : x*y = u*v)
    (hx3 : 3 ∣ x) (hy3 : ¬3 ∣ y) (hu3 : 3 ∣ u) (hv3 : ¬3 ∣ v)
    (hy : 0 < y) (hv : 0 < v) (hs : min x y = min u v) : x = u ∧ y = v := by
  rcases le_total x y with h1 | h1 <;> rcases le_total u v with h2 | h2
  · rw [min_eq_left h1, min_eq_left h2] at hs
    subst u
    exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hx he⟩
  · rw [min_eq_left h1, min_eq_right h2] at hs
    exact (hv3 (hs ▸ hx3)).elim
  · rw [min_eq_right h1, min_eq_left h2] at hs
    exact (hy3 (hs.symm ▸ hu3)).elim
  · rw [min_eq_right h1, min_eq_right h2] at hs
    subst v
    exact ⟨Nat.eq_of_mul_eq_mul_right hy he, rfl⟩

lemma unbalanced_abs {d e : ℕ} (hd : 0 < d) (he : 0 < e)
    (h : 8*min (3*d) e ≤ max (3*d) e) :
    |(-1 : ℤ)^(e-1) * ((3*d).choose (e-1) : ℤ) +
        (-1 : ℤ)^d * (e.choose (3*d-1) : ℤ)| =
      ((max (3*d) e).choose (min (3*d) e - 1) : ℤ) := by
  rcases le_total (3*d) e with hde | hde
  · rw [min_eq_left hde, max_eq_right hde] at h ⊢
    rw [Nat.choose_eq_zero_of_lt (by omega : 3*d < e-1)]
    simp [abs_mul, abs_pow]
  · rw [min_eq_right hde, max_eq_left hde] at h ⊢
    rw [Nat.choose_eq_zero_of_lt (by omega : e < 3*d-1)]
    simp [abs_mul, abs_pow]


lemma common_divisor {α : Type*} [DecidableEq α] {S : Finset α} {f : α → ℤ}
    (hz : ∑ b ∈ S, f b = 0) (a : α) (ha : a ∈ S)
    (m : ℤ) (hm : ∀ b ∈ S, b ≠ a → m ∣ f b) : m ∣ f a := by
  have h : m ∣ ∑ b ∈ S.erase a, f b :=
    Finset.dvd_sum (fun b hb => hm b (mem_erase.mp hb).2 (mem_erase.mp hb).1)
  rw [← sum_erase_add _ _ ha] at hz
  rw [eq_neg_of_add_eq_zero_right hz]
  exact dvd_neg.mpr h

lemma near_factor {S : Finset (ℕ × ℕ)} {N : ℕ} (hn : 0 < N) (hs : S.Nonempty)
    (hm : ∀ b ∈ S, b.1 * b.2 = N ∧ ¬3 ∣ b.2)
    (f : ℕ × ℕ → ℤ) (hf : ∀ b ∈ S, f b =
      (-1 : ℤ)^(b.2-1) * ((3*b.1).choose (b.2-1) : ℤ) +
      (-1 : ℤ)^b.1 * (b.2.choose (3*b.1-1) : ℤ))
    (hz : ∑ b ∈ S, f b = 0) :
    ∃ b ∈ S, max (3*b.1) b.2 < 8*min (3*b.1) b.2 := by
  by_contra! h
  let s (b : ℕ × ℕ) := min (3*b.1) b.2
  let L (b : ℕ × ℕ) := max (3*b.1) b.2
  have hpos (b) (hb : b ∈ S) : 0 < b.1 ∧ 0 < b.2 := by
    have hprod := (hm b hb).1
    constructor <;> by_contra! hzero <;> simp [show _ = 0 from Nat.eq_zero_of_le_zero hzero] at hprod <;> omega
  have he (b) (hb : b ∈ S) : s b * L b = 3*N := by
    dsimp [s,L]
    rw [min_mul_max, mul_assoc, (hm b hb).1]
  have ha (b) (hb : b ∈ S) : |f b| = ((L b).choose (s b - 1) : ℤ) := by
    rw [hf b hb]
    exact unbalanced_abs (hpos b hb).1 (hpos b hb).2 (h b hb)
  have hlt (a) (ha' : a ∈ S) (b) (hb : b ∈ S) (hlt : s a < s b) :
      2 * |f a| ≤ |f b| := by
    have hp : 0 < s a := lt_min (by have := (hpos a ha').1; omega) (hpos a ha').2
    have hg := factor_gap (L := L a) (N := L b) hp hlt (h b hb) ((he a ha').trans (he b hb).symm)
    rw [ha a ha', ha b hb]
    exact_mod_cast hg
  refine sum_ne_zero_of_gaps hs ?_ ?_ hz
  · intro a ha'
    rw [ha a ha']
    have hsL : s a - 1 ≤ L a := (Nat.sub_le _ _).trans min_le_max
    exact_mod_cast Nat.choose_pos hsL
  · intro a ha' b hb hab
    rcases lt_trichotomy (s a) (s b) with h1 | h1 | h1
    · exact Or.inl (hlt a ha' b hb h1)
    · have heq : (3*a.1)*a.2 = (3*b.1)*b.2 := by
        rw [mul_assoc,mul_assoc,(hm a ha').1,(hm b hb).1]
      have hh := equal_products (by have := (hpos a ha').1; omega)
        (by have := (hpos b hb).1; omega) heq (dvd_mul_right _ _) (hm a ha').2
        (dvd_mul_right _ _) (hm b hb).2 (hpos a ha').2 (hpos b hb).2 h1
      exact (hab (Prod.ext (by omega) hh.2)).elim
    · exact Or.inr (hlt b hb a ha' h1)


open Polynomial

-- The divisor identity is due to @perturbedmuffin (note 495690).
-- See also @RoaringRagnar, PR 105075, and @bdharris26, PR 206840.
-- We derive it here directly, starting with Pascal recurrence.
lemma pascal_coeff (n i : ℕ) :
    ((1-X : ℤ[X])^n).coeff i = (-1:ℤ)^i * (n.choose i : ℤ) := by
  induction n generalizing i with
  | zero =>
    cases i <;> simp [coeff_one]
  | succ n ih =>
    rw [pow_succ',sub_mul,one_mul,coeff_sub]
    cases i with
    | zero => simp [ih]
    | succ i =>
      rw [coeff_X_mul,ih,ih,Nat.choose_succ_succ,Nat.cast_add,pow_succ]
      ring

lemma pos_coeff (N d : ℕ) (hd : 0 < d) (h : d ≤ N) :
    ((X^d * (1-X^d)^(3*d) : ℤ[X]).coeff N) =
      if d ∣ N then (-1:ℤ)^(N/d-1) * ((3*d).choose (N/d-1) : ℤ) else 0 := by
  have hpoly : (1-X^d : ℤ[X])^(3*d) = expand ℤ d ((1-X)^(3*d)) := by
    simp [expand_X]
  rw [coeff_X_pow_mul', if_pos h, hpoly, coeff_expand hd]
  simp only [Nat.dvd_sub_iff_left h (dvd_refl _)]
  by_cases hdiv : d ∣ N
  · obtain ⟨e,rfl⟩ := hdiv
    rw [if_pos (dvd_mul_right _ _), if_pos (dvd_mul_right _ _),
        show d*e-d = d*(e-1) by rw [Nat.mul_sub_left_distrib,mul_one],
        Nat.mul_div_cancel_left _ hd, Nat.mul_div_cancel_left _ hd, pascal_coeff]
  · rw [if_neg hdiv,if_neg hdiv]

lemma neg_coeff (N d : ℕ) (hd : 0 < d) :
    (if 3*d^2-d ≤ N ∧ d ∣ N-(3*d^2-d) then
      (-1:ℤ)^d * ((3*d+(N-(3*d^2-d))/d-1).choose ((N-(3*d^2-d))/d) : ℤ) else 0) =
      if d ∣ N then (-1:ℤ)^d * ((N/d).choose (3*d-1) : ℤ) else 0 := by
  rw [show 3*d^2-d = d*(3*d-1) by rw [Nat.mul_sub_left_distrib,mul_one]; congr 1; ring]
  by_cases h : d ∣ N
  · rw [if_pos h]
    obtain ⟨e,rfl⟩ := h
    rw [Nat.mul_div_cancel_left _ hd, ← Nat.mul_sub_left_distrib,
      Nat.mul_div_cancel_left _ hd]
    simp only [Nat.mul_le_mul_left_iff hd, and_iff_left (dvd_mul_right _ _)]
    split_ifs with he
    · rw [show 3*d+(e-(3*d-1))-1=e by omega,Nat.choose_symm he]
    · simp [Nat.choose_eq_zero_of_lt (not_le.mp he)]
  · rw [if_neg h,if_neg]
    exact fun z => h ((Nat.dvd_sub_iff_left z.1 (dvd_mul_right _ _)).mp z.2)

lemma all_pairs {N : ℕ} (hn : 0 < N) :
    a N = ∑ b ∈ N.divisorsAntidiagonal,
      ((-1:ℤ)^(b.2-1) * ((3*b.1).choose (b.2-1) : ℤ) +
       (-1:ℤ)^b.1 * (b.2.choose (3*b.1-1) : ℤ)) := by
  have hd : (Icc 1 N).filter (fun d => d ∣ N) = N.divisors := by
    ext d
    rw [mem_filter,mem_Icc,Nat.mem_divisors]
    exact ⟨fun h => ⟨h.2,hn.ne'⟩, fun h =>
      ⟨⟨Nat.pos_of_dvd_of_pos h.1 hn,Nat.le_of_dvd hn h.1⟩,h.1⟩⟩
  unfold a
  rw [if_neg hn.ne',zero_add, ← sum_add_distrib,
    Nat.sum_divisorsAntidiagonal (fun d e =>
        (-1:ℤ)^(e-1) * ((3*d).choose (e-1) : ℤ) +
        (-1:ℤ)^d * (e.choose (3*d-1) : ℤ)), ← hd, sum_filter]
  apply sum_congr rfl
  intro d h
  obtain ⟨hdp,hdn⟩ := mem_Icc.mp h
  rw [pos_coeff _ _ hdp hdn,neg_coeff _ _ hdp]
  split_ifs <;> simp


lemma cancellation {N : ℕ} (hn : 0 < N) :
    a N = ∑ b ∈ N.divisorsAntidiagonal with ¬ 3 ∣ b.2,
      ((-1:ℤ)^(b.2-1) * ((3*b.1).choose (b.2-1) : ℤ) +
       (-1:ℤ)^b.1 * (b.2.choose (3*b.1-1) : ℤ)) := by
  let S := N.divisorsAntidiagonal.filter (fun b => 3 ∣ b.2)
  let j (b : ℕ × ℕ) := (b.2/3,3*b.1)
  have hm (b) (hb : b ∈ S) : j b ∈ S := by
    obtain ⟨hd,he⟩ := mem_filter.mp hb
    refine mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨?_,hn.ne'⟩,dvd_mul_right _ _⟩
    change b.2/3*(3*b.1) = N
    rw [← mul_assoc,Nat.div_mul_cancel he,mul_comm]
    exact (Nat.mem_divisorsAntidiagonal.mp hd).1
  have hi (b) (hb : b ∈ S) : j (j b) = b := by
    simp [j,Nat.mul_div_cancel' (mem_filter.mp hb).2]
  have hp : ∑ b ∈ S, (-1:ℤ)^(b.2-1) * ((3*b.1).choose (b.2-1) : ℤ) =
      - ∑ b ∈ S, (-1:ℤ)^b.1 * (b.2.choose (3*b.1-1) : ℤ) := by
    rw [← sum_neg_distrib]
    refine sum_bij' (fun b _ => j b) (fun b _ => j b) hm hm hi hi ?_
    rintro ⟨d,e⟩ hb
    obtain ⟨hde,hd⟩ := mem_filter.mp hb
    have he : e ≠ 0 := Nat.right_ne_zero_of_mem_divisorsAntidiagonal hde
    change 3 ∣ e at hd
    obtain ⟨i,rfl⟩ := hd
    have hi3 : (-1:ℤ)^(3*i-1) = -(-1:ℤ)^i := by
      have h : (-1:ℤ)^(3*i-1)*(-1) = (-1:ℤ)^i := by
        rw [← pow_succ,show 3*i-1+1=3*i by omega,pow_mul]
        norm_num
      linarith
    simp [j,hi3]
  rw [all_pairs hn,← sum_filter_add_sum_filter_not _ (fun b => 3 ∣ b.2)]
  apply add_eq_right.mpr
  rw [sum_add_distrib,hp,neg_add_cancel]

lemma nonunit_formula {N : ℕ} (hn : 0 < N) :
    a N = 1 + ∑ b ∈ N.divisorsAntidiagonal with ¬3 ∣ b.2 ∧ 1 < b.2,
      ((-1:ℤ)^(b.2-1) * ((3*b.1).choose (b.2-1) : ℤ) +
       (-1:ℤ)^b.1 * (b.2.choose (3*b.1-1) : ℤ)) := by
  let V := N.divisorsAntidiagonal.filter (fun b => ¬3 ∣ b.2)
  have hv : (N,1) ∈ V :=
    mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one _,hn.ne'⟩,by change ¬3 ∣ 1; decide⟩
  have hV : V.erase (N,1) = N.divisorsAntidiagonal.filter (fun b => ¬3 ∣ b.2 ∧ 1 < b.2) := by
    ext b
    simp only [V,mem_erase,mem_filter,Nat.mem_divisorsAntidiagonal]
    constructor
    · rintro ⟨hne,h,h3⟩
      refine ⟨h,h3,?_⟩
      by_contra! hle
      have h1 : b.2 = 1 := by
        have : b.2 ≠ 0 := by intro he; exact h3 (by rw [he]; exact dvd_zero _)
        omega
      apply hne
      exact Prod.ext (by simpa [h1] using h.1) h1
    · rintro ⟨h,h3,he⟩
      exact ⟨by rintro rfl; simp at he,h,h3⟩
  rw [cancellation hn, ← add_sum_erase _ _ hv, hV]
  simp [Nat.choose_eq_zero_of_lt (by omega : 1 < 3*N-1)]


lemma second_dvd {d e k M : ℕ} (h : d*e = 3^k*M) (he : ¬3 ∣ e) : e ∣ M := by
  have hc := ((Nat.prime_three.coprime_iff_not_dvd.mpr he).symm).pow_right k
  exact hc.dvd_of_dvd_mul_left ⟨d,by rw [← h, mul_comm]⟩

lemma near_bounds {k M d e : ℕ} (hm : 0 < M) (he : ¬3 ∣ e)
    (h : d*e = 3^k*M) (hne : max (3*d) e < 8 * min (3*d) e) :
    3^(k+1) < 8*M ∧ ∀ p : ℕ, p.Prime → p ∣ M → p*p < 24*(3^k*M) := by
  have hle := Nat.le_of_dvd hm (second_dvd h he)
  have hp : 0 < e := Nat.pos_of_dvd_of_pos (second_dvd h he) hm
  have hpow : 3^k ≤ d := by
    apply Nat.le_of_mul_le_mul_right _ hp
    rw [h]
    exact Nat.mul_le_mul_left _ hle
  constructor
  · rw [pow_succ']
    omega
  · intro p hprime hdvd
    have hd : p ∣ d*e := by rw [h]; exact dvd_mul_of_dvd_right hdvd _
    have hpm : p ≤ max (3*d) e := by
      rcases hprime.dvd_mul.mp hd with h1 | h1
      · have hdpos : 0 < d := lt_of_lt_of_le (by positivity) hpow
        have := Nat.le_of_dvd hdpos h1
        omega
      · exact (Nat.le_of_dvd hp h1).trans (le_max_right _ _)
    calc
      _ ≤ max (3*d) e * max (3*d) e := Nat.mul_le_mul hpm hpm
      _ < 8 * min (3*d) e * max (3*d) e :=
        Nat.mul_lt_mul_of_pos_right hne (lt_of_lt_of_le hp (le_max_right _ _))
      _ = _ := by rw [mul_assoc,min_mul_max,← h]; ring

lemma choose_dvd_top {p x y r : ℕ} (hp : p.Prime) (h : p^r ∣ x)
    (hy : 0 < y) (hpy : p ∣ y) : p^r ∣ x.choose (y-1) := by
  have hg : ¬p ∣ y-1 := by
    intro hd
    have ha := Nat.dvd_sub hpy hd
    rw [show y-(y-1) = 1 by omega] at ha
    exact hp.not_dvd_one ha
  have hc := (hp.coprime_iff_not_dvd.mpr hg).pow_left r
  apply hc.dvd_of_dvd_mul_left
  have h1 : 1 < y := lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd hy hpy)
  cases x with
  | zero => simp [Nat.choose_eq_zero_of_lt (by omega : 0 < y-1)]
  | succ x =>
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : y-1 ≠ 0)
    rw [hk,mul_comm,← Nat.add_one_mul_choose_eq]
    exact dvd_mul_of_dvd_left h _

lemma choose_dvd_bottom {p x y r : ℕ} (hp : p.Prime) (h : p^r ∣ y)
    (hy : 0 < y) (hx : p ∣ x) (hpy : p ∣ y) : p^r ∣ x.choose (y-1) := by
  by_cases hh : y-1 ≤ x
  · have hg : ¬p ∣ x-(y-1) := by
      intro hd
      have ha := Nat.dvd_sub (show p ∣ x+y from dvd_add hx hpy) hd
      rw [show x+y-(x-(y-1)) = 2*y-1 by omega] at ha
      have hb := Nat.dvd_sub (show p ∣ 2*y from dvd_mul_of_dvd_right hpy 2) ha
      rw [show 2*y-(2*y-1) = 1 by omega] at hb
      exact hp.not_dvd_one hb
    have hc := (hp.coprime_iff_not_dvd.mpr hg).pow_left r
    apply hc.dvd_of_dvd_mul_left
    rw [mul_comm,← Nat.choose_succ_right_eq, show y-1+1=y by omega]
    exact dvd_mul_of_dvd_right h _
  · simp [Nat.choose_eq_zero_of_lt (not_le.mp hh)]


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/Erdos700.erdos_700.parts.iii.R1.lean#L57-L80 (via LTS Wiki)
lemma choose_prime_pow_modEq {p : ℕ} (hp : p.Prime) :
    ∀ (a n : ℕ), p ^ a ∣ n → n.choose (p ^ a) ≡ n / p ^ a [MOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  intro a
  induction a with
  | zero =>
    intro n _
    rw [pow_zero, Nat.choose_one_right, Nat.div_one]
  | succ a ih =>
    intro n hn
    have hpn : p ∣ n := (dvd_pow_self p (Nat.succ_ne_zero a)).trans hn
    have hlucas : n.choose (p ^ (a + 1)) ≡
        (n % p).choose (p ^ (a + 1) % p) * (n / p).choose (p ^ (a + 1) / p) [MOD p] :=
      Choose.choose_modEq_choose_mod_mul_choose_div_nat
    have h1 : n % p = 0 := Nat.mod_eq_zero_of_dvd hpn
    have h2 : p ^ (a + 1) % p = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self p (Nat.succ_ne_zero a))
    have h3 : p ^ (a + 1) / p = p ^ a := by
      rw [pow_succ]
      exact Nat.mul_div_cancel _ hp.pos
    rw [h1, h2, h3, Nat.choose_zero_right, one_mul] at hlucas
    have hdiv : p ^ a ∣ n / p := Nat.dvd_div_of_mul_dvd (by rw [← pow_succ']; exact hn)
    have hih := ih (n / p) hdiv
    rw [Nat.div_div_eq_div_mul, ← pow_succ'] at hih
    exact hlucas.trans hih

lemma shared_divisor {p x y r : ℕ} (hp : p.Prime) (hx : 0 < x)
    (hy : 0 < y) (hpx : p ∣ x) (hpy : p ∣ y) (h : p^r ∣ x ∨ p^r ∣ y)
    (i j : ℕ) : (p:ℤ)^r ∣ (-1:ℤ)^i * (x.choose (y-1) : ℤ) +
        (-1:ℤ)^j * (y.choose (x-1) : ℤ) := by
  have h1 : p^r ∣ x.choose (y-1) := h.elim
    (fun hd => choose_dvd_top hp hd hy hpy) (fun hd => choose_dvd_bottom hp hd hy hpx hpy)
  have h2 : p^r ∣ y.choose (x-1) := h.elim
    (fun hd => choose_dvd_bottom hp hd hx hpy hpx) (fun hd => choose_dvd_top hp hd hx hpx)
  exact dvd_add (dvd_mul_of_dvd_right (by exact_mod_cast h1) _)
    (dvd_mul_of_dvd_right (by exact_mod_cast h2) _)

lemma center_nondiv {p t s : ℕ} (hp : p.Prime) (ht : ¬p ∣ t) :
    ¬p^(s+1) ∣ (t*p^s).choose (p^s-1) := by
  have hpos : 0 < p^s := Nat.pow_pos hp.pos
  have hl := choose_prime_pow_modEq hp s (t*p^s) (dvd_mul_left _ _)
  rw [Nat.mul_div_cancel _ hpos] at hl
  intro h
  apply ht
  rw [← Nat.modEq_zero_iff_dvd]
  apply hl.symm.trans
  rw [Nat.modEq_zero_iff_dvd]
  apply Nat.dvd_of_mul_dvd_mul_right hpos
  have hd := dvd_mul_of_dvd_left h (t*p^s-(p^s-1))
  rwa [pow_succ',← Nat.choose_succ_right_eq, show p^s-1+1=p^s by omega] at hd

lemma center_term {p k s : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) :
    ¬(p:ℤ)^(s+1) ∣
      (-1:ℤ)^(p^s-1) * ((3*(3^k*p^s)).choose (p^s-1) : ℤ) +
      (-1:ℤ)^(3^k*p^s) * ((p^s).choose (3*(3^k*p^s)-1) : ℤ) := by
  have ht : ¬p ∣ 3^(k+1) := fun hd =>
    hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow hd))
  have h1 : 1 ≤ 3^k := Nat.pow_pos (by decide)
  have h2 : p^s ≤ 3^k*p^s := Nat.le_mul_of_pos_left _ h1
  have hpos : 0 < p^s := Nat.pow_pos hp.pos
  rw [Nat.choose_eq_zero_of_lt (by omega : p^s < 3*(3^k*p^s)-1),Nat.cast_zero,
    mul_zero,add_zero,((isUnit_one.neg).pow _).dvd_mul_left, ← mul_assoc, ← pow_succ']
  exact_mod_cast center_nondiv (s:=s) hp ht

lemma edge_dvd {p k s j : ℕ} (hp : p.Prime) (he : 3^(k+1)+1 < p^(2*s)) :
    ((p:ℤ)^j ∣
      (-1:ℤ)^(p^(2*s)-1) * ((3*3^k).choose (p^(2*s)-1) : ℤ) +
      (-1:ℤ)^(3^k) * ((p^(2*s)).choose (3*3^k-1) : ℤ)) ↔
      j ≤ 2*s - (3^(k+1)-1).factorization p := by
  have h1 : 1 ≤ 3^k := Nat.pow_pos (by decide)
  have ht : 1 < 3^(k+1) := by rw [pow_succ']; omega
  have hle : 3^(k+1)-1 ≤ p^(2*s) := by omega
  rw [← pow_succ',Nat.choose_eq_zero_of_lt (by omega : 3^(k+1) < p^(2*s)-1),
    Nat.cast_zero,mul_zero,zero_add,((isUnit_one.neg).pow _).dvd_mul_left]
  have h := hp.pow_dvd_iff_le_factorization (k:=j) (Nat.choose_pos hle).ne'
  rw [Nat.factorization_choose_prime_pow hp hle (by omega)] at h
  exact_mod_cast h


lemma square_obstruction {p k s : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hs : 0 < s) (hedge : 3^(k+1)+1 < p^(2*s))
    (S : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℤ)
    (hS : ∀ d e : ℕ, (d,e) ∈ S ↔ d*e = 3^k*p^(2*s) ∧ ¬3 ∣ e ∧ 1 < e)
    (hf : ∀ b ∈ S, f b = (-1:ℤ)^(b.2-1) * ((3*b.1).choose (b.2-1) : ℤ) +
      (-1:ℤ)^b.1 * (b.2.choose (3*b.1-1) : ℤ))
    (hz : ∑ b ∈ S, f b = 0) :
    (3^(k+1)-1).factorization p = s := by
  let E := (3^k,p^(2*s))
  let C := (3^k*p^s,p^s)
  have h3 (i : ℕ) : ¬3 ∣ p^i := fun hd =>
    hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
      (Nat.prime_three.dvd_of_dvd_pow hd)).symm
  have hE : E ∈ S := (hS _ _).mpr ⟨rfl,h3 _,one_lt_pow₀ hp.one_lt (by omega)⟩
  have hC : C ∈ S := (hS _ _).mpr ⟨by rw [mul_assoc,← pow_add,two_mul],
    h3 _,one_lt_pow₀ hp.one_lt hs.ne'⟩
  have hint (b : ℕ × ℕ) (hb : b ∈ S) (hne : b ≠ E) (j : ℕ)
      (hj : j ≤ s ∨ j = s+1 ∧ b ≠ C) : (p:ℤ)^j ∣ f b := by
    rw [hf b hb]
    rcases b with ⟨d,e⟩
    obtain ⟨he,hnd,hgt⟩ := (hS _ _).mp hb
    obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow hp).mp (second_dvd he hnd)
    have hd : d = 3^k * p^(2*s-i) := by
      apply Nat.eq_of_mul_eq_mul_right (show 0 < p^i from Nat.pow_pos hp.pos)
      rw [he, mul_assoc,← pow_add, Nat.sub_add_cancel hi]
    subst d
    have hni : i ≠ 2*s := by
      intro htop
      apply hne
      rw [htop]
      simp [E]
    have hi0 : 0 < i := Nat.pos_of_ne_zero (by rintro rfl; simp at hgt)
    have hsub : 0 < 2*s-i := by omega
    have hm : j ≤ 2*s-i ∨ j ≤ i := by
      rcases hj with h | ⟨h,hc⟩
      · omega
      · have his : i ≠ s := by
          intro heq
          apply hc
          rw [heq,show 2*s-s=s by omega]
        omega
    have hp1 : p ∣ 3*(3^k*p^(2*s-i)) :=
      dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self _ hsub.ne') _) _
    have hp2 := dvd_pow_self p hi0.ne'
    exact shared_divisor hp (by have := hp.pos; positivity) (show 0 < p^i from Nat.pow_pos hp.pos)
      hp1 hp2 (hm.imp
        (fun hl => dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (pow_dvd_pow p hl) _) _)
        (fun hl => pow_dvd_pow p hl)) _ _
  have edge (j : ℕ) : (p:ℤ)^j ∣ f E ↔ j ≤ 2*s-(3^(k+1)-1).factorization p := by
    rw [hf E hE]
    exact edge_dvd hp hedge
  have hu := (edge s).mp (common_divisor hz E hE _ (fun b hb hne => hint b hb hne s (Or.inl le_rfl)))
  have hl : ¬s+1 ≤ 2*s-(3^(k+1)-1).factorization p := by
    intro h
    have hc : (p:ℤ)^(s+1) ∣ f C := by
      apply common_divisor hz C hC
      intro b hb hne
      by_cases he : b = E
      · rw [he]
        exact (edge _).mpr h
      · exact hint b hb he _ (Or.inr ⟨rfl,hne⟩)
    rw [hf C hC] at hc
    exact center_term hp hp3 hc
  omega


lemma last_row {p : ℕ} (hp : p.Prime) (i : ℕ) (hi : i < p^2) :
    ((p^2-1).choose i : ZMod p) = (-1:ZMod p)^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h := hp.dvd_choose_pow (Nat.succ_ne_zero i) hi.ne
    have h0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
    have hrec := Nat.choose_succ_succ' (p^2-1) i
    rw [show p^2-1+1=p^2 by omega] at hrec
    rw [hrec,Nat.cast_add,ih (by omega)] at h0
    rw [pow_succ (-1:ZMod p),mul_neg_one]
    exact eq_neg_of_add_eq_zero_right h0

lemma no_power_three {p k : ℕ} (hp : 2 < p) (h : 3^(k+1) + p = p^2 + 1) : False := by
  have hpos : 0 < k := by
    by_contra! hle
    rw [show k = 0 by omega] at h
    norm_num at h
    nlinarith [Nat.mul_le_mul_left p (show 3 ≤ p by omega)]
  have hn : 9 ∣ 3^(k+1) :=
    show 3^2 ∣ 3^(k+1) from pow_dvd_pow 3 (by omega)
  have he := congrArg (fun x : ℕ => (x : ZMod 9)) h
  simp only [Nat.cast_add, Nat.cast_one, (ZMod.natCast_eq_zero_iff _ _).mpr hn,
    zero_add] at he
  rw [Nat.cast_pow] at he
  have hbad : ∀ x : ZMod 9, x ≠ x^2+1 := by decide
  exact hbad p he

lemma unequal_bins {p k : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (htop : 3^(k+1)+1 < p^2) (hd : p ∣ 3^(k+1)-1) :
    (3^(k+1)*p).choose (p-1) ≠ (p^2).choose (3^(k+1)-1) := by
  let t := 3^(k+1)
  have ht : 1 < t := one_lt_pow₀ (by decide) (Nat.succ_ne_zero k)
  obtain ⟨u,hu⟩ := hd
  change t-1 = p*u at hu
  have hu' : t = p*u+1 := by omega
  have hup : u < p := by
    apply Nat.lt_of_mul_lt_mul_left (a:=p)
    rw [← hu,← sq]
    change t+1 < p^2 at htop
    omega
  have htp : t*p-(p-1) = (t-1)*p+1 := by
    rw [Nat.sub_mul,one_mul]
    have h := Nat.le_mul_of_pos_left p (by omega : 0 < t)
    omega
  intro he
  change (t*p).choose (p-1) = (p^2).choose (t-1) at he
  have h1 := Nat.choose_succ_right_eq (t*p) (p-1)
  rw [show p-1+1=p by omega,htp,he] at h1
  have h2 := Nat.add_one_mul_choose_eq (p^2-1) (t-2)
  rw [show p^2-1+1=p^2 by omega, show t-2+1=t-1 by omega] at h2
  have h3 : u * (t*p).choose p = ((t-1)*p+1) * (p^2-1).choose (t-2) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < p^2 from Nat.pow_pos hp.pos)
    calc
      _ = ((t*p).choose p * p) * (p*u) := by ring
      _ = ((p^2).choose (t-1)*((t-1)*p+1)) * (t-1) := by rw [h1,← hu]
      _ = ((t-1)*p+1) * ((p^2).choose (t-1)*(t-1)) := by ring
      _ = _ := by rw [← h2]; ring
  have hL := choose_prime_pow_modEq hp 1 (t*p) (by rw [pow_one]; exact dvd_mul_left _ _)
  rw [pow_one,Nat.mul_div_cancel _ hp.pos] at hL
  have htcast : (t:ZMod p) = 1 := by rw [hu']; simp
  have hod : Odd (t-2) := by
    have hodd : Odd t := Odd.pow (by decide : Odd (3:ℕ))
    rw [Nat.odd_iff] at hodd ⊢
    omega
  have hlast := last_row hp (t-2) (by change t+1 < p^2 at htop; omega)
  rw [hod.neg_one_pow] at hlast
  have hcast := congrArg (fun x : ℕ => (x : ZMod p)) h3
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,ZMod.natCast_self,
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr hL,htcast,hlast,mul_zero,zero_add,
    one_mul,mul_one] at hcast
  have hu0 : p ∣ u+1 := by
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_one,hcast,neg_add_cancel]
  have hsum : u+1 = p := le_antisymm (by omega) (Nat.le_of_dvd (by omega) hu0)
  apply no_power_three (k:=k) hp2
  change t+p=p^2+1
  rw [hu']
  nlinarith


lemma pair_nonzero {d e : ℕ} (hd : 0 < d) (he : 0 < e) (h3 : ¬3 ∣ e) :
    (-1:ℤ)^(e-1) * ((3*d).choose (e-1) : ℤ) +
      (-1:ℤ)^d * (e.choose (3*d-1) : ℤ) ≠ 0 := by
  by_cases h : e+1 < 3*d
  · rw [Nat.choose_eq_zero_of_lt (by omega : e < 3*d-1)]
    simp [ne_of_gt (Nat.choose_pos (by omega : e-1 ≤ 3*d))]
  by_cases h' : 3*d+1 < e
  · rw [Nat.choose_eq_zero_of_lt (by omega : 3*d < e-1)]
    simp [ne_of_gt (Nat.choose_pos (by omega : 3*d-1 ≤ e))]
  have hne : e ≠ 3*d := by rintro rfl; exact h3 (dvd_mul_right _ _)
  have hs : (-1:ℤ)^(e-1) = (-1:ℤ)^d := by
    apply neg_one_pow_congr
    rw [Nat.even_iff,Nat.even_iff]
    omega
  rw [hs,← mul_add]
  have hpos : 0 < ((3*d).choose (e-1) : ℤ) := by
    exact_mod_cast Nat.choose_pos (by omega : e-1 ≤ 3*d)
  exact mul_ne_zero (by simp) (by positivity)

lemma not_one_prime {p k : ℕ} (hp : p.Prime) (hp3 : ¬3 ∣ p)
    (S : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℤ)
    (hS : ∀ d e : ℕ, (d,e) ∈ S ↔ d*e = 3^k*p ∧ ¬3 ∣ e ∧ 1 < e)
    (hf : ∀ b ∈ S, f b = (-1:ℤ)^(b.2-1) * ((3*b.1).choose (b.2-1) : ℤ) +
      (-1:ℤ)^b.1 * (b.2.choose (3*b.1-1) : ℤ))
    (hz : ∑ b ∈ S, f b = 0) : False := by
  have hmem : (3^k,p) ∈ S := (hS _ _).mpr ⟨rfl,hp3,hp.one_lt⟩
  have hs : S = {(3^k,p)} := by
    ext ⟨d,e⟩
    rw [mem_singleton]
    constructor
    · intro he
      obtain ⟨h1,h2,h3⟩ := (hS _ _).mp he
      rcases (Nat.dvd_prime hp).mp (second_dvd h1 h2) with hu | rfl
      · omega
      · exact Prod.ext (Nat.eq_of_mul_eq_mul_right hp.pos h1) rfl
    · rintro he
      rwa [he]
  rw [hs,sum_singleton,hf _ hmem] at hz
  exact pair_nonzero (Nat.pow_pos (by decide : 0 < 3)) hp.pos hp3 hz

lemma square_set {p k : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (S : Finset (ℕ × ℕ))
    (hS : ∀ d e : ℕ, (d,e) ∈ S ↔ d*e = 3^k*p^2 ∧ ¬3 ∣ e ∧ 1 < e) :
    S = {(3^k*p,p),(3^k,p^2)} := by
  have h3 : ¬3 ∣ p := fun hd =>
    hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd).symm
  have h3' : ¬3 ∣ p^2 := fun h => h3 (Nat.prime_three.dvd_of_dvd_pow h)
  have hcent := (hS (3^k*p) p).mpr ⟨by ring,h3,hp.one_lt⟩
  have hend := (hS (3^k) (p^2)).mpr ⟨rfl,h3',one_lt_pow₀ hp.one_lt (by decide)⟩
  apply Finset.ext
  rintro ⟨d,e⟩
  rw [mem_insert,mem_singleton]
  constructor
  · intro hb
    obtain ⟨h1,h2,h3e⟩ := (hS _ _).mp hb
    obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow hp).mp (second_dvd h1 h2)
    interval_cases i
    · simp at h3e
    · rw [pow_one] at h1 ⊢
      exact Or.inl (Prod.ext (Nat.eq_of_mul_eq_mul_right hp.pos (h1.trans (by ring))) rfl)
    · exact Or.inr (Prod.ext (Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hp.pos) h1) rfl)
  · rintro (h | h) <;> rw [h] <;> assumption


lemma uniform_cutoff {k M : ℕ} (hm : 1 < M)
    (S : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℤ)
    (hs : S.Nonempty)
    (hS : ∀ d e : ℕ, (d,e) ∈ S ↔ d*e = 3^k*M ∧ ¬3 ∣ e ∧ 1 < e)
    (hf : ∀ b ∈ S, f b = (-1:ℤ)^(b.2-1) * ((3*b.1).choose (b.2-1) : ℤ) +
      (-1:ℤ)^b.1 * (b.2.choose (3*b.1-1) : ℤ))
    (hz : ∑ b ∈ S, f b = 0) (hpar : ∀ e, e ∣ M → 1 < e → (Odd e ↔ Odd M)) :
    3^(k+1)+1 < M := by
  by_contra! hbig
  have hsep (b) (hb : b ∈ S) : b.2 ≤ 3*b.1+1 ∧
      (-1:ℤ)^(b.2-1) = (-1:ℤ)^(M-1) := by
    obtain ⟨hp,h3,he⟩ := (hS b.1 b.2).mp hb
    have hd := second_dvd hp h3
    have hle := Nat.le_of_dvd (by omega : 0 < M) hd
    have hk : 3^k ≤ b.1 := by
      apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < b.2)
      rw [hp]
      exact Nat.mul_le_mul_left _ hle
    constructor
    · rw [pow_succ'] at hbig
      omega
    · apply neg_one_pow_congr
      have hp' := hpar _ hd he
      rw [Nat.odd_iff, Nat.odd_iff] at hp'
      rw [Nat.even_iff,Nat.even_iff]
      omega
  have hpos : 0 < ∑ b ∈ S, (((3*b.1).choose (b.2-1) : ℤ) +
      (b.2.choose (3*b.1-1) : ℤ)) := by
    apply sum_pos _ hs
    intro b hb
    have h := (hsep b hb).1
    exact add_pos_of_pos_of_nonneg (by exact_mod_cast Nat.choose_pos (by omega : b.2-1 ≤ 3*b.1))
      (by positivity)
  apply mul_ne_zero (show (-1:ℤ)^(M-1) ≠ 0 by simp) hpos.ne'
  rw [mul_sum,← hz]
  apply sum_congr rfl
  intro b hb
  obtain ⟨hg,hparity⟩ := hsep b hb
  rw [hf b hb,← hparity,mul_add]
  by_cases he : b.2 < 3*b.1-1
  · rw [Nat.choose_eq_zero_of_lt he]; simp
  have hm := ((hS b.1 b.2).mp hb).2
  have hne : b.2 ≠ 3*b.1 := fun h => hm.1 (by rw [h]; exact dvd_mul_right _ _)
  have hp : (-1:ℤ)^(b.2-1) = (-1:ℤ)^b.1 := by
    apply neg_one_pow_congr
    rw [Nat.even_iff,Nat.even_iff]
    omega
  rw [hp]

lemma prime_parity {p r : ℕ} (hp : p.Prime) (hr : 0 < r) :
    ∀ e, e ∣ p^r → 1 < e → (Odd e ↔ Odd (p^r)) := by
  intro e hd he
  obtain ⟨i,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
  have hi : i ≠ 0 := by rintro rfl; simp at he
  rw [Nat.odd_pow_iff hi,Nat.odd_pow_iff hr.ne']

lemma not_one_square {p k : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (S : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℤ)
    (hS : ∀ d e : ℕ, (d,e) ∈ S ↔ d*e = 3^k*p^2 ∧ ¬3 ∣ e ∧ 1 < e)
    (hf : ∀ b ∈ S, f b = (-1:ℤ)^(b.2-1) * ((3*b.1).choose (b.2-1) : ℤ) +
      (-1:ℤ)^b.1 * (b.2.choose (3*b.1-1) : ℤ))
    (hz : ∑ b ∈ S, f b = 0) : False := by
  have hshape := square_set hp hp3 S hS
  have hc : (3^k*p,p) ∈ S := by rw [hshape]; simp
  have he : (3^k,p^2) ∈ S := by rw [hshape]; simp
  have hpm : 1 < p^2 := one_lt_pow₀ hp.one_lt (by decide)
  have hcut := uniform_cutoff hpm S f ⟨_,hc⟩ hS hf hz (prime_parity hp (by decide))
  have hlt : p < p^2 := by nlinarith [hp.two_le]
  have hn : (3^k*p,p) ∉ ({(3^k,p^2)} : Finset (ℕ × ℕ)) := by simp [hlt.ne]
  have hzero := hz
  rw [hshape,sum_insert hn,sum_singleton,hf _ hc,hf _ he] at hzero
  simp only at hzero
  have ht3 : 3 ≤ 3^(k+1) := by
    rw [pow_succ']
    have : 0 < 3^k := by positivity
    omega
  have hp2 : p ≠ 2 := by intro heq; rw [heq] at hcut; omega
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  have htop := hcut
  have hv := square_obstruction (k:=k) (s:=1) hp hp3 (by decide) htop S f hS hf hz
  have ht : 1 < 3^(k+1) := one_lt_pow₀ (by decide) (Nat.succ_ne_zero k)
  have hd : p ∣ 3^(k+1)-1 :=
    (hp.dvd_iff_one_le_factorization (by omega : 3^(k+1)-1 ≠ 0)).mpr hv.ge
  have hpe : Even (p-1) := by rw [Nat.odd_iff] at hpodd; rw [Nat.even_iff]; omega
  have hkodd : Odd (3^k) := Odd.pow (by decide : Odd (3:ℕ))
  have hmp : p < 3^(k+1)*p-1 := by
    have h3 : 3 ≤ 3^(k+1) := by
      rw [pow_succ']
      have : 0 < 3^k := by positivity
      omega
    have := Nat.mul_le_mul_right p h3
    have := hp.two_le
    omega
  rw [← mul_assoc 3 (3^k) p,← pow_succ',hpe.neg_one_pow,hkodd.neg_one_pow,
      Nat.choose_eq_zero_of_lt hmp,Nat.choose_eq_zero_of_lt (by omega : 3^(k+1) < p^2-1)] at hzero
  simp only [Nat.cast_zero,mul_zero,add_zero,zero_add,one_mul,neg_one_mul] at hzero
  apply unequal_bins hp (by have := hp.two_le; omega) htop hd
  omega


lemma prime_sum {k p r : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (S : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℤ)
    (hS : ∀ d e : ℕ, (d,e) ∈ S ↔ d*e = 3^k*p^r ∧ ¬3 ∣ e ∧ 1 < e) :
    ∑ i ∈ Icc 1 r, f (3^k*p^(r-i),p^i) = ∑ b ∈ S, f b := by
  apply sum_bij (fun i _ => (3^k*p^(r-i),p^i))
  · intro i hi
    obtain ⟨hl,hu⟩ := mem_Icc.mp hi
    refine (hS _ _).mpr ⟨?_,?_,one_lt_pow₀ hp.one_lt (by omega)⟩
    · rw [mul_assoc,← pow_add,Nat.sub_add_cancel hu]
    · intro hd
      exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
        (Nat.prime_three.dvd_of_dvd_pow hd)).symm
  · intro i _ j _ he
    exact Nat.pow_right_injective hp.two_le (congrArg Prod.snd he)
  · rintro ⟨d,e⟩ he
    obtain ⟨h1,h2,h3⟩ := (hS _ _).mp he
    obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow hp).mp (second_dvd h1 h2)
    have hi0 : 1 ≤ i := Nat.pos_of_ne_zero (by rintro rfl; simp at h3)
    refine ⟨i,mem_Icc.mpr ⟨hi0,hi⟩,Prod.ext ?_ rfl⟩
    apply Nat.eq_of_mul_eq_mul_right (show 0 < p^i from Nat.pow_pos hp.pos)
    change 3^k*p^(r-i)*p^i = d*p^i
    rw [h1,mul_assoc,← pow_add,Nat.sub_add_cancel hi]
  · intros; rfl

lemma forward_factors {k M : ℕ} (hm : 1 < M) (h3 : ¬3 ∣ M)
    (S : Finset (ℕ × ℕ))
    (hS : ∀ d e : ℕ, (d,e) ∈ S ↔ d*e = 3^k*M ∧ ¬3 ∣ e ∧ 1 < e) :
    S.Nonempty := ⟨(3^k,M),(hS _ _).mpr ⟨rfl,h3,hm⟩⟩


/-- Prime powers of exponent at least three. Only the short range of powers of
three remains. For even exponents there is also an exact valuation constraint. -/
def H1 : Prop :=
  ∀ k p r : ℕ, p.Prime → p ≠ 3 → 3 ≤ r → 3^(k+1)+1 < p^r →
    (∀ s : ℕ, r = 2*s → (3^(k+1)-1).factorization p = s) →
    (∑ i ∈ Icc 1 r,
      ((-1:ℤ)^(p^i-1) * ((3*(3^k*p^(r-i))).choose (p^i-1) : ℤ) +
        (-1:ℤ)^(3^k*p^(r-i)) * ((p^i).choose (3*(3^k*p^(r-i))-1) : ℤ))) ≠ 0

/-- Mixed cofactors. An input needs a near-balanced factorization and bounded
prime divisors. No term may beat all terms of opposite sign combined or be
isolated by a congruence. The remaining question is entirely about integers. -/
def H2 : Prop :=
  ∀ k M : ℕ, 1 < M → ¬3 ∣ M → ¬IsPrimePow M → 3^(k+1) < 8*M →
    (Odd M → 3^(k+1)+1 < M) →
    (∀ p : ℕ, p.Prime → p ∣ M → p*p < 24*(3^k*M)) →
    let S := (3^k*M).divisorsAntidiagonal.filter (fun b => ¬3 ∣ b.2 ∧ 1 < b.2)
    let f := fun b : ℕ × ℕ =>
      (-1:ℤ)^(b.2-1) * ((3*b.1).choose (b.2-1) : ℤ) +
      (-1:ℤ)^b.1 * (b.2.choose (3*b.1-1) : ℤ)
    (∃ b ∈ S, max (3*b.1) b.2 < 8*min (3*b.1) b.2) →
    (∀ a ∈ S, |f a| ≤ ∑ b ∈ S with f a * f b < 0, |f b|) →
    (∀ a ∈ S, ∀ m : ℤ, (∀ b ∈ S, b ≠ a → m ∣ f b) → m ∣ f a) →
    ∑ b ∈ S, f b ≠ 0

lemma cofactor_nonunit (h1 : H1) (h2 : H2) (k M : ℕ) (hm : 1 < M)
    (h3 : ¬3 ∣ M) : a (3^k*M) ≠ 1 := by
  intro he
  have hn : 0 < 3^k*M := by positivity
  let S := (3^k*M).divisorsAntidiagonal.filter (fun b => ¬3 ∣ b.2 ∧ 1 < b.2)
  let f := fun b : ℕ × ℕ =>
      (-1:ℤ)^(b.2-1) * ((3*b.1).choose (b.2-1) : ℤ) +
      (-1:ℤ)^b.1 * (b.2.choose (3*b.1-1) : ℤ)
  have hf (b) (_ : b ∈ S) : f b = (-1:ℤ)^(b.2-1) * ((3*b.1).choose (b.2-1) : ℤ) +
      (-1:ℤ)^b.1 * (b.2.choose (3*b.1-1) : ℤ) := rfl
  have hS (d e : ℕ) : (d,e) ∈ S ↔ d*e = 3^k*M ∧ ¬3 ∣ e ∧ 1 < e := by
    simp only [S,mem_filter,Nat.mem_divisorsAntidiagonal,hn.ne',ne_eq,not_false_eq_true,and_true]
  have hs := forward_factors hm h3 S hS
  have hz : ∑ b ∈ S, f b = 0 := by
    have hh := nonunit_formula hn
    rw [he] at hh
    exact (add_eq_left.mp hh.symm)
  by_cases hpow : IsPrimePow M
  · obtain ⟨p,r,hp,hr,rfl⟩ := (isPrimePow_nat_iff M).mp hpow
    have hp3 : p ≠ 3 := fun h => h3 (by rw [h]; exact dvd_pow_self 3 hr.ne')
    by_cases hsmall : r = 1
    · subst r
      simp only [pow_one] at h3 hS
      exact not_one_prime hp h3 S f hS hf hz
    by_cases hsquare : r = 2
    · subst r
      exact not_one_square hp hp3 S f hS hf hz
    have hcut := uniform_cutoff hm S f hs hS hf hz (prime_parity hp hr)
    have hval (s : ℕ) (h : r = 2*s) : (3^(k+1)-1).factorization p = s := by
      subst r
      exact square_obstruction hp hp3 (by omega) hcut S f hS hf hz
    exact h1 k p r hp hp3 (by omega) hcut hval ((prime_sum hp hp3 S f hS).trans hz)
  · have hnear := near_factor hn hs (fun b hb =>
      ⟨((hS _ _).mp hb).1,((hS _ _).mp hb).2.1⟩) f hf hz
    obtain ⟨b,hb,hbal⟩ := hnear
    obtain ⟨hprod,hn3,_⟩ := (hS b.1 b.2).mp hb
    have hbound := near_bounds (by omega : 0 < M) hn3 hprod hbal
    have hodd (ho : Odd M) : 3^(k+1)+1 < M :=
      uniform_cutoff hm S f hs hS hf hz
        (fun _ hd _ => ⟨fun _ => ho,fun _ => ho.of_dvd_nat hd⟩)
    exact h2 k M hm h3 hpow hbound.1 hodd hbound.2 ⟨b,hb,hbal⟩
      (opposing_mass hz) (common_divisor hz) hz

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a268298.main := by
  intro h1 h2 n hn
  constructor
  · intro he
    let k := n.factorization 3
    let M := n / 3^k
    have hm : 0 < M := Nat.ordCompl_pos 3 hn.ne'
    have h3 : ¬3 ∣ M := Nat.not_dvd_ordCompl Nat.prime_three hn.ne'
    have hn' : 3^k*M = n := Nat.ordProj_mul_ordCompl_eq_self n 3
    by_cases hu : M = 1
    · exact ⟨k,by simpa [hu] using hn'.symm⟩
    · exact (cofactor_nonunit h1 h2 k M (by omega) h3 (by rw [hn',he])).elim
  · rintro ⟨k,rfl⟩
    rw [nonunit_formula hn,add_eq_left]
    apply sum_eq_zero
    intro b hb
    obtain ⟨hmem,h3,hgt⟩ := mem_filter.mp hb
    have he := (Nat.mem_divisorsAntidiagonal.mp hmem).1
    have hd := second_dvd (M:=1) (k:=k) (he.trans (mul_one _).symm) h3
    have := Nat.eq_one_of_dvd_one hd
    omega

end OMA.R_oeis_a268298_R3

