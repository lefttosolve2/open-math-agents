import OMAReductions.R_oeis_a362809_R1

/- Portions of the staircase and reachability arguments are adapted from
reductions/oeis-a362809.R1.lean on main, under Apache-2.0. -/

open Finset OMA.S_oeis_a362809 OMA.R_oeis_a362809_R1

namespace UpperHalf

private def weight (n p : ℕ) : ℤ := (-1) ^ (p+1) * A237048 n p

private def pairs (n : ℕ) := n.divisorsAntidiagonal.filter (fun x ↦ x.1 % 2 = 1)

private theorem sigma_fst (n : ℕ) :
    ∑ x ∈ n.divisorsAntidiagonal, (x.1 : ℤ) = ArithmeticFunction.sigma 1 n := by
  rw [Nat.sum_divisorsAntidiagonal (fun a _ ↦ (a : ℤ)), ArithmeticFunction.sigma_apply]
  simp

private theorem sigma_snd (n : ℕ) :
    ∑ x ∈ n.divisorsAntidiagonal, (x.2 : ℤ) = ArithmeticFunction.sigma 1 n := by
  rw [Nat.sum_divisorsAntidiagonal' (fun _ b ↦ (b : ℤ)), ArithmeticFunction.sigma_apply]
  simp

/-- Over all factor pairs, the sum of twice the second factor minus the first is sigma.
The pairs with even first factor contribute zero by exchanging the factors of n / 2. -/
private theorem odd_pair_sum {n : ℕ} (hn : 0 < n) (even : 2 ∣ n) :
    ∑ x ∈ pairs n, (2 * (x.2 : ℤ) - x.1) = ArithmeticFunction.sigma 1 n := by
  obtain ⟨m, rfl⟩ := even
  let f := fun x : ℕ × ℕ ↦ 2 * (x.2 : ℤ) - x.1
  have hz : ∑ x ∈ m.divisorsAntidiagonal, (2 * (x.2 : ℤ) - 2 * x.1) = 0 := by
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum, sigma_snd, sigma_fst, sub_self]
  have he : ∑ x ∈ m.divisorsAntidiagonal, (2 * (x.2 : ℤ) - 2 * x.1) =
      ∑ x ∈ (2*m).divisorsAntidiagonal.filter (fun x ↦ ¬ x.1 % 2 = 1), f x := by
    apply sum_bij (fun x _ ↦ (2*x.1, x.2))
    · rintro ⟨a,b⟩ hab
      obtain ⟨hm, _⟩ := Nat.mem_divisorsAntidiagonal.mp hab
      exact mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr
        ⟨by simpa [mul_assoc] using hm, by omega⟩, by simp⟩
    · rintro ⟨a,b⟩ _ ⟨c,d⟩ _ h
      simpa using h
    · rintro ⟨a,b⟩ h
      obtain ⟨hab, ha⟩ := mem_filter.mp h
      have hm := (Nat.mem_divisorsAntidiagonal.mp hab).1
      change a*b = 2*m at hm
      change ¬ a % 2 = 1 at ha
      have hh : 2*(a/2) = a := by omega
      refine ⟨(a/2,b), Nat.mem_divisorsAntidiagonal.mpr ⟨?_,by omega⟩, by simp [hh]⟩
      change a/2*b=m
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
      rwa [← mul_assoc,hh]
    · intro x _
      simp [f]
  have hs := sum_filter_add_sum_filter_not (2*m).divisorsAntidiagonal
    (fun x ↦ x.1 % 2 = 1) f
  rw [← he, hz, add_zero] at hs
  change ∑ x ∈ _, f x = _
  unfold pairs
  rw [hs]
  simp only [f, sum_sub_distrib, ← mul_sum, sigma_snd, sigma_fst]
  ring

private theorem cutoff (n k : ℕ) : k ≤ rowLen n ↔ k*(k+1) ≤ 2*n := by
  unfold rowLen
  have hz : 1 ≤ Nat.sqrt (8*n+1) := Nat.le_sqrt.mpr (by omega)
  have haux : k ≤ (Nat.sqrt (8*n+1)-1)/2 ↔ 2*k+1 ≤ Nat.sqrt (8*n+1) := by omega
  rw [haux, Nat.le_sqrt]
  constructor <;> intro h <;> nlinarith

private theorem matched_height {n p q : ℕ} (hp : 0 < p) (hpq : p < q)
    (hprod : p*q = 2*n) (hpar : p%2 ≠ q%2) :
    2*A235791 n p - 1 = (q : ℤ) - p := by
  let u := (q-p-1)/2
  have he : q = p+2*u+1 := by dsimp [u]; omega
  have hZ : A235791 n p = (u : ℤ)+1 := by
    have hpr : (p : ℚ)*(q : ℚ) = 2*n := by exact_mod_cast hprod
    have hqr : (q : ℚ) = p+2*(u : ℚ)+1 := by exact_mod_cast he
    have hpQ : (0 : ℚ) < p := by exact_mod_cast hp
    have hp1 : (1 : ℚ) ≤ p := by exact_mod_cast hp
    unfold A235791
    apply Int.ceil_eq_iff.mpr
    push_cast
    rw [hqr] at hpr
    constructor
    · apply (lt_sub_iff_add_lt).mpr
      apply (lt_div_iff₀ hpQ).mpr
      nlinarith
    · apply (sub_le_iff_le_add).mpr
      apply (div_le_iff₀ hpQ).mpr
      nlinarith
  rw [hZ,he]
  push_cast
  ring

private theorem pair_marker {a b : ℕ} (ha : a%2=1) :
    A237048 (a*b) (min a (2*b)) = 1 := by
  rcases le_total a (2*b) with h | h
  · simp [min_eq_left h, A237048,ha]
  · have hd : 2*b ∣ a*b-b := by
      refine ⟨a/2, ?_⟩
      have he : a=2*(a/2)+1 := by omega
      have hh : a*b=2*b*(a/2)+b := by
        conv_lhs => rw [he]
        ring
      omega
    simp [min_eq_right h,A237048,hd]

private theorem pair_term {a b : ℕ} (ha : a%2=1) (hb : 0 < b) :
    weight (a*b) (min a (2*b)) * (2*A235791 (a*b) (min a (2*b)) - 1) =
      2*(b : ℤ)-a := by
  rw [weight,pair_marker ha,mul_one]
  rcases lt_or_ge a (2*b) with h | h
  · rw [min_eq_left h.le, matched_height (q := 2*b) (by omega) h (by ring) (by omega)]
    have he : Even (a+1) := ⟨(a+1)/2, by omega⟩
    simp [he.neg_one_pow]
  · have hl : 2*b < a := by omega
    rw [min_eq_right h, matched_height (q := a) (by omega) hl (by ring) (by omega)]
    have ho : Odd (2*b+1) := ⟨b,rfl⟩
    simp [ho.neg_one_pow]

private def marked (n : ℕ) := (Icc 1 (rowLen n)).filter (fun p ↦ A237048 n p = 1)

/-- For an odd first factor a of n = a*b, the marked row index is min a (2*b).
Its signed doubled height, with the central cell counted once, contributes 2*b-a. -/
private theorem marker_total {n : ℕ} (hn : 0 < n) (he : 2 ∣ n) :
    ∑ p ∈ Icc 1 (rowLen n), weight n p * (2*A235791 n p-1) =
      ArithmeticFunction.sigma 1 n := by
  have hf : ∑ p ∈ marked n, weight n p * (2*A235791 n p-1) =
      ∑ p ∈ Icc 1 (rowLen n), weight n p * (2*A235791 n p-1) := by
    apply sum_subset (filter_subset _ _)
    intro p hp hx
    have hr : A237048 n p ≠ 1 := fun h ↦ hx (mem_filter.mpr ⟨hp,h⟩)
    have hz : A237048 n p = 0 := by unfold A237048 at *; split_ifs at * <;> omega
    simp [weight,hz]
  rw [← hf, ← odd_pair_sum hn he]
  symm
  apply sum_bij (fun x _ ↦ min x.1 (2*x.2))
  · rintro ⟨a,b⟩ hx
    obtain ⟨hm,ha⟩ := mem_filter.mp hx
    obtain ⟨rfl,_⟩ := Nat.mem_divisorsAntidiagonal.mp hm
    change a%2=1 at ha
    have hb : 0 < b := by by_contra! h; simp_all
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by dsimp; omega, (cutoff _ _).mpr ?_⟩,
      pair_marker ha⟩
    change min a (2*b)*(min a (2*b)+1) ≤ 2*(a*b)
    rcases lt_or_ge a (2*b) with h | h
    · rw [min_eq_left h.le]
      have := Nat.mul_le_mul_left a h
      nlinarith
    · rw [min_eq_right h]
      have := Nat.mul_le_mul_left (2*b) (show 2*b+1 ≤ a by omega)
      nlinarith
  · rintro ⟨a,b⟩ hx ⟨c,d⟩ hy eq
    obtain ⟨hm,ha⟩ := mem_filter.mp hx
    obtain ⟨hm',hc⟩ := mem_filter.mp hy
    have h := (Nat.mem_divisorsAntidiagonal.mp hm).1
    have h' := (Nat.mem_divisorsAntidiagonal.mp hm').1
    change a*b=n at h
    change c*d=n at h'
    change a%2=1 at ha
    change c%2=1 at hc
    change min a (2*b) = min c (2*d) at eq
    by_cases e : a=c
    · subst c
      exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (by omega) (h.trans h'.symm))
    · have be : b=d := by omega
      subst d
      have hb : 0 < b := by by_contra! hh; simp_all
      exact Prod.ext (Nat.eq_of_mul_eq_mul_right hb (h.trans h'.symm)) rfl
  · intro p hp
    obtain ⟨hr,hM⟩ := mem_filter.mp hp
    obtain ⟨h1,h2⟩ := mem_Icc.mp hr
    have hcut := (cutoff n p).mp h2
    by_cases ho : p%2=1
    · have hd : p ∣ n := by simpa [A237048,ho] using hM
      obtain ⟨b,rfl⟩ := hd
      have hh : p+1 ≤ 2*b := Nat.le_of_mul_le_mul_left
        (show p*(p+1) ≤ p*(2*b) by nlinarith) (by omega)
      exact ⟨(p,b), mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,by omega⟩,ho⟩,
        min_eq_left (by omega)⟩
    · have hd : p ∣ n-p/2 := by simpa [A237048,ho] using hM
      obtain ⟨u,hu⟩ := hd
      let b := p/2
      have ep : p=2*b := by dsimp [b]; omega
      have hn' : p/2 ≤ n := by
        have : p ≤ 2*n := by nlinarith
        omega
      have hn'' : n = (2*u+1)*b := by
        change n-b = p*u at hu
        have : n = p*u+b := by dsimp [b] at *; omega
        rw [this,ep]
        ring
      have hh : p+1 ≤ 2*u+1 := Nat.le_of_mul_le_mul_left
        (show p*(p+1) ≤ p*(2*u+1) by calc
          _ ≤ 2*n := hcut
          _ = _ := by rw [hn'',ep]; ring) (by omega)
      exact ⟨(2*u+1,b), mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨hn''.symm,by omega⟩,
        by dsimp; omega⟩, by change min (2*u+1) (2*b) = p; omega⟩
  · rintro ⟨a,b⟩ hx
    obtain ⟨hm,ha⟩ := mem_filter.mp hx
    obtain ⟨rfl,_⟩ := Nat.mem_divisorsAntidiagonal.mp hm
    exact (pair_term ha (by by_contra! h; simp_all)).symm

private def edge (n t : ℕ) : ℕ :=
  ((Icc 1 (2*rowLen n)).filter (fun p ↦ p%2=1)).sup (fun p ↦ min (px n p) (py n p-t))

private def height (n k : ℕ) : ℕ :=
  if k=0 then n else if k ≤ rowLen n then (A235791 n k).toNat else 0

private theorem height_value {n p : ℕ} (hp : 1 ≤ p) (hr : p ≤ rowLen n) :
    (height n p : ℤ) = A235791 n p := by
  have hc : (p : ℚ)*(p+1) ≤ 2*n := by exact_mod_cast (cutoff n p).mp hr
  have hp' : (0 : ℚ) < p := by exact_mod_cast hp
  have hpos : 0 < A235791 n p := by
    unfold A235791
    apply Int.lt_ceil.mpr
    push_cast
    apply sub_pos.mpr
    apply (lt_div_iff₀ hp').mpr
    nlinarith
  simp [height,show p ≠ 0 by omega,hr,hpos.le]

private theorem height_le {n p : ℕ} (hp : 1 ≤ p) (hr : p ≤ rowLen n) : height n p ≤ n := by
  have h : A235791 n p ≤ n := by
    unfold A235791
    apply Int.ceil_le.mpr
    push_cast
    have hp' : (0 : ℚ) < p := by exact_mod_cast hp
    have hp1 : (1 : ℚ) ≤ p := by exact_mod_cast hp
    apply (sub_le_iff_le_add).mpr
    apply (div_le_iff₀ hp').mpr
    nlinarith [mul_nonneg (show (0 : ℚ) ≤ n by positivity) (sub_nonneg.mpr hp1),
      mul_nonneg (sub_nonneg.mpr hp1) (show (0 : ℚ) ≤ p by positivity)]
  have := height_value hp hr
  omega

private theorem positive_profile {n : ℕ}
    (hc : ¬ ∃ j, 2 ≤ j ∧ j ≤ rowLen n ∧ A249223 n j = 0 ∧
      ∀ p ∈ Icc 1 (j-1), 0 < A249223 n p) :
    ∀ k, 1 ≤ k → k ≤ rowLen n → 0 < A249223 n k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk hr
    by_cases h1 : k=1
    · simp [h1,A249223,A237048]
    have prev := ih (k-1) (by omega) (by omega) (by omega)
    have lower : -1 ≤ weight n k := by
      unfold weight A237048
      rcases Nat.even_or_odd (k+1) with h | h
      · rw [h.neg_one_pow]; split_ifs <;> norm_num
      · rw [h.neg_one_pow]; split_ifs <;> norm_num
    have step : A249223 n k = A249223 n (k-1) + weight n k := by
      unfold A249223 weight
      conv_lhs => rw [show k=k-1+1 by omega,sum_Icc_succ_top (by omega)]
      rw [show k-1+1=k by omega]
    by_contra! h
    apply hc
    refine ⟨k,by omega,hr,by omega,?_⟩
    intro p hp
    obtain ⟨h1,h2⟩ := mem_Icc.mp hp
    exact ih p (by omega) h1 (by omega)

private theorem edge_positive {n : ℕ} (hn : 1 ≤ n)
    (hw : ∀ k, 1 ≤ k → k ≤ rowLen n → 0 < A249223 n k)
    (t : ℕ) (ht : t < n) : edge (n-1) t < edge n t := by
  have hr : 1 ≤ rowLen n := (cutoff _ _).mpr (by omega)
  have last : height n (rowLen n+1) = 0 := by simp [height]
  have one : height n 1 = n := by simp [height,hr,A235791]
  have hx : ∃ p, p ∈ Icc 1 (rowLen n) ∧ height n (p+1) ≤ t :=
    ⟨rowLen n,mem_Icc.mpr ⟨hr,le_rfl⟩,by omega⟩
  let p := Nat.find hx
  have spec := Nat.find_spec hx
  change p ∈ Icc 1 (rowLen n) ∧ height n (p+1) ≤ t at spec
  obtain ⟨hp,hR⟩ := mem_Icc.mp spec.1
  have below : t < height n p := by
    by_contra! hs
    by_cases h : p=1
    · rw [h,one] at hs
      omega
    · apply Nat.find_min hx (show p-1 < Nat.find hx by change p-1 < p; omega)
      exact ⟨mem_Icc.mpr ⟨by omega,by omega⟩,by rwa [show p-1+1=p by omega]⟩
  have hb : (edge n t : ℤ) - edge (n-1) t = A249223 n p :=
    boundary_width_band hn hp hR spec.2 below
  have := hw p hp hR
  omega

private theorem edge_le (n t : ℕ) : edge n t ≤ n-t := by
  apply Finset.sup_le
  intro p _
  exact (min_le_right _ _).trans (Nat.sub_le_sub_right (Nat.sub_le _ _) _)

private theorem part_finite (n : ℕ) : (firstPart n).Finite := by
  let X := (Icc 1 (2*rowLen n)).sup (px n)
  apply ((Iic X ×ˢ Iic n).finite_toSet).subset
  intro c hc
  obtain ⟨hs, _⟩ := hc
  obtain ⟨_,p,hp,_,_,hx,hy⟩ := hs.1
  have hX : px n p ≤ X := le_sup hp
  have hY : py n p ≤ n := Nat.sub_le _ _
  exact mem_product.mpr ⟨mem_Iic.mpr (hx.trans hX),mem_Iic.mpr (hy.trans hY)⟩

/-- Positive widths connect every cell on or above the diagonal to the origin. -/
private theorem upper_le_part {n : ℕ} (hn : 1 ≤ n)
    (hpos : ∀ t, t < n → edge (n-1) t < edge n t) :
    ∑ t ∈ range n, (edge n t - edge (n-1) t) ≤ (firstPart n).ncard := by
  let cells := fun t ↦ (Ioc (edge (n-1) t) (edge n t)).image (fun i ↦ (i,i+t))
  have hd : (range n : Set ℕ).PairwiseDisjoint cells := by
    intro t _ u _ ht
    apply disjoint_left.mpr
    intro c hc hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
    obtain ⟨j,hj,eq⟩ := mem_image.mp hu
    have h1 := congrArg Prod.fst eq
    have h2 := congrArg Prod.snd eq
    simp only at h1 h2
    omega
  have hc : ((range n).biUnion cells).card = ∑ t ∈ range n, (edge n t-edge (n-1) t) := by
    rw [card_biUnion hd]
    apply sum_congr rfl
    intro t _
    exact (card_image_of_injective _ (fun i j h ↦ congrArg Prod.fst h)).trans (Nat.card_Ioc _ _)
  rw [← hc, ← Set.ncard_coe_finset]
  apply Set.ncard_le_ncard _ (part_finite n)
  intro c hm
  obtain ⟨t,ht,hc⟩ := mem_biUnion.mp hm
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
  have ht' := mem_range.mp ht
  have topL : edge (n-1) (n-1)=0 := by have := edge_le (n-1) (n-1); omega
  have topU : edge n (n-1)=1 := by
    have := edge_le n (n-1)
    have := hpos (n-1) (by omega)
    omega
  have ho : (1,1+(n-1)) ∈ srs n := (srs_diagonal _ _ _).mpr
    (show edge (n-1) (n-1)<1 ∧ 1≤edge n (n-1) by omega)
  have reach := GridStripeComponent.upper_reachable (srs n) (n-1) 0 (edge (n-1)) (edge n)
    topL topU (fun t _ _ i ↦ srs_diagonal n i t)
    (fun t _ ht ↦ hpos t (by omega))
    (fun t _ _ ↦ ⟨(boundary_step (n-1) t).1,(boundary_step n t).2⟩) ho t
    (by omega) (by omega) i hl hu
  obtain ⟨hm,hr⟩ := reach
  change (srsGraph n).Reachable ⟨(1,1+(n-1)),ho⟩ ⟨(i,i+t),hm⟩ at hr
  have eq : 1+(n-1)=n := by omega
  have ho' : (1,n) ∈ srs n := by simpa only [eq] using ho
  have er : (⟨(1,1+(n-1)),ho⟩ : srs n) = ⟨(1,n),ho'⟩ :=
    Subtype.ext (congrArg (fun s : ℕ ↦ ((1 : ℕ),s)) eq)
  exact ⟨hm,ho',er ▸ hr⟩

/-- Sum by row index. The marker at p contributes once per diagonal below its height. -/
private theorem integrated_width (n : ℕ) (hn : 1 ≤ n) :
    ∑ t ∈ range n, ((edge n t : ℤ) - edge (n-1) t) =
      ∑ p ∈ Icc 1 (rowLen n), weight n p * A235791 n p := by
  calc
    _ = ∑ t ∈ range n, ∑ p ∈ Icc 1 (rowLen n),
          if t < height n p then weight n p else 0 := by
      apply sum_congr rfl
      exact fun t _ ↦ boundary_width_sum hn t
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro p hp
      obtain ⟨hl,hr⟩ := mem_Icc.mp hp
      have hle := height_le hl hr
      have hset : (range n).filter (fun t ↦ t < height n p) = range (height n p) := by
        ext t
        simp only [mem_filter, mem_range]
        omega
      rw [← sum_filter,hset,sum_const,card_range,nsmul_eq_mul,height_value hl hr,mul_comm]

/-- Twice the area on or above the diagonal is sigma plus the positive final width.
The first component contains all these cells. -/
private theorem impossible {n : ℕ} (hn : 1 ≤ n) (he : 2 ∣ n)
    (hc : ¬ ∃ j, 2 ≤ j ∧ j ≤ rowLen n ∧ A249223 n j = 0 ∧
      ∀ p ∈ Icc 1 (j-1), 0 < A249223 n p)
    (ha : 3*(firstPart n).ncard = ArithmeticFunction.sigma 1 n) : False := by
  have hw := positive_profile hc
  have hp := edge_positive hn hw
  have hb := upper_le_part hn hp
  have hcast : (∑ t ∈ range n, ((edge n t : ℤ) - edge (n-1) t)) ≤ (firstPart n).ncard := by
    have hh : ((∑ t ∈ range n, (edge n t - edge (n-1) t) : ℕ) : ℤ) ≤ (firstPart n).ncard :=
      by exact_mod_cast hb
    rw [Nat.cast_sum] at hh
    convert hh using 1
    apply sum_congr rfl
    intro t ht
    rw [Nat.cast_sub (hp t (mem_range.mp ht)).le]
  rw [integrated_width n hn] at hcast
  have hs := marker_total hn he
  have hid : ∑ p ∈ Icc 1 (rowLen n), weight n p * (2*A235791 n p-1) =
      2*(∑ p ∈ Icc 1 (rowLen n), weight n p * A235791 n p) - A249223 n (rowLen n) := by
    rw [mul_sum,A249223,← sum_sub_distrib]
    apply sum_congr rfl
    intro p _
    change weight n p * (2 * A235791 n p - 1) = 2 * (weight n p * A235791 n p) - weight n p
    ring
  have last := hw (rowLen n) ((cutoff _ _).mpr (by omega)) le_rfl
  rw [hid] at hs
  omega

end UpperHalf

theorem OMA.solution : OMA.R_oeis_a362809_R1.H2 := by
  intro n hn he hc ha
  exact (UpperHalf.impossible hn he hc ha).elim
