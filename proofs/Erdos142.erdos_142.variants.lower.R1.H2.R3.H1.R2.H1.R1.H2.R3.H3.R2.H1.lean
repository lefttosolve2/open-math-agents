import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R3_H3_R2

-- Credit: @parker-spec, parent reduction PR #97983.
-- Uses: #43530. Generic single-round Cauchy/shear ingredient by @DPS0340.
-- Four-round cube assembly below is independently written by u1.
open Finset
open scoped BigOperators
namespace U1Five


variable {p : ℕ} [Fact p.Prime]

lemma cw (g S : ZMod p → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    (∑ x, g x * S x) ^ 2 ≤ (p : ℝ) * ∑ x, S x ^ 2 := by
  refine (sum_mul_sq_le_sq_mul_sq _ g S).trans ?_
  have h1 : ∑ x, g x ^ 2 ≤ (p : ℝ) := by
    calc ∑ x, g x ^ 2 ≤ ∑ _x : ZMod p, (1 : ℝ) := by
          apply sum_le_sum
          intro x _
          have := hg x
          nlinarith [abs_nonneg (g x), sq_abs (g x)]
      _ = p := by simp [card_univ, ZMod.card]
  exact mul_le_mul_of_nonneg_right h1 (sum_nonneg fun x _ => sq_nonneg _)

lemma qe (F : ZMod p → ℝ) : (∑ d, F d) ^ 2 = ∑ h, ∑ d, F d * F (d + h) := by
  rw [sq, sum_mul_sum]
  rw [sum_comm (f := fun h d => F d * F (d + h))]
  refine sum_congr rfl fun d _ => ?_
  exact (Equiv.sum_comp (Equiv.addLeft d) (fun d' => F d * F d')).symm

lemma si (g : ZMod p → ℝ) (a : ZMod p) (R : ZMod p → ZMod p → ℝ) :
    ∑ x, ∑ d, g (x + a * d) * R x d = ∑ x, g x * ∑ d, R (x - a * d) d := by
  calc ∑ x, ∑ d, g (x + a * d) * R x d = ∑ d, ∑ x, g (x + a * d) * R x d := sum_comm
    _ = ∑ d, ∑ x, g x * R (x - a * d) d := sum_congr rfl fun d _ => by
        rw [← Equiv.sum_comp (Equiv.addRight (a * d)) (fun x => g x * R (x - a * d) d)]
        simp
    _ = ∑ x, ∑ d, g x * R (x - a * d) d := sum_comm
    _ = ∑ x, g x * ∑ d, R (x - a * d) d := by simp_rw [mul_sum]

lemma ex (a : ZMod p) (R : ZMod p → ZMod p → ℝ) :
    ∑ x, (∑ d, R (x - a * d) d) ^ 2 = ∑ h, ∑ x, ∑ d, R x d * R (x - a * h) (d + h) := by
  simp_rw [qe]
  rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  rw [sum_comm, sum_comm (s := univ) (t := univ)
    (f := fun x d => R x d * R (x - a * h) (d + h))]
  refine sum_congr rfl fun d _ => ?_
  rw [← Equiv.sum_comp (Equiv.addRight (a * d))]
  refine sum_congr rfl fun x _ => ?_
  simp only [Equiv.coe_addRight]
  congr 2 <;> ring

lemma st {ι : Type*} [Fintype ι] (g : ι → ZMod p → ℝ) (hg : ∀ i x, |g i x| ≤ 1)
    (a : ZMod p) (R : ι → ZMod p → ZMod p → ℝ) :
    (∑ i, ∑ x, ∑ d, g i (x + a * d) * R i x d) ^ 2 ≤
      (Fintype.card ι : ℝ) * p * ∑ i, ∑ h, ∑ x, ∑ d, R i x d * R i (x - a * h) (d + h) := by
  refine (sq_sum_le_card_mul_sum_sq (s := univ)
    (f := fun i => ∑ x, ∑ d, g i (x + a * d) * R i x d)).trans ?_
  rw [card_univ, mul_assoc]
  gcongr
  rw [mul_sum]
  gcongr with i
  rw [si, ← ex]
  exact cw _ _ (hg i)

lemma sh (x a h b d : ZMod p) : x - a * h + b * (d + h) = x + b * d + (b - a) * h := by
  ring

lemma am {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) : |u * v| ≤ 1 := by
  rw [abs_mul]
  exact mul_le_one₀ hu (abs_nonneg _) hv

lemma sl (Φ : ZMod p → ℝ) (c : ZMod p) : ∑ x, ∑ d, Φ (x + c * d) = p * ∑ x, Φ x := by
  rw [sum_comm]
  have : ∀ d, ∑ x, Φ (x + c * d) = ∑ x, Φ x := fun d => Equiv.sum_comp (Equiv.addRight (c * d)) Φ
  simp only [this, sum_const, card_univ, ZMod.card, nsmul_eq_mul]

lemma rs (u : ZMod p) (hu : u ≠ 0) (F : ZMod p → ℝ) : ∑ h, F (u * h) = ∑ h, F h :=
  Equiv.sum_comp (Equiv.mulLeft₀ u hu) F


def Q1 (f : ZMod p → ℝ) (a x : ZMod p) := f x * f (x+a)
def Q2 (f : ZMod p → ℝ) (a b x : ZMod p) := Q1 f a x * Q1 f a (x+b)
def Q3 (f : ZMod p → ℝ) (a b c x : ZMod p) := Q2 f a b x * Q2 f a b (x+c)
def Q4 (f : ZMod p → ℝ) (a b c d x : ZMod p) := Q3 f a b c x * Q3 f a b c (x+d)

lemma Q1_bound {f : ZMod p → ℝ} (hf : ∀ x, |f x|≤1) (a x : ZMod p) :
    |Q1 f a x|≤1 := am (hf _) (hf _)
lemma Q2_bound {f : ZMod p → ℝ} (hf : ∀ x, |f x|≤1) (a b x : ZMod p) :
    |Q2 f a b x|≤1 := am (Q1_bound hf _ _) (Q1_bound hf _ _)
lemma Q3_bound {f : ZMod p → ℝ} (hf : ∀ x, |f x|≤1) (a b c x : ZMod p) :
    |Q3 f a b c x|≤1 := am (Q2_bound hf _ _ _) (Q2_bound hf _ _ _)

theorem gvn5 (c0 c1 c2 c3 c4 : ZMod p)
    (h40 : c4-c0≠0) (h41 : c4-c1≠0) (h42 : c4-c2≠0) (h43 : c4-c3≠0)
    (f0 f1 f2 f3 f4 : ZMod p → ℝ)
    (hf0 : ∀ x, |f0 x|≤1) (hf1 : ∀ x, |f1 x|≤1)
    (hf2 : ∀ x, |f2 x|≤1) (hf3 : ∀ x, |f3 x|≤1) :
    (∑ x, ∑ d, f0 (x+c0*d) * (f1 (x+c1*d) *
      (f2 (x+c2*d) * (f3 (x+c3*d)*f4 (x+c4*d)))))^16 ≤
      (p : ℝ)^27 * ∑ a, ∑ b, ∑ c, ∑ d, ∑ x, Q4 f4 a b c d x := by
  let L := ∑ x, ∑ d, f0 (x+c0*d) * (f1 (x+c1*d) *
    (f2 (x+c2*d) * (f3 (x+c3*d)*f4 (x+c4*d))))
  let S1 := ∑ h : ZMod p, ∑ x, ∑ d,
    Q1 f1 ((c1-c0)*h) (x+c1*d) *
      (Q1 f2 ((c2-c0)*h) (x+c2*d) *
        (Q1 f3 ((c3-c0)*h) (x+c3*d) * Q1 f4 ((c4-c0)*h) (x+c4*d)))
  let S2 := ∑ h : ZMod p × ZMod p, ∑ x, ∑ d,
    Q2 f2 ((c2-c0)*h.1) ((c2-c1)*h.2) (x+c2*d) *
      (Q2 f3 ((c3-c0)*h.1) ((c3-c1)*h.2) (x+c3*d) *
        Q2 f4 ((c4-c0)*h.1) ((c4-c1)*h.2) (x+c4*d))
  let S3 := ∑ h : ZMod p × ZMod p × ZMod p, ∑ x, ∑ d,
    Q3 f3 ((c3-c0)*h.1) ((c3-c1)*h.2.1) ((c3-c2)*h.2.2) (x+c3*d) *
      Q3 f4 ((c4-c0)*h.1) ((c4-c1)*h.2.1) ((c4-c2)*h.2.2) (x+c4*d)
  let S4 := ∑ h : ZMod p × ZMod p × ZMod p, ∑ h4 : ZMod p, ∑ x, ∑ d,
    Q4 f4 ((c4-c0)*h.1) ((c4-c1)*h.2.1) ((c4-c2)*h.2.2) ((c4-c3)*h4) (x+c4*d)
  have e1 : L^2 ≤ (p : ℝ)*S1 := by
    have e := st (ι := Unit) (fun _ => f0) (fun _ => hf0) c0
      (fun _ x d => f1 (x+c1*d) * (f2 (x+c2*d) * (f3 (x+c3*d)*f4 (x+c4*d))))
    simp only [Fintype.sum_unique,Fintype.card_unit,Nat.cast_one,one_mul,sh] at e
    refine e.trans_eq ?_
    dsimp only [S1]
    congr 1
    apply sum_congr rfl
    intro h hh
    apply sum_congr rfl
    intro x hx
    apply sum_congr rfl
    intro d hd
    simp only [Q1]
    ring
  have e2 : S1^2 ≤ (p : ℝ)*p*S2 := by
    have e := st (fun (h : ZMod p) y => Q1 f1 ((c1-c0)*h) y)
      (fun h y => Q1_bound hf1 _ _) c1
      (fun h x d => Q1 f2 ((c2-c0)*h) (x+c2*d) *
        (Q1 f3 ((c3-c0)*h) (x+c3*d) * Q1 f4 ((c4-c0)*h) (x+c4*d)))
    simp only [ZMod.card,sh] at e
    refine e.trans_eq ?_
    dsimp only [S2]
    simp only [Fintype.sum_prod_type]
    congr 1
    apply sum_congr rfl
    intro a ha
    apply sum_congr rfl
    intro b hb
    apply sum_congr rfl
    intro x hx
    apply sum_congr rfl
    intro d hd
    simp only [Q2]
    ring
  have e3 : S2^2 ≤ (p : ℝ)*p*p*S3 := by
    have e := st (fun (h : ZMod p × ZMod p) y => Q2 f2 ((c2-c0)*h.1) ((c2-c1)*h.2) y)
      (fun h y => Q2_bound hf2 _ _ _) c2
      (fun h x d => Q2 f3 ((c3-c0)*h.1) ((c3-c1)*h.2) (x+c3*d) *
        Q2 f4 ((c4-c0)*h.1) ((c4-c1)*h.2) (x+c4*d))
    simp only [Fintype.card_prod,ZMod.card,Nat.cast_mul,sh] at e
    refine e.trans_eq ?_
    dsimp only [S3]
    simp only [Fintype.sum_prod_type]
    congr 1
    apply sum_congr rfl
    intro a ha
    apply sum_congr rfl
    intro b hb
    apply sum_congr rfl
    intro c hc
    apply sum_congr rfl
    intro x hx
    apply sum_congr rfl
    intro d hd
    simp only [Q3]
    ring
  have e4 : S3^2 ≤ (p : ℝ)*(p*p)*p*S4 := by
    have e := st (fun (h : ZMod p × ZMod p × ZMod p) y =>
      Q3 f3 ((c3-c0)*h.1) ((c3-c1)*h.2.1) ((c3-c2)*h.2.2) y)
      (fun h y => Q3_bound hf3 _ _ _ _) c3
      (fun h x d => Q3 f4 ((c4-c0)*h.1) ((c4-c1)*h.2.1) ((c4-c2)*h.2.2) (x+c4*d))
    simp only [Fintype.card_prod,ZMod.card,Nat.cast_mul,sh] at e
    refine e.trans_eq ?_
    dsimp only [S4]
    congr 1
  have hS4 : S4 = (p : ℝ) * ∑ a, ∑ b, ∑ c, ∑ d, ∑ x, Q4 f4 a b c d x := by
    dsimp only [S4]
    simp only [Fintype.sum_prod_type]
    calc
      _ = ∑ a : ZMod p, ∑ b, ∑ c, ∑ d, (p : ℝ)*
          ∑ x, Q4 f4 ((c4-c0)*a) ((c4-c1)*b) ((c4-c2)*c) ((c4-c3)*d) x := by
        apply sum_congr rfl
        intro a ha
        apply sum_congr rfl
        intro b hb
        apply sum_congr rfl
        intro c hc
        apply sum_congr rfl
        intro d hd
        exact sl (fun y => Q4 f4 ((c4-c0)*a) ((c4-c1)*b) ((c4-c2)*c) ((c4-c3)*d) y) c4
      _ = (p : ℝ) * ∑ a, ∑ b, ∑ c, ∑ d,
          ∑ x, Q4 f4 ((c4-c0)*a) ((c4-c1)*b) ((c4-c2)*c) ((c4-c3)*d) x := by
        simp only [mul_sum]
      _ = _ := by
        congr 1
        rw [rs _ h40 (fun a => ∑ b, ∑ c, ∑ d, ∑ x,
          Q4 f4 a ((c4-c1)*b) ((c4-c2)*c) ((c4-c3)*d) x)]
        apply sum_congr rfl
        intro a ha
        rw [rs _ h41 (fun b => ∑ c, ∑ d, ∑ x,
          Q4 f4 a b ((c4-c2)*c) ((c4-c3)*d) x)]
        apply sum_congr rfl
        intro b hb
        rw [rs _ h42 (fun c => ∑ d, ∑ x, Q4 f4 a b c ((c4-c3)*d) x)]
        apply sum_congr rfl
        intro c hc
        exact rs _ h43 (fun d => ∑ x, Q4 f4 a b c d x)
  have e12 : L^4 ≤ (p : ℝ)^4*S2 := by
    calc
      L^4 = (L^2)^2 := by ring
      _ ≤ ((p : ℝ)*S1)^2 := pow_le_pow_left₀ (sq_nonneg _) e1 2
      _ = (p : ℝ)^2*S1^2 := by ring
      _ ≤ (p : ℝ)^2*((p : ℝ)*p*S2) := mul_le_mul_of_nonneg_left e2 (by positivity)
      _ = _ := by ring
  have e123 : L^8 ≤ (p : ℝ)^11*S3 := by
    calc
      L^8 = (L^4)^2 := by ring
      _ ≤ ((p : ℝ)^4*S2)^2 := pow_le_pow_left₀ (by positivity) e12 2
      _ = (p : ℝ)^8*S2^2 := by ring
      _ ≤ (p : ℝ)^8*((p : ℝ)*p*p*S3) := mul_le_mul_of_nonneg_left e3 (by positivity)
      _ = _ := by ring
  change L^16 ≤ _
  calc
    L^16 = (L^8)^2 := by ring
    _ ≤ ((p : ℝ)^11*S3)^2 := pow_le_pow_left₀ (by positivity) e123 2
    _ = (p : ℝ)^22*S3^2 := by ring
    _ ≤ (p : ℝ)^22*((p : ℝ)*(p*p)*p*S4) := mul_le_mul_of_nonneg_left e4 (by positivity)
    _ = _ := by rw [hS4]; ring


lemma Q4_expansion (f : ZMod p → ℝ) (a b c d x : ZMod p) :
    Q4 f a b c d x =
      (f x*f (x+a)*f (x+b)*f (x+a+b)) *
      (f (x+c)*f (x+a+c)*f (x+b+c)*f (x+a+b+c)) *
      ((f (x+d)*f (x+a+d)*f (x+b+d)*f (x+a+b+d)) *
        (f (x+c+d)*f (x+a+c+d)*f (x+b+c+d)*f (x+a+b+c+d))) := by
  simp only [Q4,Q3,Q2,Q1,add_assoc,add_comm,add_left_comm]
  ring

noncomputable def indicator (E : Finset (ZMod p)) (x : ZMod p) : ℝ :=
  if x ∈ E then 1 else 0

lemma indicator_sum (E : Finset (ZMod p)) :
    ∑ x, indicator E x = (E.card : ℝ) := by
  classical
  simp [indicator]

lemma indicator_bound (E : Finset (ZMod p)) (x : ZMod p) :
    |indicator E x| ≤ 1 := by
  classical
  by_cases hx : x ∈ E <;> simp [indicator, hx]

lemma density_bounds (E : Finset (ZMod p)) :
    0 ≤ (E.card : ℝ) / (p : ℝ) ∧ (E.card : ℝ) / (p : ℝ) ≤ 1 := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hcard : (E.card : ℝ) ≤ p := by
    exact_mod_cast (show E.card ≤ p by simpa [ZMod.card] using E.card_le_univ)
  exact ⟨div_nonneg (Nat.cast_nonneg _) hp.le, (div_le_one hp).mpr hcard⟩

lemma balanced_sum (E : Finset (ZMod p)) :
    ∑ x, (indicator E x - (E.card : ℝ) / p) = 0 := by
  rw [sum_sub_distrib, indicator_sum]
  simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  field_simp
  ring


noncomputable def progression (a b c d e : ZMod p → ℝ) : ℝ :=
  ∑ x, ∑ t, a x * b (x+t) * c (x+2*t) * d (x+3*t) * e (x+4*t)

lemma progression_constant (a : ℝ) :
    progression (fun _ : ZMod p => a) (fun _ => a) (fun _ => a) (fun _ => a) (fun _ => a)
      = a^5 * (p : ℝ)^2 := by
  simp only [progression,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  ring

lemma progression_count (E : Finset (ZMod p))
    (hfree : ¬ ∃ a d : ZMod p, d≠0 ∧ ∀ i : ℕ, i<5 → a+(i : ZMod p)*d∈E) :
    progression (indicator E) (indicator E) (indicator E) (indicator E) (indicator E) = E.card := by
  classical
  have hprod (x d : ZMod p) :
      indicator E x * indicator E (x+d) * indicator E (x+2*d) *
        indicator E (x+3*d) * indicator E (x+4*d) =
      if d=0 then indicator E x else 0 := by
    by_cases hd : d=0
    · subst d
      by_cases hx : x∈E <;> simp [indicator,hx]
    · by_cases h0 : x∈E
      · by_cases h1 : x+d∈E
        · by_cases h2 : x+2*d∈E
          · by_cases h3 : x+3*d∈E
            · by_cases h4 : x+4*d∈E
              · exact False.elim (hfree ⟨x,d,hd,fun i hi => by
                  interval_cases i <;> simpa using (by assumption)⟩)
              · simp [indicator,hd,h4]
            · simp [indicator,hd,h3]
          · simp [indicator,hd,h2]
        · simp [indicator,hd,h1]
      · simp [indicator,hd,h0]
  simp only [progression,hprod]
  simpa using indicator_sum E

lemma power_four (a b c d Q : ℝ)
    (ha : a^16≤Q) (hb : b^16≤Q) (hc : c^16≤Q) (hd : d^16≤Q) :
    (a+b+c+d)^16 ≤ (4 : ℝ)^16*Q := by
  have habs (z : ℝ) : |z|^16=z^16 := by
    calc
      |z|^16 = (|z|^2)^8 := by ring
      _ = (z^2)^8 := by rw [sq_abs]
      _ = z^16 := by ring
  have ht : |a+b+c+d| ≤ |a|+|b|+|c|+|d| := by
    linarith [abs_add_le (a+b+c) d,abs_add_le (a+b) c,abs_add_le a b]
  have hpm := pow_sum_le_card_mul_sum_pow
    (s := (univ : Finset (Fin 4))) (f := ![|a|,|b|,|c|,|d|])
    (by intro i hi; fin_cases i <;> exact abs_nonneg _) 15
  have hpm' : (|a|+|b|+|c|+|d|)^16 ≤ (4 : ℝ)^15*(a^16+b^16+c^16+d^16) := by
    simpa [Fin.sum_univ_succ,habs,add_assoc] using hpm
  calc
    (a+b+c+d)^16 = |a+b+c+d|^16 := (habs _).symm
    _ ≤ (|a|+|b|+|c|+|d|)^16 := pow_le_pow_left₀ (abs_nonneg _) ht _
    _ ≤ (4 : ℝ)^15*(a^16+b^16+c^16+d^16) := hpm'
    _ ≤ (4 : ℝ)^15*(4*Q) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (4 : ℝ)^16*Q := by ring

lemma cast_difference_ne {a b : ℕ} (ha : a < p) (hb : b < p) (hab : a ≠ b) :
    (a : ZMod p) - (b : ZMod p) ≠ 0 := by
  apply sub_ne_zero.mpr
  intro h
  apply hab
  have hh := congrArg ZMod.val h
  simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using hh


lemma balanced_energy (hp7 : 7≤p) (E : Finset (ZMod p))
    (hfree : ¬ ∃ a d : ZMod p, d≠0 ∧ ∀ i : ℕ, i<5 → a+(i : ZMod p)*d∈E) :
    let α : ℝ := (E.card : ℝ)/p
    let f : ZMod p → ℝ := fun x => indicator E x-α
    ((E.card : ℝ)-α^5*(p : ℝ)^2)^16 ≤
      (4 : ℝ)^16*(p : ℝ)^27*∑ a, ∑ b, ∑ c, ∑ d, ∑ x, Q4 f a b c d x := by
  classical
  let u : ZMod p → ℝ := indicator E
  let α : ℝ := (E.card : ℝ)/p
  let f : ZMod p → ℝ := fun x => u x-α
  let Q : ℝ := (p : ℝ)^27*∑ a, ∑ b, ∑ c, ∑ d, ∑ x, Q4 f a b c d x
  have hu : ∀ x, |u x|≤1 := indicator_bound E
  have ha : |α|≤1 := by
    obtain ⟨h0,h1⟩ := density_bounds E
    simpa only [α,abs_of_nonneg h0] using h1
  have hz : ∑ x, f x=0 := balanced_sum E
  have hn (a b : ℕ) (ha : a≤4) (hb : b≤4) (hab : a≠b) :
      (a : ZMod p)-(b : ZMod p)≠0 := cast_difference_ne (by omega) (by omega) hab
  have h0 : (progression f u u u u)^16≤Q := by
    have h := gvn5 (1 : ZMod p) 2 3 4 0
      (by simpa using (hn 0 1 (by omega) (by omega) (by omega)))
      (by simpa using (hn 0 2 (by omega) (by omega) (by omega)))
      (by simpa using (hn 0 3 (by omega) (by omega) (by omega)))
      (by simpa using (hn 0 4 (by omega) (by omega) (by omega)))
      u u u u f hu hu hu hu
    convert h using 1
    congr 1
    unfold progression
    apply sum_congr rfl
    intro x hx
    apply sum_congr rfl
    intro d hd
    simp only [zero_mul,add_zero,one_mul]
    ring
  have h1 : (progression (fun _ => α) f u u u)^16≤Q := by
    have h := gvn5 (0 : ZMod p) 2 3 4 1
      (by simpa using (hn 1 0 (by omega) (by omega) (by omega)))
      (by simpa using (hn 1 2 (by omega) (by omega) (by omega)))
      (by simpa using (hn 1 3 (by omega) (by omega) (by omega)))
      (by simpa using (hn 1 4 (by omega) (by omega) (by omega)))
      (fun _ : ZMod p => α) u u u f (fun _ => ha) hu hu hu
    convert h using 1
    congr 1
    unfold progression
    apply sum_congr rfl
    intro x hx
    apply sum_congr rfl
    intro d hd
    simp only [zero_mul,add_zero,one_mul]
    ring
  have h2 : (progression (fun _ => α) (fun _ => α) f u u)^16≤Q := by
    have h := gvn5 (0 : ZMod p) 1 3 4 2
      (by simpa using (hn 2 0 (by omega) (by omega) (by omega)))
      (by simpa using (hn 2 1 (by omega) (by omega) (by omega)))
      (by simpa using (hn 2 3 (by omega) (by omega) (by omega)))
      (by simpa using (hn 2 4 (by omega) (by omega) (by omega)))
      (fun _ : ZMod p => α) (fun _ : ZMod p => α) u u f (fun _ => ha) (fun _ => ha) hu hu
    convert h using 1
    congr 1
    unfold progression
    apply sum_congr rfl
    intro x hx
    apply sum_congr rfl
    intro d hd
    simp only [zero_mul,add_zero,one_mul]
    ring
  have h3 : (progression (fun _ => α) (fun _ => α) (fun _ => α) f u)^16≤Q := by
    have h := gvn5 (0 : ZMod p) 1 2 4 3
      (by simpa using (hn 3 0 (by omega) (by omega) (by omega)))
      (by simpa using (hn 3 1 (by omega) (by omega) (by omega)))
      (by simpa using (hn 3 2 (by omega) (by omega) (by omega)))
      (by simpa using (hn 3 4 (by omega) (by omega) (by omega)))
      (fun _ : ZMod p => α) (fun _ : ZMod p => α) (fun _ : ZMod p => α) u f (fun _ => ha) (fun _ => ha) (fun _ => ha) hu
    convert h using 1
    congr 1
    unfold progression
    apply sum_congr rfl
    intro x hx
    apply sum_congr rfl
    intro d hd
    simp only [zero_mul,add_zero,one_mul]
    ring
  have h4 : progression (fun _ => α) (fun _ => α) (fun _ => α) (fun _ => α) f = 0 := by
    calc
      _ = α^4*(∑ x, ∑ d, f (x+4*d)) := by
        simp only [progression,mul_sum]
        apply sum_congr rfl
        intro x hx
        apply sum_congr rfl
        intro d hd
        ring
      _ = 0 := by rw [sl,hz]; simp
  have hsplit : (E.card : ℝ)-α^5*(p : ℝ)^2 =
      progression f u u u u + progression (fun _ => α) f u u u +
        progression (fun _ => α) (fun _ => α) f u u +
          progression (fun _ => α) (fun _ => α) (fun _ => α) f u := by
    rw [← progression_count E hfree,← progression_constant α]
    change progression u u u u u -
      progression (fun _ => α) (fun _ => α) (fun _ => α) (fun _ => α) (fun _ => α) = _
    rw [← add_zero (_+_+_+_),← h4]
    simp only [progression,← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro x hx
    apply sum_congr rfl
    intro d hd
    dsimp only [f]
    ring
  have hfinal := power_four _ _ _ _ _ h0 h1 h2 h3
  rw [← hsplit] at hfinal
  simpa only [Q,mul_assoc] using hfinal

end U1Five

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R3_H3_R2.H1 := by
  intro p inst hp7 E hfree
  have h := U1Five.balanced_energy hp7 E hfree
  dsimp only at h ⊢
  simpa only [U1Five.Q4_expansion,U1Five.indicator] using h
