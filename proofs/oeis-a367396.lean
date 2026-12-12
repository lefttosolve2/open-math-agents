import OMAStatements.S_oeis_a367396

namespace A367396Support
open PowerSeries

theorem q0 (a : ℕ → ℤ)
    (h : mk a * ((2 * X - 1) * (X ^ 4 - 2 * X ^ 3 + X ^ 2 - 2 * X + 1)) =
      (X : PowerSeries ℤ) ^ 3 * (X - 1)) :
    ∀ n : ℕ, 4 < n →
      a n = 4 * a (n-1) - 5 * a (n-2) + 4 * a (n-3) -
        5 * a (n-4) + 2 * a (n-5) := by
  intro n hn
  have he : mk a * ((2 * X - 1) * (X ^ 4 - 2 * X ^ 3 + X ^ 2 - 2 * X + 1)) =
      C 2 * (mk a * X ^ 5) - C 5 * (mk a * X ^ 4) +
      C 4 * (mk a * X ^ 3) - C 5 * (mk a * X ^ 2) +
      C 4 * (mk a * X ^ 1) - mk a := by
    norm_num
    ring
  rw [he] at h
  have hc := congrArg (coeff n) h
  have h₁ : 1 ≤ n := by omega
  have h₂ : 2 ≤ n := by omega
  have h₃ : 3 ≤ n := by omega
  have h₄ : 4 ≤ n := by omega
  have h₅ : 5 ≤ n := by omega
  have hne3 : n ≠ 3 := by omega
  have hne4 : n ≠ 4 := by omega
  rw [mul_sub, mul_one, ← pow_succ] at hc
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', coeff_X_pow,
    coeff_mk, h₁, h₂, h₃, h₄, h₅, hne3, hne4, if_true, if_false] at hc
  linarith

theorem q1 (A B : PowerSeries ℤ)
    (hAll : (A+B) * (1-2*X) = 1)
    (hBad : B * ((1-X) * (X^4-2*X^3+X^2-2*X+1)) =
      (X^4-2*X^3+X^2-2*X+1) + X) :
    A * ((2*X-1) * (X^4-2*X^3+X^2-2*X+1)) = X^3*(X-1) := by
  have hne : (1-X : PowerSeries ℤ) ≠ 0 := by
    intro h
    have hc := congrArg constantCoeff h
    norm_num at hc
  apply mul_left_cancel₀ hne
  linear_combination -((1-X)*(X^4-2*X^3+X^2-2*X+1)) * hAll +
    (1-2*X) * hBad

theorem q2 (A B : PowerSeries ℤ)
    (h : ∀ n, coeff n A + coeff n B = 2^n) :
    (A+B) * (1-2*X) = 1 := by
  have he : A+B = rescale (2 : ℤ) (mk 1) := by
    ext n
    simpa [coeff_rescale, coeff_mk] using h n
  rw [he]
  simpa using congrArg (rescale (2 : ℤ))
    (mk_one_mul_one_sub_eq_one (S := ℤ))

def q3 (s : Finset ℕ) : Prop :=
  ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ x+y=s.card

noncomputable def q4 (n : ℕ) : ℕ := by
  classical
  exact (((Finset.Icc 1 n).powerset).filter q3).card

noncomputable def q5 (n : ℕ) : ℕ := by
  classical
  exact (((Finset.Icc 1 n).powerset).filter fun s => ¬q3 s).card

theorem q6 (n : ℕ) : q4 n + q5 n = 2^n := by
  classical
  unfold q4 q5
  rw [Finset.card_filter_add_card_filter_not, Finset.card_powerset]
  simp

noncomputable def q7 (n k : ℕ) : ℕ := by
  classical
  exact (((Finset.Icc 1 n).powersetCard k).filter fun s => ¬q3 s).card

theorem q8 (n : ℕ) :
    q5 n = ∑ k ∈ Finset.range (n+1), q7 n k := by
  classical
  unfold q5 q7
  rw [Finset.card_eq_sum_card_fiberwise
    (f := fun s : Finset ℕ => s.card) (t := Finset.range (n+1))]
  · apply Finset.sum_congr rfl
    intro k hk
    congr 1
    ext s
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
    tauto
  · intro s hs
    have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1
    have hcard := Finset.card_le_card hsub
    simp only [Finset.mem_coe, Finset.mem_range]
    simpa using Nat.lt_succ_of_le hcard

theorem q9 (n : ℕ) : q7 n 0 = 1 := by
  classical
  have he : ¬ q3 ∅ := by simp [q3]
  simp [q7, Finset.filter_singleton, he]

theorem qa (n : ℕ) : q7 n 1 = n := by
  classical
  have he : ((Finset.Icc 1 n).powersetCard 1).filter (fun s => ¬q3 s) =
      (Finset.Icc 1 n).powersetCard 1 := by
    apply Finset.filter_eq_self.mpr
    intro s hs
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hs).2
    simp [q3]
  simp [q7, he]

theorem qb (s : Finset ℕ) (k : ℕ)
    (hc : s.card = k) (hpos : ∀ x ∈ s, 1 ≤ x) :
    ¬q3 s ↔ ∀ x ∈ Finset.Icc 1 ((k-1)/2), ¬(x ∈ s ∧ k-x ∈ s) := by
  constructor
  · intro h x hx hmem
    have hx' := Finset.mem_Icc.mp hx
    apply h
    refine ⟨x, hmem.1, k-x, hmem.2, ?_, ?_⟩ <;> omega
  · intro h ⟨x, hx, y, hy, hne, hsum⟩
    have hxp := hpos x hx
    have hyp := hpos y hy
    by_cases hxy : x < y
    · have hlow : x ∈ Finset.Icc 1 ((k-1)/2) := Finset.mem_Icc.mpr ⟨hxp, by omega⟩
      apply h x hlow
      exact ⟨hx, by simpa only [show k-x=y by omega] using hy⟩
    · have hlow : y ∈ Finset.Icc 1 ((k-1)/2) := Finset.mem_Icc.mpr ⟨hyp, by omega⟩
      apply h y hlow
      exact ⟨hy, by simpa only [show k-y=x by omega] using hx⟩

theorem qc
    (hBad : mk (fun n => (q5 n : ℤ)) *
      ((1-X) * (X^4-2*X^3+X^2-2*X+1)) =
      (X^4-2*X^3+X^2-2*X+1) + X) :
    (∀ n : ℕ, 4 < n →
      (q4 n : ℤ) = 4 * (q4 (n-1) : ℤ) -
        5 * (q4 (n-2) : ℤ) + 4 * (q4 (n-3) : ℤ) -
        5 * (q4 (n-4) : ℤ) + 2 * (q4 (n-5) : ℤ)) ∧
    (mk (fun n => (q4 n : ℤ)) *
      ((2*X-1) * (X^4-2*X^3+X^2-2*X+1)) =
      (X : PowerSeries ℤ)^3 * (X-1)) := by
  have hAll := q2 (mk (fun n => (q4 n : ℤ)))
    (mk (fun n => (q5 n : ℤ))) (by
      intro n
      simp only [coeff_mk]
      exact_mod_cast q6 n)
  have hg := q1 _ _ hAll hBad
  exact ⟨q0 _ hg, hg⟩

end A367396Support

namespace A367396GF
open PowerSeries

noncomputable def G : PowerSeries ℤ := mk 1

lemma G_mul : G * (1-X) = 1 := mk_one_mul_one_sub_eq_one ℤ

lemma qd (a k n : ℕ) :
    coeff n (G^(k+1) * (X : PowerSeries ℤ)^(a+k)) =
      if a ≤ n then ((n-a).choose k : ℤ) else 0 := by
  rw [G, mk_one_pow_eq_mk_choose_add, coeff_mul_X_pow', coeff_mk]
  by_cases h : a+k ≤ n
  · rw [if_pos h, if_pos (by omega)]
    congr 2
    omega
  · rw [if_neg h]
    split_ifs with ha
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
    · rfl

noncomputable def qe (r k : ℕ) : PowerSeries ℤ :=
  ∑ j ∈ Finset.range (r+1),
    C ((r.choose j : ℤ)*2^j) * (G^(k-j+1) * X^(2*r+(k-j)))

lemma qf (r k n : ℕ) (hrk : r < k) :
    coeff n (qe r k) =
      ∑ j ∈ Finset.range (r+1),
        (r.choose j : ℤ)*2^j * ((n-2*r).choose (k-j) : ℤ) := by
  simp only [qe, map_sum, coeff_C_mul, qd]
  apply Finset.sum_congr rfl
  intro j hj
  have hjr : j ≤ r := by simpa using Finset.mem_range.mp hj
  by_cases hn : 2*r ≤ n
  · rw [if_pos hn]
  · have hz : (n-2*r).choose (k-j) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [hn, hz]

lemma qg (r k : ℕ) (hrk : r ≤ k) :
    qe r k * (1-X)^(k+1) =
      (X : PowerSeries ℤ)^(r+k) * (2-X)^r := by
  unfold qe
  rw [Finset.sum_mul]
  calc
    _ = ∑ j ∈ Finset.range (r+1),
        C ((r.choose j : ℤ)*2^j) * X^(2*r+(k-j)) * (1-X)^j := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjr : j ≤ r := by simpa using Finset.mem_range.mp hj
      have hc : G^(k-j+1) * (1-X)^(k+1) = (1-X)^j := by
        rw [show k+1=(k-j+1)+j by omega, pow_add (1-X), ← mul_assoc,
          ← mul_pow, G_mul, one_pow, one_mul]
      calc
        _ = C ((r.choose j : ℤ)*2^j) * X^(2*r+(k-j)) *
            (G^(k-j+1) * (1-X)^(k+1)) := by ring
        _ = _ := by rw [hc]
    _ = X^(r+k) * ∑ j ∈ Finset.range (r+1),
        (2*(1-X))^j * X^(r-j) * (r.choose j : PowerSeries ℤ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hjr : j ≤ r := by simpa using Finset.mem_range.mp hj
      rw [show 2*r+(k-j)=(r+k)+(r-j) by omega, pow_add]
      simp only [map_mul, map_pow, map_natCast, map_ofNat, mul_pow]
      ring
    _ = X^(r+k) * (2*(1-X)+X)^r := by rw [add_pow]
    _ = _ := by congr 1; ring

lemma qh (r k : ℕ) (hrk : r ≤ k) :
    qe r k = (X : PowerSeries ℤ)^(r+k) * (2-X)^r * G^(k+1) := by
  have h := congrArg (fun z : PowerSeries ℤ => z*G^(k+1)) (qg r k hrk)
  have hc : (1-X)^(k+1)*G^(k+1) = 1 := by
    rw [← mul_pow, mul_comm (1-X) G, G_mul, one_pow]
  simpa only [mul_assoc, hc, mul_one] using h

noncomputable def Q : PowerSeries ℤ := X^3*(2-X)*G^2

lemma qi : constantCoeff Q = 0 := by simp [Q]

lemma qj (r : ℕ) :
    qe r (2*r+1) + qe r (2*r+2) = X*G^3*Q^r := by
  rw [qh r _ (by omega), qh r _ (by omega)]
  have hg : G = 1+X*G := by linear_combination G_mul
  simp only [Q, mul_pow, pow_mul, pow_add, pow_one]
  calc
    _ = (X^(r*3)*(2-X)^r*G^(r*2)) * (X*G^2) * (1+X*G) := by ring
    _ = _ := by rw [← hg]; ring

open scoped PowerSeries.WithPiTopology

noncomputable def qk : PowerSeries ℤ := G + X*G^3*∑' r : ℕ, Q^r

lemma ql :
    qk * ((1-X)*(X^4-2*X^3+X^2-2*X+1)) =
      (X^4-2*X^3+X^2-2*X+1) + X := by
  have hc : G^2*(1-X)^2 = 1 := by rw [← mul_pow, G_mul, one_pow]
  have hq : (1-Q)*(1-X)^2 = X^4-2*X^3+X^2-2*X+1 := by
    dsimp [Q]
    calc
      _ = (1-X)^2-X^3*(2-X)*(G^2*(1-X)^2) := by ring
      _ = _ := by rw [hc]; ring
  have ht : (∑' r : ℕ, Q^r)*(X^4-2*X^3+X^2-2*X+1) = (1-X)^2 := by
    rw [← hq, ← mul_assoc,
      PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero qi,
      one_mul]
  calc
    _ = G*(1-X)*(X^4-2*X^3+X^2-2*X+1) +
        X*G^3*(1-X)*((∑' r : ℕ, Q^r)*(X^4-2*X^3+X^2-2*X+1)) := by
      dsimp [qk]; ring
    _ = G*(1-X)*(X^4-2*X^3+X^2-2*X+1) + X*(G*(1-X))^3 := by
      rw [ht]; ring
    _ = _ := by rw [G_mul]; ring

lemma qm (r k n : ℕ) (hrk : r ≤ k) (hnk : n < k) :
    coeff n (qe r k) = 0 := by
  rw [qh r k hrk, mul_assoc, mul_comm (X^(r+k)), coeff_mul_X_pow',
    if_neg (by omega)]

lemma qn (n : ℕ) :
    coeff n qk = 1 + ∑ r ∈ Finset.range (n+1),
      (coeff n (qe r (2*r+1)) + coeff n (qe r (2*r+2))) := by
  have hs : HasSum (fun r : ℕ => qe r (2*r+1)+qe r (2*r+2))
      (X*G^3*∑' r : ℕ, Q^r) := by
    simpa only [qj] using
      (PowerSeries.WithPiTopology.summable_pow_of_constantCoeff_eq_zero qi).hasSum.mul_left
        (X*G^3)
  have hc := (PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff ℤ).mp hs n
  have hf : HasSum (fun r : ℕ => coeff n (qe r (2*r+1)+qe r (2*r+2)))
      (∑ r ∈ Finset.range (n+1), coeff n (qe r (2*r+1)+qe r (2*r+2))) := by
    apply hasSum_sum_of_ne_finset_zero
    intro r hr
    have hnr : n < r := by simpa using hr
    rw [map_add, qm r _ n (by omega) (by omega),
      qm r _ n (by omega) (by omega), add_zero]
  have hg : coeff n G = 1 := by simp [G]
  simp only [qk, map_add, hg]
  rw [hc.unique hf]
  simp only [map_add]

noncomputable def qo : ℕ → PowerSeries ℤ
  | 0 => G
  | k+1 => qe (k/2) (k+1)

lemma qp (r : ℕ) : qo (2*r+1) = qe r (2*r+1) := by
  simp [qo]

lemma qq (r : ℕ) : qo (2*r+2) = qe r (2*r+2) := by
  change qe ((2*r+1)/2) (2*r+2) = _
  rw [show (2*r+1)/2=r by omega]

lemma qr (n k : ℕ) (hnk : n < k) : coeff n (qo k) = 0 := by
  cases k with
  | zero => omega
  | succ k => exact qm _ _ _ (by omega) hnk

lemma qs (n m : ℕ) :
    (∑ k ∈ Finset.range (2*m+1), coeff n (qo k)) =
      1 + ∑ r ∈ Finset.range m,
        (coeff n (qe r (2*r+1)) + coeff n (qe r (2*r+2))) := by
  induction m with
  | zero => simp [qo, G]
  | succ m ih =>
    rw [show 2*(m+1)+1=(2*m+1)+1+1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ,
      qp, show 2*m+1+1=2*m+2 by omega, qq]
    ring

lemma qt (n : ℕ) :
    coeff n qk = ∑ k ∈ Finset.range (n+1), coeff n (qo k) := by
  rw [qn, ← qs]
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega : n+1 ≤ 2*(n+1)+1))
  intro k hk hkn
  apply qr
  simpa using hkn

end A367396GF

namespace A367396Support
open PowerSeries A367396GF

theorem qu
    (hfixed : ∀ n k : ℕ, k ≤ n → q7 n k =
      ∑ j ∈ Finset.range ((k-1)/2+1),
        ((k-1)/2).choose j * 2^j * (n-2*((k-1)/2)).choose (k-j)) :
    mk (fun n => (q5 n : ℤ)) = qk := by
  ext n
  rw [coeff_mk, qt, q8, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro k hk
  cases k with
  | zero => simp [q9, qo, G]
  | succ k =>
    rw [qo, qf (k/2) (k+1) n (by omega)]
    have hn : k+1 ≤ n := by simpa using Finset.mem_range.mp hk
    exact_mod_cast hfixed n (k+1) hn

theorem qv
    (hfixed : ∀ n k : ℕ, k ≤ n → q7 n k =
      ∑ j ∈ Finset.range ((k-1)/2+1),
        ((k-1)/2).choose j * 2^j * (n-2*((k-1)/2)).choose (k-j)) :
    mk (fun n => (q5 n : ℤ)) *
      ((1-X)*(X^4-2*X^3+X^2-2*X+1)) =
      (X^4-2*X^3+X^2-2*X+1) + X := by
  rw [qu hfixed]
  exact ql

end A367396Support

namespace A367396Matching
open Polynomial

variable {α : Type*} [DecidableEq α]

noncomputable def qw (U : Finset α) (P : Finset α → Prop) : Polynomial ℤ := by
  classical
  exact ∑ s ∈ U.powerset, if P s then X ^ s.card else 0

theorem qx (U : Finset α) (P Q : Finset α → Prop)
    (h : ∀ s ⊆ U, P s ↔ Q s) : qw U P = qw U Q := by
  classical
  unfold qw
  apply Finset.sum_congr rfl
  intro s hs
  rw [h s (Finset.mem_powerset.mp hs)]

theorem qy (U : Finset α) (P : Finset α → Prop) (x : α)
    (hx : x ∉ U) :
    qw (insert x U) P = qw U P + X * qw U (fun s => P (insert x s)) := by
  classical
  unfold qw
  rw [Finset.sum_powerset_insert hx, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro s hs
  have hxs : x ∉ s := fun h => hx (Finset.mem_powerset.mp hs h)
  by_cases hp : P (insert x s) <;>
    simp [hp, Finset.card_insert_of_notMem hxs, pow_succ, mul_comm]

def qz (P : Finset α → Prop) (x y : α) (s : Finset α) : Prop :=
  P ((s.erase x).erase y) ∧ ¬(x ∈ s ∧ y ∈ s)

theorem qA (U : Finset α) (P : Finset α → Prop) (x y : α)
    (hx : x ∉ U) (hy : y ∉ U) (hxy : x ≠ y) :
    qw (insert x (insert y U)) (qz P x y) =
      (1 + 2 * X) * qw U P := by
  classical
  have hyx : y ≠ x := Ne.symm hxy
  have h0 : qw U (qz P x y) = qw U P := by
    apply qx
    intro s hs
    have hxs : x ∉ s := fun h => hx (hs h)
    have hys : y ∉ s := fun h => hy (hs h)
    simp [qz, hxs, hys]
  have h1 : qw U (fun s => qz P x y (insert x s)) = qw U P := by
    apply qx
    intro s hs
    have hxs : x ∉ s := fun h => hx (hs h)
    have hys : y ∉ s := fun h => hy (hs h)
    simp [qz, hxs, hys, hxy, hyx]
  have h2 : qw U (fun s => qz P x y (insert y s)) = qw U P := by
    apply qx
    intro s hs
    have hxs : x ∉ s := fun h => hx (hs h)
    have hys : y ∉ s := fun h => hy (hs h)
    simp [qz, hxs, hys, hxy, hyx]
  have h3 : qw U (fun s => qz P x y (insert x (insert y s))) = 0 := by
    simp [qw, qz]
  rw [qy _ _ x (by simp [hx, hxy]), qy _ _ y hy,
    qy _ _ y hy, h0, h1, h2, h3]
  ring

theorem qB (U : Finset α) :
    qw U (fun _ => True) = (1 + X) ^ U.card := by
  classical
  induction U using Finset.induction_on with
  | empty => simp [qw]
  | @insert x U hx ih =>
      rw [qy U (fun _ => True) x hx]
      change qw U (fun _ => True) + X * qw U (fun _ => True) = _
      rw [ih, Finset.card_insert_of_notMem hx, pow_succ]
      ring

variable {ι : Type*} [DecidableEq ι]

def qC (F : Finset α) (L R : ι → α) (I : Finset ι) : Finset α :=
  F ∪ I.image L ∪ I.image R

def qD (L R : ι → α) (I : Finset ι) (s : Finset α) : Prop :=
  ∀ i ∈ I, ¬(L i ∈ s ∧ R i ∈ s)

lemma qE (F : Finset α) (L R : ι → α) (I : Finset ι)
    {i : ι} (hi : i ∈ I) : L i ∈ qC F L R I := by
  exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem L hi))

lemma qF (F : Finset α) (L R : ι → α) (I : Finset ι)
    {i : ι} (hi : i ∈ I) : R i ∈ qC F L R I := by
  exact Finset.mem_union_right _ (Finset.mem_image_of_mem R hi)

lemma qG (F : Finset α) (L R : ι → α) (I : Finset ι)
    (s : Finset α) (x : α) (hx : x ∉ qC F L R I) :
    qD L R I (s.erase x) ↔ qD L R I s := by
  unfold qD
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  have hl : L i ≠ x := by
    intro he
    exact hx (he ▸ qE F L R I hi)
  have hr : R i ≠ x := by
    intro he
    exact hx (he ▸ qF F L R I hi)
  simp [Finset.mem_erase, hl, hr]

theorem qH (F : Finset α) (L R : ι → α) (I : Finset ι)
    (hL : Function.Injective L) (hR : Function.Injective R)
    (hLR : ∀ i j, L i ≠ R j)
    (hfL : ∀ i, L i ∉ F) (hfR : ∀ i, R i ∉ F) :
    qw (qC F L R I) (qD L R I) =
      (1 + X) ^ F.card * (1 + 2 * X) ^ I.card := by
  classical
  induction I using Finset.induction_on with
  | empty =>
      have hp : qD L R (∅ : Finset ι) = (fun _ : Finset α => True) := by
        funext s
        simp [qD]
      simpa [qC, hp] using qB F
  | @insert i I hi ih =>
      have hl : L i ∉ qC F L R I := by
        simp only [qC, Finset.mem_union, Finset.mem_image]
        rintro ((hf | ⟨j, hj, he⟩) | ⟨j, hj, he⟩)
        · exact hfL i hf
        · exact hi ((hL he) ▸ hj)
        · exact hLR i j he.symm
      have hr : R i ∉ qC F L R I := by
        simp only [qC, Finset.mem_union, Finset.mem_image]
        rintro ((hf | ⟨j, hj, he⟩) | ⟨j, hj, he⟩)
        · exact hfR i hf
        · exact hLR j i he
        · exact hi ((hR he) ▸ hj)
      have hv : qC F L R (insert i I) =
          insert (L i) (insert (R i) (qC F L R I)) := by
        ext z
        simp only [qC, Finset.image_insert, Finset.mem_union, Finset.mem_insert]
        tauto
      calc
        qw (qC F L R (insert i I)) (qD L R (insert i I)) =
            qw (insert (L i) (insert (R i) (qC F L R I)))
              (qz (qD L R I) (L i) (R i)) := by
          rw [hv]
          apply qx
          intro s hs
          dsimp only [qz]
          rw [qG F L R I (s.erase (L i)) (R i) hr,
            qG F L R I s (L i) hl]
          simp [qD, and_comm]
        _ = (1 + 2 * X) * qw (qC F L R I) (qD L R I) :=
          qA _ _ _ _ hl hr (hLR i i)
        _ = (1 + X) ^ F.card * (1 + 2 * X) ^ (insert i I).card := by
          rw [ih, Finset.card_insert_of_notMem hi, pow_succ]
          ring

noncomputable def qI (U : Finset α) (P : Finset α → Prop) (k : ℕ) : ℕ := by
  classical
  exact ((U.powersetCard k).filter P).card

theorem qJ (U : Finset α) (P : Finset α → Prop) (k : ℕ) :
    (qw U P).coeff k = (qI U P k : ℤ) := by
  classical
  unfold qw qI
  rw [Polynomial.finsetSum_coeff]
  calc
    (∑ s ∈ U.powerset, (if P s then (X : Polynomial ℤ) ^ s.card else 0).coeff k) =
        ∑ s ∈ (U.powersetCard k).filter P, (1 : ℤ) := by
      rw [Finset.powersetCard_eq_filter, Finset.filter_filter, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro s hs
      by_cases hp : P s
      · by_cases hc : s.card = k
        · simp [hp, hc]
        · simp [hp, hc, Ne.symm hc]
      · simp [hp]
    _ = _ := by simp

theorem qK (n k : ℕ) (hk : k ≤ n) :
    qw (Finset.Icc 1 n)
      (fun s => ∀ x ∈ Finset.Icc 1 ((k-1)/2), ¬(x ∈ s ∧ k-x ∈ s)) =
      (1 + 2 * X) ^ ((k-1)/2) * (1 + X) ^ (n - 2*((k-1)/2)) := by
  classical
  let r := (k-1)/2
  let I : Finset (Fin r) := Finset.univ
  let L : Fin r → ℕ := fun i => i.val + 1
  let R : Fin r → ℕ := fun i => k - (i.val + 1)
  let U := Finset.Icc 1 n
  let S := I.image L ∪ I.image R
  let F := U \ S
  have hL : Function.Injective L := by
    intro i j h
    apply Fin.ext
    dsimp [L] at h
    omega
  have hR : Function.Injective R := by
    intro i j h
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    dsimp [R] at h
    dsimp [r] at hi hj
    omega
  have hLR : ∀ i j, L i ≠ R j := by
    intro i j h
    have hi := i.isLt
    have hj := j.isLt
    dsimp [L, R] at h
    dsimp [r] at hi hj
    omega
  have hLb (i : Fin r) : L i ∈ U := by
    apply Finset.mem_Icc.mpr
    have hi := i.isLt
    dsimp [L]
    dsimp [r] at hi
    omega
  have hRb (i : Fin r) : R i ∈ U := by
    apply Finset.mem_Icc.mpr
    have hi := i.isLt
    dsimp [R]
    dsimp [r] at hi
    omega
  have hS : S ⊆ U := by
    intro x hx
    rcases Finset.mem_union.mp hx with hl | hr
    · rcases Finset.mem_image.mp hl with ⟨i, hi, rfl⟩
      exact hLb i
    · rcases Finset.mem_image.mp hr with ⟨i, hi, rfl⟩
      exact hRb i
  have hfL : ∀ i, L i ∉ F := by
    intro i hi
    exact (Finset.mem_sdiff.mp hi).2
      (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
  have hfR : ∀ i, R i ∉ F := by
    intro i hi
    exact (Finset.mem_sdiff.mp hi).2
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
  have hv : qC F L R I = U := by
    change (U \ S) ∪ I.image L ∪ I.image R = U
    rw [Finset.union_assoc]
    exact Finset.sdiff_union_of_subset hS
  have hd : Disjoint (I.image L) (I.image R) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨j, hj, he⟩
    exact hLR i j he.symm
  have hScard : S.card = 2*r := by
    dsimp [S]
    rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective I hL,
      Finset.card_image_of_injective I hR]
    simp [I, two_mul]
  have hFcard : F.card = n-2*r := by
    change (U \ S).card = n-2*r
    rw [Finset.card_sdiff_of_subset hS, hScard]
    simp [U]
  have hm := qH F L R I hL hR hLR hfL hfR
  rw [hv, hFcard, show I.card = r by simp [I]] at hm
  have hp : ∀ s, qD L R I s ↔
      ∀ x ∈ Finset.Icc 1 r, ¬(x ∈ s ∧ k-x ∈ s) := by
    intro s
    constructor
    · intro h x hx
      have hb := Finset.mem_Icc.mp hx
      let i : Fin r := ⟨x-1, by omega⟩
      have hi := h i (Finset.mem_univ _)
      have he : i.val+1=x := by dsimp [i]; omega
      simpa only [L, R, he] using hi
    · intro h i hi
      have hb : L i ∈ Finset.Icc 1 r := by
        apply Finset.mem_Icc.mpr
        have ht := i.isLt
        dsimp [L]
        omega
      exact h (L i) hb
  change qw U (fun s => ∀ x ∈ Finset.Icc 1 r, ¬(x ∈ s ∧ k-x ∈ s)) =
    (1 + 2*X)^r * (1+X)^(n-2*r)
  calc
    _ = qw U (qD L R I) := qx U _ _ (fun s hs => (hp s).symm)
    _ = _ := by rw [hm]; ring

end A367396Matching
namespace A367396Polynomial
open Polynomial

lemma qL (r m k : ℕ) (hrk : r < k) :
    (((1+2*X)^r * (1+X)^m : Polynomial ℤ).coeff k) =
      ∑ j ∈ Finset.range (r+1),
        (r.choose j : ℤ)*2^j*(m.choose (k-j) : ℤ) := by
  rw [show (1+2*X : Polynomial ℤ)=2*X+1 by ring, add_pow, Finset.sum_mul, finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro j hj
  have hjr : j ≤ r := by simpa using Finset.mem_range.mp hj
  have he : ((2*X)^j * 1^(r-j) * (r.choose j : Polynomial ℤ)) * (1+X)^m =
      C ((r.choose j : ℤ)*2^j) * ((1+X)^m * X^j) := by
    simp only [map_mul, map_pow, map_natCast, map_ofNat, one_pow, mul_pow]
    ring
  rw [he, coeff_C_mul, coeff_mul_X_pow', if_pos (by omega), coeff_one_add_X_pow]

end A367396Polynomial
namespace A367396Support
open Polynomial A367396Matching

theorem qM (n k : ℕ) (hk : k ≤ n) :
    (q7 n k : ℤ) =
      (((1+2*X)^((k-1)/2) * (1+X)^(n-2*((k-1)/2)) : Polynomial ℤ).coeff k) := by
  classical
  rw [← qK n k hk, qJ]
  congr 1
  unfold q7 qI
  congr 1
  ext s
  simp only [Finset.mem_filter]
  by_cases hs : s ∈ (Finset.Icc 1 n).powersetCard k
  · simp only [hs, true_and]
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hs
    exact qb s k hcard (fun x hx =>
      (Finset.mem_Icc.mp (hsub hx)).1)
  · simp [hs]

theorem qN (n k : ℕ) (hk : k ≤ n) :
    q7 n k =
      ∑ j ∈ Finset.range ((k-1)/2+1),
        ((k-1)/2).choose j * 2^j * (n-2*((k-1)/2)).choose (k-j) := by
  by_cases hz : k = 0
  · subst k
    simp [q9]
  · have h := qM n k hk
    rw [A367396Polynomial.qL _ _ _ (by omega)] at h
    exact_mod_cast h

end A367396Support

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a367396.main := by
  have ha (n : ℕ) : A367396Support.q4 n = OMA.S_oeis_a367396.a n := by
    classical
    unfold A367396Support.q4 OMA.S_oeis_a367396.a
    congr 1
    apply Finset.filter_congr
    intro s hs
    rfl
  simpa only [ha] using A367396Support.qc
    (A367396Support.qv A367396Support.qN)
