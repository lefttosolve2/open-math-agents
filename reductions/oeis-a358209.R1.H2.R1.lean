import OMAReductions.R_oeis_a358209_R1

-- Reduction oeis-a358209.R1.H2.R1
-- Credit: @billylubanski

namespace OMA.R_oeis_a358209_R1_H2_R1
open Finset ArithmeticFunction

/-- Maynard–Tao for admissible affine tuples. See Banks, Pollack and Pomerance,
Symmetric primes revisited, Theorem 3.3. -/
def H1 : Prop :=
  ∀ m : ℕ, 2 < m → ∃ k : ℕ, ∀ g b : Fin k → ℕ,
    (∀ i, 0 < g i) →
    (∀ i j, i ≠ j → g i * b j ≠ g j * b i) →
    (∀ r : ℕ, r.Prime → ∃ t : ℕ, ∀ i, ¬ r ∣ g i * t + b i) →
    ∀ B : ℕ, ∃ t ≥ B, m ≤ (univ.filter (fun i => (g i * t + b i).Prime)).card

/-- A finite CRT arrangement. Each form represents a quotient at one distinguished
offset. At the other offsets, for each possible dilation, a prime congruent to
minus one occurs to exponent exactly one. -/
def H2 : Prop :=
  ∀ p k : ℕ, p.Prime → 2 < p →
    ∃ (g b h q : Fin k → ℕ) (H : ℕ),
      (∀ i, 0 < g i) ∧
      (∀ i j, i ≠ j → g i * b j ≠ g j * b i) ∧
      (∀ r : ℕ, r.Prime → ∃ t : ℕ, ∀ i, ¬ r ∣ g i * t + b i) ∧
      Function.Injective h ∧ Function.Injective q ∧
      (∀ i, 0 < h i ∧ h i ≤ H ∧ (q i).Prime ∧ q i ≡ 1 [MOD p]) ∧
      ∀ t : ℕ, ∃ n ≥ t,
        (∀ i, n+h i = q i * (g i*t + b i) ∧ g i*t + b i ≡ 1 [MOD p] ∧
          ∀ j, ¬ q j ∣ g i*t + b i) ∧
        ∀ s : Finset (Fin k), let A := ∏ j ∈ s, q j ^ (p-2)
          ∀ y : ℕ, 0 < y → y ≤ A*H → (∀ i, y ≠ A*h i) →
            ∃ r : ℕ, r.Prime ∧ p ∣ r+1 ∧ r ∣ A*n+y ∧ ¬r^2 ∣ A*n+y

end OMA.R_oeis_a358209_R1_H2_R1

namespace OMA.R_oeis_a358209_R1_H2_R1
open Finset ArithmeticFunction

lemma prime_power_residue {p r : ℕ} (hr : r.Prime) (he : r ≡ 1 [MOD p]) (j : ℕ) :
    (sigma 1 (r^j) : ZMod p) = ((j+1 : ℕ) : ZMod p) := by
  have h : (r : ZMod p) = 1 := by simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr he
  rw [sigma_one_apply_prime_pow hr]
  simp [h]

lemma prime_residue {p r : ℕ} (hr : r.Prime) (he : r ≡ 1 [MOD p]) :
    (sigma 1 r : ZMod p) = 2 := by
  simpa using prime_power_residue hr he 1

lemma gap_vanish {p r x : ℕ} (hr : r.Prime) (he : p ∣ r+1) (hd : r ∣ x)
    (hn : ¬ r^2 ∣ x) : (sigma 1 x : ZMod p) = 0 := by
  obtain ⟨u,rfl⟩ := hd
  have hc : r.Coprime u := hr.coprime_iff_not_dvd.mpr (by
    intro h
    apply hn
    rw [sq]
    exact Nat.mul_dvd_mul_left _ h)
  have hs : sigma 1 r = r+1 := by
    simpa [Finset.sum_range_succ,add_comm] using sigma_one_apply_prime_pow (i:=1) hr
  rw [isMultiplicative_sigma.map_mul_of_coprime hc,Nat.cast_mul,hs,
    (ZMod.natCast_eq_zero_iff _ _).mpr he,zero_mul]

lemma factor_free {p k : ℕ} {q : Fin k → ℕ}
    (hp : ∀ i, (q i).Prime) (hi : Function.Injective q)
    {i : Fin k} {s : Finset (Fin k)} (hn : i ∉ s) :
    (q i).Coprime (∏ j ∈ s, q j ^ (p-2)) := by
  exact Nat.Coprime.prod_right fun j hj =>
    ((Nat.coprime_primes (hp i) (hp j)).mpr (fun h => hn (hi h ▸ hj))).pow_right _

lemma dilation_residue {p k : ℕ} {q : Fin k → ℕ} (hp : 2 < p)
    (hq : ∀ i, (q i).Prime) (hi : Function.Injective q)
    (he : ∀ i, q i ≡ 1 [MOD p]) (s : Finset (Fin k)) :
    (sigma 1 (∏ j ∈ s, q j ^ (p-2)) : ZMod p) = (-1)^s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hn ih =>
    have hc := (factor_free (p:=p) hq hi hn).pow_left (p-2)
    have h0 : ((p-2+1 : ℕ) : ZMod p) = -1 := by
      apply eq_neg_iff_add_eq_zero.mpr
      rw [← Nat.cast_succ,show (p-2+1).succ = p by omega]
      simp
    rw [prod_insert hn,isMultiplicative_sigma.map_mul_of_coprime hc,Nat.cast_mul,
      prime_power_residue (hq i) (he i),h0,ih,card_insert_of_notMem hn,pow_succ']

lemma anchor_residue {p k : ℕ} {q : Fin k → ℕ} (hp : 2 < p)
    (hq : ∀ i, (q i).Prime) (hi : Function.Injective q)
    (he : ∀ i, q i ≡ 1 [MOD p]) (s : Finset (Fin k)) (i : Fin k) (u : ℕ)
    (hu : ∀ j, ¬ q j ∣ u) (hr : u ≡ 1 [MOD p]) (hprime : i ∉ s → u.Prime) :
    (sigma 1 ((∏ j ∈ s, q j ^ (p-2)) * (q i * u)) : ZMod p) =
      if i ∈ s then 0 else (-1)^s.card * (2*2) := by
  have hcop (j : Fin k) : (q j).Coprime u := (hq j).coprime_iff_not_dvd.mpr (hu j)
  split
  · rename_i his
    let A := ∏ j ∈ s.erase i, q j ^ (p-2)
    have hc : (q i^(p-1)).Coprime (A*u) :=
      ((factor_free (p:=p) hq hi (notMem_erase i s)).mul_right (hcop i)).pow_left _
    have hprod : (∏ j ∈ s, q j ^ (p-2)) * (q i * u) = q i^(p-1)*(A*u) := by
      rw [← mul_prod_erase _ _ his, show p-1 = (p-2)+1 by omega,pow_succ]
      dsimp [A]
      ring
    rw [hprod,isMultiplicative_sigma.map_mul_of_coprime hc,Nat.cast_mul,
      prime_power_residue (hq i) (he i),show p-1+1=p by omega]
    simp
  · rename_i his
    have hc := (factor_free (p:=p) hq hi his).symm.mul_right
      (Nat.Coprime.prod_left (fun j _ => (hcop j).pow_left (p-2)))
    rw [isMultiplicative_sigma.map_mul_of_coprime hc,Nat.cast_mul,
      dilation_residue hp hq hi he, isMultiplicative_sigma.map_mul_of_coprime (hcop i),
      Nat.cast_mul,prime_residue (hq i) (he i),prime_residue (hprime his) hr]

end OMA.R_oeis_a358209_R1_H2_R1

namespace Mask358209
open OMA.S_oeis_a358209

private lemma list_length (k : ℕ) : (L k).length = k+2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [L, ih]

private lemma extends_list {i j x : ℕ} (h : i ≤ j) (hx : x ∈ L i) : x ∈ L j := by
  induction j, h using Nat.le_induction with
  | base => exact hx
  | succ j _ ih => exact List.mem_append_left _ ih

-- Prefix stability follows the list argument in @perturbedmuffin's A359256 reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a359256.R1.lean
private lemma list_stable (k m i : ℕ) (hkm : k ≤ m) (hi : i < k+2) :
    (L m).getD i 0 = (L k).getD i 0 := by
  induction m, hkm using Nat.le_induction with
  | base => rfl
  | succ m hkm ih =>
    rw [L, List.getD_append _ _ _ _ (by rw [list_length]; omega), ih]

private lemma in_range {m k : ℕ} (hm : m ∈ L k) : ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hm
  refine ⟨i+1, by omega, ?_⟩
  unfold a
  rw [Nat.add_sub_cancel]
  have h' : i < k+2 := by simpa only [list_length] using hi
  have eq : (L (i+1)).getD i 0 = (L k).getD i 0 := by
    rcases le_total k (i+1) with h|h
    · exact list_stable _ _ _ h h'
    · exact (list_stable _ _ _ h (by omega)).symm
  rw [eq, List.getD_eq_getElem _ _ hi, he]

/-- All values up to b which ever appear already occur in a common finite prefix. -/
private lemma settled (b : ℕ) :
    ∃ K : ℕ, ∀ x : ℕ, x < b → (∃ k, x ∈ L k) → x ∈ L K := by
  induction b with
  | zero => exact ⟨0, fun x hx => by omega⟩
  | succ b ih =>
    obtain ⟨K,hK⟩ := ih
    by_cases h : ∃ k, b ∈ L k
    · obtain ⟨k,hk⟩ := h
      refine ⟨max K k, fun x hx hmem => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hx) with hlt|rfl
      · exact extends_list (le_max_left _ _) (hK _ hlt hmem)
      · exact extends_list (le_max_right _ _) hk
    · exact ⟨K, fun x hx he => hK x (by
        have : x ≠ b := by rintro rfl; exact h he
        omega) he⟩

theorem coverage (h : ∀ p : ℕ, p.Prime → 2 < p → ∀ B : ℕ, ∃ n ≥ B,
    p ∣ (∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.sigma 1 k)) :
    OMA.R_oeis_a358209_R1.H2 := by
  intro m hm
  by_cases h1 : m = 1
  · subst m; exact in_range (k:=0) (by simp [L])
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime h1
  have hd : p ∣ m := Nat.minFac_dvd m
  have hodd : 2 < p := hp.two_le.lt_of_ne (by
    intro he
    exact hm.not_two_dvd_nat (he.symm ▸ hd))
  obtain ⟨K,hK⟩ := settled (m+1)
  obtain ⟨n,hn,hs⟩ := h p hp hodd (K+2)
  let j := n-2
  have hl : (L j).length = n := by rw [list_length]; unfold j; omega
  by_cases hmem : m ∈ L j
  · exact in_range hmem
  let E : Set ℕ := {x | 0 < x ∧ x ∉ L j ∧
    1 < Nat.gcd x (∑ k ∈ Finset.Icc 1 (L j).length, ArithmeticFunction.sigma 1 k)}
  have he : m ∈ E := by
    refine ⟨hm.pos,hmem,?_⟩
    rw [hl]
    exact lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd
      (Nat.gcd_pos_of_pos_left _ hm.pos) (Nat.dvd_gcd hd hs))
  have hnext : nextTerm (L j) ∈ E := Nat.sInf_mem (show E.Nonempty from ⟨m,he⟩)
  have hle : nextTerm (L j) ≤ m := Nat.sInf_le he
  have ha : nextTerm (L j) ∈ L (j+1) := by simp [L]
  exact (hnext.2.1 (extends_list (show K ≤ j by unfold j; omega)
    (hK _ (Nat.lt_succ_of_le hle) ⟨j+1,ha⟩))).elim

end Mask358209


namespace Mask358209

open Finset

theorem walk {p B U : ℕ} (hp : p.Prime) (hBU : B ≤ U) (T : Finset ℕ)
    (hT : T ⊆ Finset.Ioc B U) (hc : T.card = p - 1)
    (r : ZMod p) (hr : r ≠ 0)
    (hs : ∀ x ∈ Finset.Ioc B U,
      (ArithmeticFunction.sigma 1 x : ZMod p) = if x ∈ T then r else 0) :
    ∃ n ≥ B, p ∣ (∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.sigma 1 k) := by
  letI : Fact p.Prime := ⟨hp⟩
  let S (n : ℕ) : ZMod p :=
    ↑(∑ k ∈ Icc 1 n, ArithmeticFunction.sigma 1 k : ℕ)
  let C (n : ℕ) := (T.filter (· ≤ n)).card
  have hist (n : ℕ) (hl : B ≤ n) (hu : n ≤ U) :
      S n = S B + (C n : ZMod p) * r ∧
      ∀ i ≤ C n, ∃ j ≥ B, S j = S B + (i : ZMod p) * r := by
    induction n, hl using Nat.le_induction with
    | base =>
      have hb : T.filter (· ≤ B) = ∅ := by
        ext x
        simp only [mem_filter,notMem_empty,iff_false]
        exact fun h => (mem_Ioc.mp (hT h.1)).1.not_ge h.2
      have hz : C B = 0 := by simp [C,hb]
      rw [hz]
      refine ⟨by simp, ?_⟩
      intro i hi
      exact ⟨B,le_rfl,by simp [show i = 0 by omega]⟩
    | succ n hn ih =>
      obtain ⟨hprev,hpast⟩ := ih (by omega)
      have hsum : S (n+1) = S n + (if n+1 ∈ T then r else 0) := by
        have he : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
          ext x; simp only [mem_insert,mem_Icc]; omega
        unfold S
        rw [he,sum_insert (by simp),Nat.cast_add,add_comm,
          hs (n+1) (mem_Ioc.mpr ⟨by omega,hu⟩)]
      have hcstep : C (n+1) = C n + if n+1 ∈ T then 1 else 0 := by
        by_cases hm : n+1 ∈ T
        · have he : T.filter (· ≤ n+1) = insert (n+1) (T.filter (· ≤ n)) := by
            ext x
            simp only [mem_insert,mem_filter]
            by_cases hx : x = n+1
            · simp [hx,hm]
            · rw [or_iff_right hx, show (x ≤ n+1) = (x ≤ n) by apply propext; omega]
          unfold C
          rw [he,card_insert_of_notMem (by simp),if_pos hm]
        · have he : T.filter (· ≤ n+1) = T.filter (· ≤ n) := by
            ext x
            simp only [mem_filter]
            by_cases hx : x = n+1
            · simp [hx,hm]
            · rw [show (x ≤ n+1) = (x ≤ n) by apply propext; omega]
          unfold C
          rw [he,if_neg hm, Nat.add_zero]
      have hnow : S (n+1) = S B + (C (n+1) : ZMod p)*r := by
        rw [hsum,hprev,hcstep]
        split <;> simp [add_mul,add_assoc]
      refine ⟨hnow,fun i hi => ?_⟩
      by_cases hle : i ≤ C n
      · exact hpast i hle
      · have hieq : i = C (n+1) := by split at hcstep <;> omega
        exact ⟨n+1,by omega,by rw [hieq,hnow]⟩
  have hlast : C U = p-1 := by
    have he : T.filter (· ≤ U) = T :=
      filter_true_of_mem fun _ h => (mem_Ioc.mp (hT h)).2
    simp only [C,he,hc]
  let z : ZMod p := -S B / r
  have hz : z.val ≤ C U := by rw [hlast]; have := z.val_lt; omega
  obtain ⟨n,hn,he⟩ := (hist U hBU le_rfl).2 z.val hz
  refine ⟨n,hn,(ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
  change S n = 0
  rw [he,ZMod.natCast_zmod_val]
  simp [z,div_mul_cancel₀ _ hr]
end Mask358209

namespace OMA.R_oeis_a358209_R1_H2_R1
open Finset ArithmeticFunction

lemma totals_zero (hyp : H1) (prep : H2) (p : ℕ) (hp : p.Prime)
    (hp2 : 2 < p) (B : ℕ) :
    ∃ n ≥ B, p ∣ (∑ k ∈ Icc 1 n, sigma 1 k) := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨k,hk⟩ := hyp p hp2
  obtain ⟨g,b,h,q,H,hg,hd,had,hh,hq,hdata,hts⟩ := prep p k hp hp2
  obtain ⟨t,ht,hnum⟩ := hk g b hg hd had B
  obtain ⟨J,hJ,hc⟩ := exists_subset_card_eq (le_trans (Nat.sub_le p 1) hnum)
  obtain ⟨n,hn,hrow,hgap⟩ := hts t
  let s := Jᶜ
  let A := ∏ j ∈ s, q j ^ (p-2)
  have hA : 0 < A := prod_pos fun i _ => pow_pos (hdata i).2.2.1.pos _
  let f (i : Fin k) := A*n + A*h i
  have hf : Function.Injective f := by
    intro i j he
    exact hh (Nat.eq_of_mul_eq_mul_left hA (Nat.add_left_cancel he))
  let T := J.image f
  have hT : T ⊆ Ioc (A*n) (A*n + A*H) := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_Ioc.mpr ⟨Nat.lt_add_of_pos_right (Nat.mul_pos hA (hdata i).1),
      Nat.add_le_add_left (Nat.mul_le_mul_left A (hdata i).2.1) _⟩
  have hcT : T.card = p-1 := (card_image_of_injective J hf).trans hc
  let r : ZMod p := (-1)^s.card*(2*2)
  have hr : r ≠ 0 := by
    have h2 : (2 : ZMod p) ≠ 0 := by
      have h0 : ¬ p ∣ 2 := fun he => hp2.not_ge (Nat.le_of_dvd (by omega) he)
      simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp h0
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (mul_ne_zero h2 h2)
  suffices hhits : ∀ x ∈ Ioc (A*n) (A*n + A*H),
      (sigma 1 x : ZMod p) = if x ∈ T then r else 0 by
    obtain ⟨j,hj,hzero⟩ := Mask358209.walk hp (Nat.le_add_right _ _) T hT hcT r hr hhits
    exact ⟨j,le_trans ht (le_trans hn ((Nat.le_mul_of_pos_left n hA).trans hj)),hzero⟩
  intro x hx
  obtain ⟨hxl,hxu⟩ := mem_Ioc.mp hx
  obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le hxl.le
  by_cases he : ∃ i, y = A*h i
  · obtain ⟨i,rfl⟩ := he
    have hin : A*n+A*h i ∈ T ↔ i ∈ J := by
      constructor
      · intro hz
        obtain ⟨j,hj,he⟩ := mem_image.mp hz
        exact hf he ▸ hj
      exact fun hij => mem_image.mpr ⟨i,hij,rfl⟩
    obtain ⟨hi,hm,hnq⟩ := hrow i
    have hj : i ∉ s → (g i*t+b i).Prime := fun hns =>
      (mem_filter.mp (hJ (by simpa [s] using hns))).2
    simp only [hin]
    dsimp [A]
    rw [← Nat.mul_add,hi,anchor_residue hp2 (fun j => (hdata j).2.2.1) hq
      (fun j => (hdata j).2.2.2) s i _ hnq hm hj]
    by_cases hij : i ∈ J <;> simp [s,hij,r]
  · push Not at he
    have hout : A*n+y ∉ T := by
      intro h
      obtain ⟨i,_,hi⟩ := mem_image.mp h
      exact he i (Nat.add_left_cancel hi.symm)
    rw [if_neg hout]
    obtain ⟨l,hl,hp',hd',he'⟩ := hgap s y (by omega) (Nat.le_of_add_le_add_left hxu) he
    exact gap_vanish hl hp' hd' he'

theorem main : H1 → H2 → OMA.R_oeis_a358209_R1.H2 := by
  intro h1 h2
  exact Mask358209.coverage (totals_zero h1 h2)

end OMA.R_oeis_a358209_R1_H2_R1
