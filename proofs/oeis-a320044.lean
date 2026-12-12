import OMAStatements.S_oeis_a320044
import Mathlib

section

namespace PowerPerm320

def foldPow (p e x : ℕ) : ℕ := min (x ^ e % p) (p - x ^ e % p)

private lemma pow_inj {p e : ℕ} [Fact p.Prime] (hc : Nat.Coprime e (p-1))
    {x y : ZMod p} (hx : x ≠ 0) (hy : y ≠ 0) (h : x^e = y^e) : x = y := by
  have hc' : (Nat.card (ZMod p)ˣ).Coprime e := by
    simpa only [Nat.card_eq_fintype_card, ZMod.card_units] using hc.symm
  let a := Units.mk0 x hx
  let b := Units.mk0 y hy
  have he : a^e = b^e := Units.ext (by simpa [a,b] using h)
  exact congrArg Units.val (hc'.pow_left_bijective.injective he)

private theorem val_fold (p e x : ℕ) :
    foldPow p e x = min (((x : ZMod p)^e).val) (p-((x : ZMod p)^e).val) := by
  simp only [foldPow, ← Nat.cast_pow, ZMod.val_natCast]

theorem foldPow_bijOn {p e : ℕ} (hp : p.Prime) (hpodd : Odd p) (he : Odd e)
    (hc : Nat.Coprime e (p-1)) :
    Set.BijOn (foldPow p e) (↑(Finset.Icc 1 (p/2)) : Set ℕ) (↑(Finset.Icc 1 (p/2)) : Set ℕ) := by
  let : Fact p.Prime := ⟨hp⟩
  have pp := hp.pos
  let H := Finset.Icc 1 (p/2)
  have aux (x : ℕ) (hx : x ∈ H) :
      (x : ZMod p).val = x ∧ (x : ZMod p) ≠ 0 := by
    obtain ⟨hl,hh⟩ := Finset.mem_Icc.mp hx
    have hv : (x : ZMod p).val = x := ZMod.val_natCast_of_lt (by omega)
    refine ⟨hv, ?_⟩
    exact (ZMod.val_eq_zero _).not.mp (by omega)
  have mapH : Set.MapsTo (foldPow p e) (H : Set ℕ) (H : Set ℕ) := by
    intro x hx
    obtain ⟨_, hx0⟩ := aux x hx
    have hlt := ZMod.val_lt ((x : ZMod p)^e)
    have hgt := (ZMod.val_pos).mpr (pow_ne_zero e hx0)
    apply Finset.mem_Icc.mpr
    rw [val_fold]
    omega
  apply (H.finite_toSet.injOn_iff_bijOn_of_mapsTo mapH).mp
  intro x hx y hy hxy
  obtain ⟨hvx, hx0⟩ := aux x hx
  obtain ⟨hvy, hy0⟩ := aux y hy
  rw [val_fold, val_fold] at hxy
  have hltx := ZMod.val_lt ((x : ZMod p)^e)
  have hlty := ZMod.val_lt ((y : ZMod p)^e)
  have cases : ((x : ZMod p)^e).val = ((y : ZMod p)^e).val ∨
      ((x : ZMod p)^e).val = p - ((y : ZMod p)^e).val := by omega
  rcases cases with hh | hh
  · have heq := pow_inj hc hx0 hy0 (ZMod.val_injective _ hh)
    exact hvx.symm.trans ((congrArg ZMod.val heq).trans hvy)
  · let : NeZero ((y : ZMod p)^e) := ⟨pow_ne_zero _ hy0⟩
    rw [← ZMod.val_neg_of_ne_zero] at hh
    have hpow : (x : ZMod p)^e = (-(y : ZMod p))^e := by
      rw [he.neg_pow]
      exact ZMod.val_injective _ hh
    have heq := pow_inj hc hx0 (neg_ne_zero.mpr hy0) hpow
    let : NeZero (y : ZMod p) := ⟨hy0⟩
    have hnum := congrArg ZMod.val heq
    rw [ZMod.val_neg_of_ne_zero, hvx, hvy] at hnum
    obtain ⟨_, hxh⟩ := Finset.mem_Icc.mp hx
    obtain ⟨_, hyh⟩ := Finset.mem_Icc.mp hy
    obtain ⟨s, hs⟩ := hpodd
    omega

end PowerPerm320

namespace PowerSign320

open OMA.S_oeis_a320044 Finset

theorem folded_count {p e : ℕ} (hp : p.Prime) (hodd : Odd p) (he : e ≠ 0)
    (hb : Set.BijOn (fun x : ℕ => min (x^e%p) (p-x^e%p))
      (↑(Icc 1 (p/2)) : Set ℕ) (↑(Icc 1 (p/2)) : Set ℕ)) :
    (-1 : ZMod p) ^ cnt e p = ((p/2).factorial : ZMod p) ^ (e-1) := by
  have : Fact p.Prime := ⟨hp⟩
  let H := Icc 1 (p/2)
  let b (x : ℕ) := min (x^e%p) (p-x^e%p)
  let s (x : ℕ) : ZMod p := if p < 2*(x^e%p) then -1 else 1
  have hf : (∏ x ∈ H, (x : ZMod p)) = ((p/2).factorial : ZMod p) := by
    rw [← Finset.prod_natCast H (fun x => x)]
    apply congrArg (fun t : ℕ => (t : ZMod p))
    simpa only [H, Finset.Ico_add_one_right_eq_Icc] using Finset.prod_Ico_id_eq_factorial (p/2)
  have hfold : (∏ x ∈ H, (b x : ZMod p)) = ∏ x ∈ H, (x : ZMod p) :=
    Finset.prod_bij (fun x _ => b x) (fun _ hx => hb.mapsTo hx)
      (fun _ hx _ hy h => hb.injOn hx hy h) (fun y hy => by
        obtain ⟨x,hx,h⟩ := hb.surjOn hy
        exact ⟨x,hx,h⟩) (fun _ _ => rfl)
  have hrepr (x : ℕ) : (x : ZMod p)^e = s x * b x := by
    have hr := Nat.mod_lt (x^e) hp.pos
    by_cases hx : p < 2*(x^e%p)
    · dsimp only [s, b]
      rw [if_pos hx, min_eq_right (by omega), Nat.cast_sub (by omega),
        ZMod.natCast_self, ZMod.natCast_mod, Nat.cast_pow]
      ring
    · dsimp only [s, b]
      rw [if_neg hx, min_eq_left (by omega), one_mul, ZMod.natCast_mod, Nat.cast_pow]
  have hset : H.filter (fun x => p < 2*(x^e%p)) =
      (range p).filter (fun x => 0 < x ∧ 2*x < p ∧ p < 2*(x^e%p)) := by
    ext x
    rcases hodd with ⟨a, ha⟩
    simp only [H, mem_filter, mem_Icc, mem_range]
    omega
  have hs : (∏ x ∈ H, s x) = (-1 : ZMod p) ^ cnt e p := by
    simp only [s, Finset.prod_ite, Finset.prod_const, one_pow, mul_one, hset, cnt]
  have hprod : ((p/2).factorial : ZMod p)^e =
      (-1 : ZMod p)^cnt e p * ((p/2).factorial : ZMod p) := by
    calc
      _ = ∏ x ∈ H, (x : ZMod p)^e := by rw [Finset.prod_pow, hf]
      _ = ∏ x ∈ H, (s x * b x) := Finset.prod_congr rfl (fun x _ => hrepr x)
      _ = _ := by rw [Finset.prod_mul_distrib, hs, hfold, hf]
  have hne : ((p/2).factorial : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, hp.dvd_factorial]
    have := hp.pos
    omega
  exact mul_right_cancel₀ hne (hprod.symm.trans (pow_sub_one_mul he _).symm)

end PowerSign320

open Finset OMA.S_oeis_a320044

private theorem half_factorial320 (p : ℕ) (hp : p.Prime) (hne : p ≠ 2) :
    ((p / 2).factorial : ZMod p) ^ 2 = (-1 : ZMod p) ^ (p / 2 + 1) := by
  let : Fact p.Prime := ⟨hp⟩
  let H := p / 2
  have hpmod := Nat.odd_iff.mp (hp.odd_of_ne_two hne)
  have hsum : H + H = p - 1 := by dsimp [H]; omega
  let a := fun i : ℕ => ((i + 1 : ℕ) : ZMod p)
  have hfact (n : ℕ) : ∏ i ∈ range n, a i = (n.factorial : ZMod p) := by
    simp only [a, ← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]
  have href (i : ℕ) (hi : i ∈ range H) : a (H + i) = (-1) * a (H - 1 - i) := by
    have hlt := Finset.mem_range.mp hi
    have hn : (H + i + 1) + (H - 1 - i + 1) = p := by dsimp [H] at *; omega
    have he : a (H+i) + a (H-1-i) = 0 := by
      change ((H + i + 1 : ℕ) : ZMod p) + ((H - 1 - i + 1 : ℕ) : ZMod p) = 0
      rw [← Nat.cast_add, hn, ZMod.natCast_self]
    linear_combination he
  have hupper : ∏ i ∈ range H, a (H + i) = (-1 : ZMod p)^H * (H.factorial : ZMod p) := by
    rw [Finset.prod_congr rfl href, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_range, Finset.prod_range_reflect, hfact]
  have hw := ZMod.wilsons_lemma p
  rw [← hfact, ← hsum, Finset.prod_range_add, hfact, hupper] at hw
  change (H.factorial : ZMod p)^2 = (-1 : ZMod p)^(H+1)
  rw [pow_succ (-1 : ZMod p)]
  rcases Nat.even_or_odd H with h | h
  · rw [h.neg_one_pow] at hw ⊢
    linear_combination hw
  · rw [h.neg_one_pow] at hw ⊢
    linear_combination -hw

private theorem quintic_even320 (p : ℕ) (hp : p.Prime) (hne : p ≠ 2)
    (hsign : (-1 : ZMod p) ^ cnt 5 p = ((p / 2).factorial : ZMod p) ^ 4) :
    Even (cnt 5 p) := by
  have hp2 := hp.two_le
  let : Fact (2 < p) := ⟨by omega⟩
  apply (neg_one_pow_eq_one_iff_even (R := ZMod p) ZMod.neg_one_ne_one).mp
  rw [hsign, show (4 : ℕ) = 2*2 by decide, pow_mul, half_factorial320 p hp hne,
    ← pow_mul, Nat.mul_comm, pow_mul]
  simp

private theorem cubic_difference_even320 (p : ℕ) (hp : p.Prime) (hp5 : p % 6 = 5)
    (hsign : (-1 : ZMod p) ^ cnt 3 p = ((p / 2).factorial : ZMod p) ^ 2) :
    Even (cnt 3 p - (p + 1) / 6) := by
  let : Fact (2 < p) := ⟨by omega⟩
  rw [half_factorial320 p hp (by omega)] at hsign
  rw [neg_one_pow_eq_pow_mod_two (cnt 3 p), neg_one_pow_eq_pow_mod_two (p / 2 + 1)] at hsign
  by_cases hc : cnt 3 p % 2 = 0
  · have hb : (p / 2 + 1) % 2 = 0 := by
      by_contra hno
      have h1 : (p / 2 + 1) % 2 = 1 := by omega
      rw [hc, h1, pow_zero, pow_one] at hsign
      exact ZMod.neg_one_ne_one hsign.symm
    rw [Nat.even_iff]
    omega
  · have hc' : cnt 3 p % 2 = 1 := by omega
    have hb : (p / 2 + 1) % 2 = 1 := by
      by_contra hno
      have h0 : (p / 2 + 1) % 2 = 0 := by omega
      rw [hc', h0, pow_one, pow_zero] at hsign
      exact ZMod.neg_one_ne_one hsign
    rw [Nat.even_iff]
    omega

namespace PowerSix320

open OMA.S_oeis_a320044

private theorem twice_card_filter {α : Type*} (s : Finset α) (P : α → Prop)
    [DecidablePred P] (e : α ≃ α) (hs : ∀ x, e x ∈ s ↔ x ∈ s)
    (hP : ∀ x ∈ s, P (e x) ↔ ¬P x) :
    2 * (s.filter P).card = s.card := by
  classical
  have he : (s.filter P).card = (s.filter (fun a => ¬P a)).card := by
    refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
    · intro x hx
      obtain ⟨hx, hpx⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨(hs _).2 hx, fun h => ((hP _ hx).1 h) hpx⟩
    · intro x _ y _ h
      exact e.injective h
    · intro y hy
      obtain ⟨hy, hpy⟩ := Finset.mem_filter.mp hy
      have hx : e.symm y ∈ s := (hs _).1 (by simpa using hy)
      refine ⟨e.symm y, Finset.mem_filter.mpr ⟨hx, ?_⟩, e.apply_symm_apply y⟩
      by_contra h
      exact hpy (by simpa using (hP _ hx).2 h)
  have hsum := Finset.card_filter_add_card_filter_not (s := s) P
  omega

theorem cnt_six_of_mod_four {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    cnt 6 p = (p-1)/4 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have hpodd : p % 2 = 1 := by omega
  let U : Finset (ZMod p) := Finset.univ.erase 0
  let V := U.filter (fun x => p < 2 * (x^6).val)
  let W := V.filter (fun x => 2*x.val < p)
  have hU (x : ZMod p) : x ∈ U ↔ x ≠ 0 := by simp [U]
  have hV (x : ZMod p) : x ∈ V ↔ x ≠ 0 ∧ p < 2*(x^6).val := by simp [V,hU]
  have hW (x : ZMod p) : x ∈ W ↔ x ≠ 0 ∧ p < 2*(x^6).val ∧ 2*x.val < p := by
    simp [W,hV,and_assoc]
  have hnegVal (x : ZMod p) (hx : x ≠ 0) : (-x).val = p-x.val := by
    let : NeZero x := ⟨hx⟩
    exact ZMod.val_neg_of_ne_zero _
  obtain ⟨i, hi⟩ := (ZMod.exists_sq_eq_neg_one_iff (p:=p)).2 (by omega)
  have hi0 : i ≠ 0 := by
    rintro rfl
    simp at hi
  have hi6 : i ^ 6 = -1 := calc
    i ^ 6 = (i*i)^3 := by ring
    _ = -1 := by rw [← hi]; norm_num
  have hvcard : 2*V.card = U.card := by
    apply twice_card_filter U (fun x => p < 2*(x^6).val) (Equiv.mulLeft₀ i hi0)
    · intro x
      change i*x ∈ U ↔ x ∈ U
      simp [hU, hi0]
    · intro x hx
      change (p < 2 * ((i*x)^6).val) ↔ _
      rw [mul_pow, hi6, neg_one_mul, hnegVal _ (pow_ne_zero _ ((hU _).1 hx))]
      have hv := (x^6).val_lt
      omega
  have hwcard : 2*W.card = V.card := by
    apply twice_card_filter V (fun x => 2*x.val < p) (Equiv.neg _)
    · intro x
      change (-x) ∈ V ↔ x ∈ V
      have hh : (-x)^6 = x^6 := by ring
      simp [hV, hh]
    · intro x hx
      change (2*(-x).val < p) ↔ _
      rw [hnegVal x ((hV x).1 hx).1]
      have h := x.val_lt
      omega
  have hUcard : U.card = p - 1 := by simp [U, ZMod.card]
  have hc : cnt 6 p = W.card := by
    unfold cnt
    have hvpow (k : ℕ) : ((k : ZMod p)^6).val = k^6%p := by
      rw [← Nat.cast_pow, ZMod.val_natCast]
    refine Finset.card_bij (fun k _ => (k : ZMod p)) ?_ ?_ ?_
    · intro k hk
      obtain ⟨hkr, hkpos, hlo, hhi⟩ := Finset.mem_filter.mp hk
      have hv := ZMod.val_natCast_of_lt (Finset.mem_range.mp hkr)
      exact (hW _).2 ⟨ZMod.val_pos.mp (by simpa only [hv] using hkpos),
        by simpa only [hvpow] using hhi, by simpa only [hv] using hlo⟩
    · intro a ha b hb hab
      have va := ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
      have vb := ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hb).1)
      simpa only [va,vb] using congrArg ZMod.val hab
    · intro x hx
      obtain ⟨hx0,hhi,hlo⟩ := (hW _).1 hx
      refine ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr x.val_lt, ZMod.val_pos.mpr hx0,
        hlo, ?_⟩, ZMod.natCast_zmod_val x⟩
      simpa only [← hvpow, ZMod.natCast_zmod_val] using hhi
  omega

theorem cnt_six {p : ℕ} (hp : p.Prime) (hp12 : p % 12 = 5) : cnt 6 p = (p-1)/4 :=
  cnt_six_of_mod_four hp (by omega)

theorem sixth_conjunct (p : ℕ) (hp : p.Prime) (hp12 : p % 12 = 5) :
    (p-5)/12 < cnt 6 p ∧ Odd (cnt 6 p - (p-5)/12) := by
  rw [cnt_six hp hp12]
  constructor
  · omega
  · exact ⟨p/12, by omega⟩

end PowerSix320

namespace Partial320
open OMA.S_oeis_a320044

theorem fifth (p : ℕ) (hp : p.Prime) (h5 : p % 5 ≠ 1) : Even (cnt 5 p) := by
  by_cases h2 : p = 2
  · subst p; decide
  have hc : Nat.Coprime 5 (p-1) := Nat.prime_five.coprime_iff_not_dvd.mpr (by
    have := hp.pos; omega)
  have oddp := hp.odd_of_ne_two h2
  apply quintic_even320 p hp h2
  exact PowerSign320.folded_count hp oddp (by decide : 5 ≠ 0)
    (PowerPerm320.foldPow_bijOn hp oddp (by decide : Odd 5) hc)

theorem cubeParity (p : ℕ) (hp : p.Prime) (h6 : p % 6 = 5) :
    Even (cnt 3 p - (p+1)/6) := by
  have hc : Nat.Coprime 3 (p-1) := Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)
  have oddp := hp.odd_of_ne_two (by omega)
  apply cubic_difference_even320 p hp h6
  exact PowerSign320.folded_count hp oddp (by decide : 3 ≠ 0)
    (PowerPerm320.foldPow_bijOn hp oddp (by decide : Odd 3) hc)

end Partial320

end

section

namespace PowerCorr320
open OMA.S_oeis_a320044
private theorem twice_card_filter {α : Type*} (s : Finset α) (P : α → Prop)
    [DecidablePred P] (e : α ≃ α) (hs : ∀ x, e x ∈ s ↔ x ∈ s)
    (hP : ∀ x ∈ s, P (e x) ↔ ¬P x) :
    2 * (s.filter P).card = s.card := by
  classical
  have he : (s.filter P).card = (s.filter (fun a => ¬P a)).card := by
    refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
    · intro x hx
      obtain ⟨hx, hpx⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨(hs _).2 hx, fun h => ((hP _ hx).1 h) hpx⟩
    · intro x _ y _ h
      exact e.injective h
    · intro y hy
      obtain ⟨hy, hpy⟩ := Finset.mem_filter.mp hy
      have hx : e.symm y ∈ s := (hs _).1 (by simpa using hy)
      refine ⟨e.symm y, Finset.mem_filter.mpr ⟨hx, ?_⟩, e.apply_symm_apply y⟩
      by_contra h
      exact hpy (by simpa using (hP _ hx).2 h)
  have hsum := Finset.card_filter_add_card_filter_not (s := s) P
  omega


def sign (p : ℕ) (x : ZMod p) : ℝ :=
  if x = 0 then 0 else if 2*x.val < p then 1 else -1

theorem correlation {p : ℕ} [NeZero p] (hp : p.Prime) (hpo : Odd p) :
    ∑ x : ZMod p, sign p x * sign p (x^3) = (p : ℝ) - 1 - 4 * cnt 3 p := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have hpodd : p % 2 = 1 := Nat.odd_iff.mp hpo
  let U : Finset (ZMod p) := Finset.univ.erase 0
  let V := U.filter (fun x => sign p x ≠ sign p (x^3))
  let W := V.filter (fun x => 2*x.val < p)
  have hU (x : ZMod p) : x ∈ U ↔ x ≠ 0 := by simp [U]
  have hV (x : ZMod p) : x ∈ V ↔ x ≠ 0 ∧ sign p x ≠ sign p (x^3) := by simp [V,hU]
  have hW (x : ZMod p) : x ∈ W ↔ x ≠ 0 ∧ p < 2*(x^3).val ∧ 2*x.val < p := by
    simp only [W, Finset.mem_filter, hV]
    by_cases hx : x=0
    · simp [hx]
    · have hc := pow_ne_zero 3 hx
      by_cases hl : 2*x.val<p <;> by_cases hh : 2*(x^3).val < p <;>
        norm_num [sign,hx,hc,hl,hh] <;> omega
  have hnegVal (x : ZMod p) (hx : x ≠ 0) : (-x).val = p-x.val := by
    let : NeZero x := ⟨hx⟩
    exact ZMod.val_neg_of_ne_zero _
  have hneg (x : ZMod p) : sign p (-x) = -(sign p x) := by
    by_cases hx : x=0
    · simp [hx,sign]
    · have hv := x.val_lt
      have hn := neg_ne_zero.mpr hx
      by_cases hl : 2*x.val < p
      · simp [sign,hx,hn,hnegVal _ hx,hl,show ¬2*(p-x.val)<p by omega]
      · simp [sign,hx,hn,hnegVal _ hx,hl,show 2*(p-x.val)<p by omega]
  have hwcard : 2*W.card = V.card := by
    apply twice_card_filter V (fun x => 2*x.val < p) (Equiv.neg _)
    · intro x
      change -x ∈ V ↔ x ∈ V
      rw [hV,hV,show (-x)^3 = -(x^3) by ring, hneg,hneg]
      simp
    · intro x hx
      change 2*(-x).val < p ↔ _
      rw [hnegVal _ ((hV _).1 hx).1]
      have := x.val_lt
      omega
  have hucard : U.card = p - 1 := by simp [U, ZMod.card]
  have hc : cnt 3 p = W.card := by
    unfold cnt
    have hvpow (k : ℕ) : ((k : ZMod p)^3).val = k^3%p := by
      rw [← Nat.cast_pow, ZMod.val_natCast]
    refine Finset.card_bij (fun k _ => (k : ZMod p)) ?_ ?_ ?_
    · intro k hk
      obtain ⟨hkr, hkpos, hlo, hhi⟩ := Finset.mem_filter.mp hk
      have hv := ZMod.val_natCast_of_lt (Finset.mem_range.mp hkr)
      exact (hW _).2 ⟨ZMod.val_pos.mp (by simpa only [hv] using hkpos),
        by simpa only [hvpow] using hhi, by simpa only [hv] using hlo⟩
    · intro a ha b hb hab
      have va := ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
      have vb := ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hb).1)
      simpa only [va,vb] using congrArg ZMod.val hab
    · intro x hx
      obtain ⟨hx0,hhi,hlo⟩ := (hW _).1 hx
      refine ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr x.val_lt, ZMod.val_pos.mpr hx0,
        hlo, ?_⟩, ZMod.natCast_zmod_val x⟩
      simpa only [← hvpow, ZMod.natCast_zmod_val] using hhi

  have hcost : ∀ x ∈ U, sign p x * sign p (x^3) =
      (1 : ℝ) - (if sign p x ≠ sign p (x^3) then 2 else 0) := by
    intro x hx
    have hn := (hU _).1 hx
    have hn3 := pow_ne_zero 3 hn
    by_cases h₁ : 2*x.val < p <;> by_cases h₂ : 2*(x^3).val < p <;>
      norm_num [sign,hn,hn3,h₁,h₂]
  have hcorr : (∑ x ∈ U, sign p x * sign p (x^3)) =
      (U.card : ℝ) - V.card * 2 := by
    calc
      _ = ∑ x ∈ U, (1 - if sign p x ≠ sign p (x^3) then 2 else 0 : ℝ) :=
        Finset.sum_congr rfl hcost
      _ = _ := by simp [Finset.sum_sub_distrib,Finset.sum_ite,V]
  have hremove := Finset.sum_erase_add Finset.univ (fun x : ZMod p => sign p x * sign p (x^3))
    (Finset.mem_univ (0 : ZMod p))
  have hsum : (∑ x : ZMod p, sign p x * sign p (x^3)) =
      ∑ x ∈ U, sign p x * sign p (x^3) := by simpa [U,sign] using hremove.symm
  rw [hsum,hcorr,← hwcard,hucard,← hc]
  have h1 : 1 ≤ p := hp.one_lt.le
  push_cast [Nat.cast_sub h1]
  ring
end PowerCorr320

end

section

open scoped BigOperators ComplexConjugate

namespace PowerCubic320

/-- Squaring a complete character sum turns it into a sum over all translated differences. -/
private theorem difference {p : ℕ} [Fact p.Prime] (ψ : AddChar (ZMod p) ℂ)
    (f : ZMod p → ZMod p) :
    ((‖∑ x, ψ (f x)‖ ^ 2 : ℝ) : ℂ) = ∑ h, ∑ y, ψ (f (h+y) - f y) := by
  classical
  have hh (z : ZMod p) : conj (ψ z) = ψ (-z) := by
    rw [← Complex.inv_eq_conj (ψ.norm_apply z), ψ.map_neg_eq_inv]
  calc
    _ = (∑ x, ψ (f x)) * conj (∑ x, ψ (f x)) := by
      simpa only [Complex.ofReal_pow] using (Complex.mul_conj' _).symm
    _ = ∑ y, ∑ x, ψ (f x - f y) := by
      rw [map_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      rw [hh, ← ψ.map_add_eq_mul, sub_eq_add_neg]
    _ = ∑ y, ∑ h, ψ (f (h+y)-f y) := by
      apply Finset.sum_congr rfl
      intro y _
      exact (Equiv.sum_comp (Equiv.addRight y) (fun z => ψ (f z - f y))).symm
    _ = _ := Finset.sum_comm

/-- A nondegenerate complete quadratic phase has magnitude exactly the square root of p. -/
theorem quadratic_norm {p : ℕ} [Fact p.Prime] (h2 : (2 : ZMod p) ≠ 0)
    (ψ : AddChar (ZMod p) ℂ) (hψ : ψ.IsPrimitive) (a b c : ZMod p) (ha : a ≠ 0) :
    ‖∑ x, ψ (a*x^2+b*x+c)‖ = Real.sqrt p := by
  classical
  let f := fun x : ZMod p => a*x^2+b*x+c
  have hc (h : ZMod p) :
      (∑ y, ψ (f (h+y)-f y)) = if h=0 then (p : ℂ) else 0 := by
    by_cases hh : h = 0
    · subst h
      simp [ZMod.card]
    · have hne : 2*a*h ≠ 0 := mul_ne_zero (mul_ne_zero h2 ha) hh
      calc
        _ = ∑ y : ZMod p, ψ (a*h^2+b*h) * ψ (y*(2*a*h)) := by
          apply Finset.sum_congr rfl
          intro y _
          rw [← ψ.map_add_eq_mul]
          congr 1
          dsimp [f]
          ring
        _ = ψ (a*h^2+b*h) * ∑ y : ZMod p, ψ (y*(2*a*h)) := (Finset.mul_sum ..).symm
        _ = _ := by rw [AddChar.sum_mulShift _ hψ]; simp [hne, hh]
  have q := difference ψ f
  simp_rw [hc] at q
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true] at q
  have hreal : ‖∑ x, ψ (f x)‖ ^ 2 = (p : ℝ) := by exact_mod_cast q
  rw [← hreal, Real.sqrt_sq (norm_nonneg _)]

/-- Elementary Weyl differencing bound for a cubic phase over a prime field. -/
theorem cubic_bound {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (ψ : AddChar (ZMod p) ℂ) (hψ : ψ.IsPrimitive) (a b : ZMod p) (ha : a ≠ 0) :
    ‖∑ x, ψ (a*x^3+b*x)‖^2 ≤ (p : ℝ) + ((p : ℝ)-1)*Real.sqrt p := by
  classical
  let f := fun x : ZMod p => a*x^3+b*x
  have h2 : (2 : ZMod p) ≠ 0 :=
    (ZMod.natCast_eq_zero_iff 2 p).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have h3 : (3 : ZMod p) ≠ 0 :=
    (ZMod.natCast_eq_zero_iff 3 p).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have hn (h : ZMod p) : ‖∑ y, ψ (f (h+y)-f y)‖ = if h=0 then (p : ℝ) else Real.sqrt p := by
    by_cases hh : h = 0
    · subst h
      simp [ZMod.card]
    · rw [if_neg hh]
      have he (y : ZMod p) : f (h+y)-f y = 3*a*h*y^2+(3*a*h^2)*y+(a*h^3+b*h) := by
        dsimp [f]
        ring
      simp_rw [he]
      exact quadratic_norm h2 ψ hψ _ _ _ (mul_ne_zero (mul_ne_zero h3 ha) hh)
  have hd := congrArg norm (difference ψ f)
  simp only [Complex.norm_real, Real.norm_eq_abs] at hd
  rw [abs_of_nonneg (sq_nonneg (‖∑ x, ψ (f x)‖ : ℝ))] at hd
  calc
    _ = ‖∑ h, ∑ y, ψ (f (h+y)-f y)‖ := hd
    _ ≤ ∑ h, ‖∑ y, ψ (f (h+y)-f y)‖ := norm_sum_le ..
    _ = (p : ℝ) + ((p : ℝ)-1)*Real.sqrt p := by
      simp_rw [hn]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod p))]
      simp [Finset.sum_ite_of_false, ZMod.card, Nat.cast_sub (by omega : 1 ≤ p), add_comm]

end PowerCubic320

end

section

namespace PowerTransfer320

/-- A finite character expansion supported away from zero transfers the complete cubic
bound to a correlation estimate with the square of its coefficient ℓ¹ norm. -/
theorem harmonic_bound {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (ψ : AddChar (ZMod p) ℂ) (hψ : ψ.IsPrimitive)
    {ι : Type*} (s : Finset ι) (k : ι → ZMod p) (c : ι → ℂ)
    (hk : ∀ j ∈ s, k j ≠ 0) (F : ZMod p → ℂ)
    (hF : ∀ x, F x = ∑ j ∈ s, c j * ψ (k j * x)) :
    ‖∑ x, F x * F (x^3)‖ ≤ (∑ j ∈ s, ‖c j‖)^2 *
      Real.sqrt ((p : ℝ) + ((p : ℝ)-1) * Real.sqrt p) := by
  classical
  let T (i j : ι) (x : ZMod p) := c i * c j * ψ (k j * x^3 + k i * x)
  let B := Real.sqrt ((p : ℝ) + ((p : ℝ)-1) * Real.sqrt p)
  have step (x : ZMod p) : F x * F (x^3) = ∑ i ∈ s, ∑ j ∈ s, T i j x := by
    rw [hF x, hF (x^3), Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    dsimp [T]
    rw [ψ.map_add_eq_mul]
    ring
  have summand (i j : ι) (hj : j ∈ s) : ‖∑ x, T i j x‖ ≤ ‖c i‖ * ‖c j‖ * B := by
    have ht := Real.le_sqrt_of_sq_le (PowerCubic320.cubic_bound hp ψ hψ (k j) (k i) (hk j hj))
    dsimp [T]
    rw [← Finset.mul_sum, norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left ht (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have swap : (∑ x, F x * F (x^3)) = ∑ i ∈ s, ∑ j ∈ s, ∑ x, T i j x := by
    simp_rw [step]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
  rw [swap]
  calc
    _ ≤ ∑ i ∈ s, ‖∑ j ∈ s, ∑ x, T i j x‖ := norm_sum_le ..
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, ‖∑ x, T i j x‖ := Finset.sum_le_sum fun _ _ => norm_sum_le ..
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, ‖c i‖ * ‖c j‖ * B :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => summand i j hj
    _ = _ := by simp only [← Finset.sum_mul, ← Finset.mul_sum, sq, B]

end PowerTransfer320

end

section

namespace PowerSmooth320

open Finset

noncomputable def smooth {G : Type*} [Fintype G] [AddCommGroup G] (K f : G → ℝ) (x : G) : ℝ :=
  ∑ t, K t * f (x - t)

theorem smooth_bounded {G : Type*} [Fintype G] [AddCommGroup G] (K f : G → ℝ)
    (hK : ∀ t, 0 ≤ K t) (hM : ∑ t, K t = 1) (hf : ∀ x, |f x| ≤ 1) (x : G) :
    |smooth K f x| ≤ 1 := by
  calc
    |smooth K f x| ≤ ∑ t, |K t * f (x-t)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ t, K t := Finset.sum_le_sum fun t _ => by
      rw [abs_mul, abs_of_nonneg (hK t)]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hf (x-t)) (hK t)
    _ = 1 := hM

private theorem error_le (x y : ℝ) (hx : x = 1 ∨ x = 0 ∨ x = -1) (hy : |y| ≤ 1) :
    |x-y| ≤ 1-x*y := by
  obtain ⟨ha,hb⟩ := abs_le.mp hy
  rcases hx with rfl | rfl | rfl
  · rw [abs_of_nonneg (by linarith : 0 ≤ 1-y)]
    simp
  · simpa using hy
  · rw [abs_of_nonpos (by linarith : -1-y ≤ 0)]
    linarith

theorem correlation_bound {G : Type*} [Fintype G] (f F : G → ℝ) (T : G ≃ G)
    (hf : ∀ x, f x = 1 ∨ f x = 0 ∨ f x = -1) (hF : ∀ x, |F x| ≤ 1) :
    ∑ x, f x * f (T x) ≤ ∑ x, F x * F (T x) +
      2 * ((Fintype.card G : ℝ) - ∑ x, f x * F x) := by
  have hf' (x : G) : |f x| ≤ 1 := by rcases hf x with h | h | h <;> simp [h]
  let E := fun x => 1 - f x * F x
  have localBound (x : G) : f x * f (T x) ≤ F x * F (T x) + (E x + E (T x)) := by
    have hab (a b : ℝ) (hb : |b| ≤ 1) : a*b ≤ |a| :=
      (le_abs_self _).trans (by rw [abs_mul]; simpa using mul_le_mul_of_nonneg_left hb (abs_nonneg a))
    have h1 := (hab (f x - F x) (f (T x)) (hf' (T x))).trans
      (error_le _ _ (hf x) (hF x))
    have h2 := (hab (f (T x) - F (T x)) (F x) (hF x)).trans
      (error_le _ _ (hf (T x)) (hF (T x)))
    dsimp [E]
    nlinarith
  have hsum := Finset.sum_le_sum (fun x (_ : x ∈ (univ : Finset G)) => localBound x)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Equiv.sum_comp T E] at hsum
  simpa [E, Finset.sum_sub_distrib, two_mul] using hsum

open scoped ComplexConjugate

noncomputable def coeff {G : Type*} [Fintype G] (f : G → ℝ) (χ : G → ℂ) : ℂ :=
  ∑ x, (f x : ℂ) * conj (χ x)

noncomputable def projection {ι G : Type*} [Fintype G] (S : Finset ι) (w : ι → ℝ)
    (f : G → ℝ) (χ : ι → G → ℂ) (x : G) : ℂ :=
  ∑ j ∈ S, (w j : ℂ) * coeff f (χ j) * χ j x

theorem projection_inner {ι G : Type*} [Fintype G] (S : Finset ι) (w : ι → ℝ)
    (f : G → ℝ) (χ : ι → G → ℂ) :
    ∑ x, f x * (projection S w f χ x).re =
      ∑ j ∈ S, w j * Complex.normSq (coeff f (χ j)) := by
  have hz : ∑ x, (f x : ℂ) * projection S w f χ x =
      ∑ j ∈ S, (w j : ℂ) * (Complex.normSq (coeff f (χ j)) : ℂ) := by
    simp only [projection, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    calc
      ∑ x, (f x : ℂ) * (↑(w j) * coeff f (χ j) * χ j x) =
          (w j : ℂ) * coeff f (χ j) * ∑ x, (f x : ℂ) * χ j x := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        ring
      _ = (w j : ℂ) * (Complex.normSq (coeff f (χ j)) : ℂ) := by
        have hc : conj (coeff f (χ j)) = ∑ x, (f x : ℂ) * χ j x := by simp [coeff]
        rw [← hc, mul_assoc, Complex.mul_conj]
  simpa using congrArg Complex.re hz

theorem kernel_expansion {ι : Type*} [Fintype ι] (v : ι → ℝ) (z : ι → ℂ) :
    ∑ ij : ι × ι, ((v ij.1 : ℂ) * v ij.2) * (z ij.1 * conj (z ij.2)) =
      (Complex.normSq (∑ i, (v i : ℂ) * z i) : ℂ) := by
  rw [← Complex.mul_conj]
  simp only [Fintype.sum_prod_type, map_sum, map_mul, Complex.conj_ofReal, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  congr! 2 with i _ j
  ring

theorem kernel_mass {ι G : Type*} [Fintype ι] [DecidableEq ι] [Fintype G] (v : ι → ℝ)
    (χ : ι → G → ℂ) (n : ℕ)
    (hχ : ∀ i j, ∑ t, χ i t * conj (χ j t) = if i = j then (n : ℂ) else 0) :
    ∑ t, Complex.normSq (∑ i, (v i : ℂ) * χ i t) = (n : ℝ) * ∑ i, v i ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← kernel_expansion]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hχ]
  simp [Fintype.sum_prod_type, mul_ite, pow_two, Finset.mul_sum, mul_comm,
    mul_assoc]

theorem projection_convolution {ι G : Type*} [Fintype G] [AddCommGroup G] (S : Finset ι)
    (w : ι → ℝ) (f : G → ℝ) (χ : ι → G → ℂ)
    (hdiff : ∀ j x t, conj (χ j t) * χ j x = χ j (x-t)) (x : G) :
    (projection S w f χ x).re =
      ∑ t, f t * (∑ j ∈ S, (w j : ℂ) * χ j (x-t)).re := by
  have he : projection S w f χ x = ∑ t, (f t : ℂ) * ∑ j ∈ S, (w j : ℂ) * χ j (x-t) := by
    unfold projection coeff
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    apply Finset.sum_congr rfl
    intro j _
    rw [← hdiff]
    ring
  simpa using congrArg Complex.re he

end PowerSmooth320

end

section

namespace PowerSmooth320

open Real

theorem small_angle (x : ℝ) (hx : 0 < x) (hsmall : x ≤ 1/1000) :
    999999/1000000 ≤ x * (cos x / sin x) ∧ x * (cos x / sin x) ≤ 1 ∧
      sin x / cos x ≤ 2*x := by
  have hpi : x < π / 2 := by linarith [pi_gt_three]
  have hs : 0 < sin x := sin_pos_of_pos_of_lt_pi hx (by linarith [pi_gt_three])
  have hc : 999999/1000000 ≤ cos x := by
    have t : x^2 ≤ (1/1000:ℝ)^2 := by gcongr
    linarith [one_sub_sq_div_two_le_cos (x := x)]
  have hcp : 0 < cos x := by linarith
  have hu := le_tan hx.le hpi
  rw [tan_eq_sin_div_cos, le_div_iff₀ hcp] at hu
  rw [← mul_div_assoc, le_div_iff₀ hs, div_le_iff₀ hs, div_le_iff₀ hcp]
  have hsin := sin_le hx.le
  refine ⟨?_, by simpa using hu, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hc hx.le]
  · nlinarith [mul_le_mul_of_nonneg_left hc hx.le]

theorem harmonic_coeff_bounds {p k : ℝ} (hp : 300000 ≤ p) (hk : 1 ≤ k) (hk' : k ≤ 26) :
    let x := π*k/(2*p)
    636/1000/k ≤ cos x/sin x/p ∧ cos x/sin x/p ≤ 637/1000/k ∧
      sin x/cos x/p ≤ 1/100000000 := by
  let x := π*k/(2*p)
  change 636/1000/k ≤ cos x/sin x/p ∧ cos x/sin x/p ≤ 637/1000/k ∧
      sin x/cos x/p ≤ 1/100000000
  have hp0 : 0 < p := by linarith
  have hk0 : 0 < k := by linarith
  have hx : 0 < x := by dsimp [x]; positivity
  have hpi1 : (3.14 : ℝ) < π := by linarith [pi_gt_d4]
  have hpi2 : π < (3.142 : ℝ) := by linarith [pi_lt_d4]
  have hx' : x ≤ 1/1000 := by
    dsimp [x]
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hpi2.le hk0.le]
  obtain ⟨h1,h2,h3⟩ := small_angle x hx hx'
  let c := cos x / sin x / p
  have he : x * (cos x / sin x) = (k*c) * (π/2) := by
    dsimp [x,c]
    ring
  rw [he] at h1 h2
  have hkc : 0 ≤ k*c := by
    by_contra! hneg
    have := mul_nonpos_of_nonpos_of_nonneg hneg.le (by positivity : 0 ≤ π/2)
    linarith
  change 636/1000/k ≤ c ∧ c ≤ 637/1000/k ∧ _
  rw [div_le_iff₀ hk0, le_div_iff₀ hk0, div_le_iff₀ hp0]
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hpi2.le hkc]
  · nlinarith [mul_le_mul_of_nonneg_left hpi1.le hkc]
  · linarith

end PowerSmooth320

end

section

namespace PowerSmooth320

open Finset Real
open scoped ComplexConjugate
open PowerCorr320

private theorem pair_sign {p : ℕ} [NeZero p] (hp : Odd p) (g : ZMod p → ℂ) :
    ∑ x, (PowerCorr320.sign p x : ℂ) * g x =
      ∑ i ∈ range (p/2), (g ((i+1 : ℕ) : ZMod p) - g (-((i+1 : ℕ) : ZMod p))) := by
  let H := p / 2
  let h := fun i : ℕ => (PowerCorr320.sign p (i : ZMod p) : ℂ) * g (i : ZMod p)
  have hov : p % 2 = 1 := Nat.odd_iff.mp hp
  have hdecomp : p = H + H + 1 := by dsimp [H]; omega
  have hs : ∑ x : ZMod p, (PowerCorr320.sign p x : ℂ) * g x = ∑ i ∈ range p, h i := by
    symm
    apply sum_bij (fun (i : ℕ) _ => (i : ZMod p)) (by simp)
    · intro i hi j hj hij
      simpa [ZMod.val_cast_of_lt (mem_range.mp hi), ZMod.val_cast_of_lt (mem_range.mp hj)]
        using congrArg ZMod.val hij
    · intro b _
      exact ⟨b.val, mem_range.mpr b.val_lt, ZMod.natCast_zmod_val b⟩
    · intros; rfl
  rw [hs]
  conv_lhs => arg 1; rw [hdecomp]
  rw [sum_range_succ', sum_range_add]
  have hz : h 0 = 0 := by simp [h, PowerCorr320.sign]
  rw [hz, add_zero]
  let B := fun i => h (H+i+1)
  change (∑ i ∈ range H, h (i+1)) + (∑ i ∈ range H, B i) = _
  rw [← sum_range_reflect B H, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  have hlo : i+1 < p := by omega
  have hhi : H+(H-1-i)+1 < p := by omega
  have he : H+(H-1-i)+1 + (i+1) = p := by omega
  have hzero (n : ℕ) (hn : 0 < n) (hl : n < p) : (n : ZMod p) ≠ 0 := by
    intro h
    have z := congrArg ZMod.val h
    simp [ZMod.val_cast_of_lt hl] at z
    omega
  have hv : ((H+(H-1-i)+1 : ℕ) : ZMod p) = -((i+1 : ℕ) : ZMod p) := by
    apply eq_neg_of_add_eq_zero_left
    rw [← Nat.cast_add, he, ZMod.natCast_self]
  have hsig (n : ℕ) (hn : 0 < n) (hl : n < p) :
      PowerCorr320.sign p (n : ZMod p) = if 2*n<p then 1 else -1 := by
    simp only [PowerCorr320.sign, if_neg (hzero n hn hl), ZMod.val_cast_of_lt hl]
  simp only [h, B, hsig (i+1) (by omega) hlo, hsig _ (by omega) hhi, if_pos (by omega : 2*(i+1)<p),
    if_neg (by omega : ¬2*(H+(H-1-i)+1)<p)]
  rw [hv]
  push_cast
  ring

private theorem sin_sum (H : ℕ) (t : ℝ) : 2 * sin t *
    (∑ i ∈ range H, sin ((2 * (i + 1 : ℕ) : ℝ) * t)) =
    cos t - cos ((2 * (H : ℝ) + 1) * t) := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast
    let a := 2*((H:ℝ)+1)*t
    have h1 : (2*(H:ℝ)+1)*t = a-t := by dsimp [a]; ring
    have h2 : (2*((H:ℝ)+1)+1)*t = a+t := by dsimp [a]; ring
    rw [h1, h2, cos_sub, cos_add]
    dsimp [a]
    ring

private theorem std_char_int {p : ℕ} [NeZero p] (j : ℤ) :
    (ZMod.stdAddChar (j : ZMod p)) =
      ((Real.cos (2*π*j/p) : ℝ) : ℂ) + (Real.sin (2*π*j/p) : ℂ) * Complex.I := by
  rw [ZMod.stdAddChar_coe, ← Complex.exp_ofReal_mul_I]
  congr 1
  push_cast
  ring

private theorem coeff_sines {p : ℕ} [NeZero p] (hp : Odd p) (k : ℕ) :
    coeff (PowerCorr320.sign p) (fun x => ZMod.stdAddChar ((k : ZMod p)*x)) =
    -Complex.I * (2 : ℂ) * ((∑ i ∈ range (p/2),
      sin ((2 * (i+1 : ℕ) : ℝ) * (π*k/p)) : ℝ) : ℂ) := by
  unfold coeff
  rw [pair_sign hp, Complex.ofReal_sum, Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  have e1 : (k : ZMod p) * ((i+1 : ℕ) : ZMod p) = (((k : ℤ) * (i+1 : ℕ) : ℤ) : ZMod p) := by
    push_cast; ring
  have e2 : (k : ZMod p) * -((i+1 : ℕ) : ZMod p) = ((-((k : ℤ) * (i+1 : ℕ)) : ℤ) : ZMod p) := by
    push_cast; ring
  simp only [e1,e2,std_char_int]
  simp only [Int.cast_mul, Int.cast_neg, Int.cast_add, Int.cast_one, Int.cast_natCast, Nat.cast_add, Nat.cast_one]
  have he : 2*π*((k:ℝ)*((i:ℝ)+1))/p = (2*((i:ℝ)+1))*(π*k/p) := by ring
  have hn : 2*π*(-((k:ℝ)*((i:ℝ)+1)))/p = -((2*((i:ℝ)+1))*(π*k/p)) := by ring
  simp only [he, hn, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, map_neg, map_add, map_mul,
    Complex.conj_ofReal, Complex.conj_I]
  ring

private theorem half_sum_value {p : ℕ} [NeZero p] (hp : Odd p) (k : ℕ) (hk : 0 < k) (hk' : k < p) :
    let z := π*(k:ℝ)/(2*p)
    2 * (∑ i ∈ range (p/2), sin ((2 * (i+1 : ℕ) : ℝ) * (π*k/p))) =
      if Odd k then cos z/sin z else -(sin z/cos z) := by
  let z := π*(k:ℝ)/(2*p)
  change _ = if Odd k then cos z / sin z else -(sin z / cos z)
  have hp0 : (0:ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have hk₀ : (0:ℝ) < k := by exact_mod_cast hk
  have hkp : (k:ℝ) < p := by exact_mod_cast hk'
  have hz0 : 0 < z := by dsimp [z]; positivity
  have hzp : z < π/2 := by
    dsimp [z]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [mul_lt_mul_of_pos_left hkp pi_pos]
  have cs := cos_pos_of_mem_Ioo (show z ∈ Set.Ioo (-(π/2)) (π/2) from ⟨by linarith [pi_pos],hzp⟩)
  have sn := sin_pos_of_pos_of_lt_pi hz0 (by linarith [pi_pos])
  have htwo : (π*(k:ℝ)/p) = 2*z := by dsimp [z]; ring
  have h0 := Nat.odd_iff.mp hp
  have hh : 2*(p/2)+1 = p := by omega
  have hh' : 2*((p/2:ℕ):ℝ)+1 = p := by exact_mod_cast hh
  have he := sin_sum (p/2) (π*k/p)
  rw [hh', show (p:ℝ) * (π*k/p) = (k:ℝ)*π by field_simp,
    cos_nat_mul_pi] at he
  rw [htwo, sin_two_mul, cos_two_mul] at he
  rw [htwo]
  split_ifs with ho
  · rw [ho.neg_one_pow] at he
    rw [eq_div_iff sn.ne']
    apply mul_right_cancel₀ cs.ne'
    nlinarith
  · have hev : Even k := Nat.not_odd_iff_even.mp ho
    rw [hev.neg_one_pow] at he
    rw [← neg_div, eq_div_iff cs.ne']
    apply mul_right_cancel₀ sn.ne'
    nlinarith [sin_sq_add_cos_sq z]

theorem half_fourier_norm {p : ℕ} [NeZero p] (hp : Odd p) (k : ℕ) (hk : 0 < k) (hk' : k < p) :
    let z := π*(k:ℝ)/(2*p)
    ‖coeff (PowerCorr320.sign p) (fun x => ZMod.stdAddChar ((k : ZMod p)*x))‖ =
      if Odd k then cos z/sin z else sin z/cos z := by
  let z := π*(k:ℝ)/(2*p)
  change _ = if Odd k then cos z/sin z else sin z/cos z
  have hk₀ : (0:ℝ) < k := by exact_mod_cast hk
  have hp0 : (0:ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have hz0 : 0 < z := by dsimp [z]; positivity
  have hzp : z < π/2 := by
    dsimp [z]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [mul_lt_mul_of_pos_left (by exact_mod_cast hk' : (k:ℝ)<p) pi_pos]
  have cs := cos_pos_of_mem_Ioo (show z ∈ Set.Ioo (-(π/2)) (π/2) from ⟨by linarith [pi_pos],hzp⟩)
  have sn := sin_pos_of_pos_of_lt_pi hz0 (by linarith [pi_pos])
  have he := half_sum_value hp k hk hk'
  change _ = if Odd k then cos z/sin z else -(sin z/cos z) at he
  rw [coeff_sines hp, mul_assoc]
  have hc (s : ℝ) : (2:ℂ) * (s:ℂ) = ((2*s:ℝ):ℂ) := by push_cast; rfl
  rw [hc, he, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  split_ifs <;> simp [abs_of_pos (div_pos cs sn), abs_of_pos (div_pos sn cs)]

theorem half_fourier_bounds {p : ℕ} [NeZero p] (hp : Odd p) (hp' : 300000 ≤ p)
    (k : ℕ) (hk : 0 < k) (hk' : k ≤ 26) :
    let c := ‖coeff (PowerCorr320.sign p) (fun x => ZMod.stdAddChar ((k : ZMod p)*x))‖/(p:ℝ)
    if Odd k then 636/1000/k ≤ c ∧ c ≤ 637/1000/k else c ≤ 1/100000000 := by
  obtain ⟨h1,h2,h3⟩ := harmonic_coeff_bounds (p := (p:ℝ)) (k := (k:ℝ))
    (by exact_mod_cast hp') (by exact_mod_cast hk) (by exact_mod_cast hk')
  simp only
  rw [half_fourier_norm hp k hk (by omega)]
  split_ifs with h
  · exact ⟨h1,h2⟩
  · exact h3

theorem zero_freq {p : ℕ} [NeZero p] (hp : Odd p) :
    coeff (PowerCorr320.sign p) (fun x => ZMod.stdAddChar ((0 : ZMod p)*x)) = 0 := by
  unfold coeff
  rw [pair_sign hp]
  simp

theorem std_char_neg {p : ℕ} [NeZero p] (x : ZMod p) :
    ZMod.stdAddChar (-x) = conj (ZMod.stdAddChar x) := by
  simp only [ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv]
  exact Circle.coe_inv_eq_conj _

theorem neg_freq {p : ℕ} [NeZero p] (k : ZMod p) (f : ZMod p → ℝ) :
    coeff f (fun x => ZMod.stdAddChar ((-k)*x)) =
      conj (coeff f (fun x => ZMod.stdAddChar (k*x))) := by
  simp [coeff, neg_mul, std_char_neg]

theorem norm_neg_freq {p : ℕ} [NeZero p] (k : ZMod p) (f : ZMod p → ℝ) :
    ‖coeff f (fun x => ZMod.stdAddChar ((-k)*x))‖ =
      ‖coeff f (fun x => ZMod.stdAddChar (k*x))‖ := by
  rw [neg_freq, Complex.norm_conj]

end PowerSmooth320

end

section

namespace PowerJackson320

abbrev Pair := Fin 27 × Fin 27

def tent (i : Fin 27) : ℕ := 14 - Int.natAbs ((i.val : ℤ) - 13)

def diff (p : ℕ) (a : Pair) : ZMod p := ((a.1.val : ℕ) : ZMod p) - a.2.val

noncomputable def wt (a : Pair) : ℝ := (tent a.1 : ℝ) * (tent a.2 : ℝ) / 1834

noncomputable def amp (p : ℕ) [NeZero p] (a : Pair) : ℝ :=
  ‖PowerSmooth320.coeff (PowerCorr320.sign p) (fun x => ZMod.stdAddChar (diff p a*x))‖ / p

private def natDiff (a : Pair) : ℕ :=
  if a.2.val ≤ a.1.val then a.1.val - a.2.val else a.2.val - a.1.val

private def upperQ (k : ℕ) : ℚ :=
  if k = 0 then 0 else if Odd k then 637/1000/k else 1/100000000
private def lowerQ (k : ℕ) : ℚ :=
  if Odd k then 636/1000/k else 0
private def ratWt (a : Pair) : ℚ := (tent a.1 : ℚ) * (tent a.2 : ℚ) / 1834

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1500000 in
private theorem numeric :
    (∑ a : Pair, ratWt a * upperQ (natDiff a)) ≤ 2203/1000 ∧
    9376/10000 ≤ ∑ a : Pair, ratWt a * (lowerQ (natDiff a))^2 := by decide +kernel

private theorem cast_wt (a : Pair) : (ratWt a : ℝ) = wt a := by
  simp [ratWt, wt]

private theorem amp_bounds {p : ℕ} [NeZero p] (hp : Odd p) (hp' : 300000 ≤ p) (a : Pair) :
    ((lowerQ (natDiff a) : ℚ) : ℝ) ≤ amp p a ∧ amp p a ≤ ((upperQ (natDiff a) : ℚ) : ℝ) := by
  let k := natDiff a
  have hk : k ≤ 26 := by
    have := a.1.isLt
    have := a.2.isLt
    dsimp [k, natDiff]
    split <;> omega
  have hd : diff p a = (k : ZMod p) ∨ diff p a = -(k : ZMod p) := by
    dsimp [k, diff, natDiff]
    split_ifs with ha
    · left; rw [Nat.cast_sub ha]
    · right
      rw [Nat.cast_sub (by omega)]
      abel
  have he : amp p a =
      ‖PowerSmooth320.coeff (PowerCorr320.sign p) (fun x => ZMod.stdAddChar ((k:ZMod p)*x))‖ / p := by
    rcases hd with h | h
    · rw [amp, h]
    · rw [amp, h, PowerSmooth320.norm_neg_freq]
  change ((lowerQ k : ℚ) : ℝ) ≤ amp p a ∧ amp p a ≤ ((upperQ k : ℚ) : ℝ)
  rw [he]
  by_cases hk0 : k = 0
  · rw [hk0, Nat.cast_zero, PowerSmooth320.zero_freq hp]
    simp [lowerQ, upperQ]
  · have h := PowerSmooth320.half_fourier_bounds hp hp' k (by omega) hk
    by_cases ho : Odd k
    · simpa [lowerQ, upperQ, hk0, ho] using h
    · constructor
      · simp only [lowerQ, if_neg ho, Rat.cast_zero]
        positivity
      · simpa [upperQ, hk0, ho] using h

theorem amp_sum_bounds {p : ℕ} [NeZero p] (hp : Odd p) (hp' : 300000 ≤ p) :
    (∑ a : Pair, wt a * amp p a) ≤ 2203/1000 ∧
    9376/10000 ≤ ∑ a : Pair, wt a * (amp p a)^2 := by
  have ub : (∑ a : Pair, (ratWt a : ℝ) * (upperQ (natDiff a) : ℝ)) ≤ (2203:ℝ)/1000 := by
    have hh := (Rat.cast_le (K := ℝ)).mpr numeric.1
    push_cast at hh
    exact hh
  have lb : (9376:ℝ)/10000 ≤ (∑ a : Pair, (ratWt a : ℝ) * (lowerQ (natDiff a) : ℝ)^2) := by
    have hh := (Rat.cast_le (K := ℝ)).mpr numeric.2
    push_cast at hh
    exact hh
  simp only [cast_wt] at ub lb
  constructor
  · refine le_trans ?_ ub
    refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (amp_bounds hp hp' a).2 ?_
    unfold wt
    positivity
  · apply le_trans lb
    apply Finset.sum_le_sum
    intro a _
    apply mul_le_mul_of_nonneg_left _ (by unfold wt; positivity)
    have hl : (0:ℝ) ≤ (lowerQ (natDiff a) : ℝ) := by
      unfold lowerQ
      split <;> push_cast <;> positivity
    exact pow_le_pow_left₀ hl (amp_bounds hp hp' a).1 2
end PowerJackson320

end

section

namespace PowerJackson320

noncomputable def freq (p : ℕ) [NeZero p] (a : Pair) (x : ZMod p) : ℂ :=
  ZMod.stdAddChar (diff p a * x)

noncomputable def proj (p : ℕ) [NeZero p] (x : ZMod p) : ℂ :=
  PowerSmooth320.projection Finset.univ (fun a : Pair => wt a / (p : ℝ)) (PowerCorr320.sign p) (freq p) x

noncomputable def realProj (p : ℕ) [NeZero p] (x : ZMod p) : ℝ := (proj p x).re

end PowerJackson320

end

section

open scoped BigOperators ComplexConjugate
namespace PowerJackson320

private noncomputable def ch (p : ℕ) [NeZero p] (i : Fin 27) (x : ZMod p) : ℂ :=
  ZMod.stdAddChar ((i.val : ZMod p)*x)

private noncomputable def K (p : ℕ) [NeZero p] (x : ZMod p) : ℝ :=
  Complex.normSq (∑ i : Fin 27, (tent i : ℂ)*ch p i x) / (1834*(p:ℝ))

private lemma conj_std {p : ℕ} [NeZero p] (z : ZMod p) :
    conj (ZMod.stdAddChar z) = ZMod.stdAddChar (-z) := by
  exact (Complex.inv_eq_conj (ZMod.stdAddChar.norm_apply z)).symm.trans (AddChar.map_neg_eq_inv (ZMod.stdAddChar (N := p)) z).symm

private lemma ch_mul {p : ℕ} [NeZero p] (i j : Fin 27) (x : ZMod p) :
    ch p i x * conj (ch p j x) = freq p (i,j) x := by
  unfold ch freq diff
  rw [conj_std, ← ZMod.stdAddChar.map_add_eq_mul]
  congr 1
  ring

private lemma kfreq {p : ℕ} [NeZero p] (x : ZMod p) :
    ∑ a : Pair, ((wt a / (p:ℝ) : ℝ) : ℂ) * freq p a x = (K p x : ℂ) := by
  have he := PowerSmooth320.kernel_expansion (fun i : Fin 27 => (tent i : ℝ)) (fun i => ch p i x)
  simp only [Complex.ofReal_natCast, ch_mul] at he
  unfold K
  push_cast
  rw [← he, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a _
  unfold wt
  push_cast
  ring

private lemma k_mass {p : ℕ} [NeZero p] (hp : 27≤p) : ∑ x, K p x = 1 := by
  have hortho (i j : Fin 27) : ∑ x : ZMod p, ch p i x * conj (ch p j x) =
      if i=j then (p:ℂ) else 0 := by
    simp_rw [ch_mul]
    unfold freq diff
    have hh : ((i.val:ZMod p)-(j.val:ZMod p)=0) ↔ i=j := by
      rw [sub_eq_zero, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (i.isLt.trans_le hp),
        Nat.mod_eq_of_lt (j.isLt.trans_le hp), Fin.ext_iff]
    simp_rw [mul_comm ((i.val:ZMod p)-(j.val:ZMod p))]
    rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p)]
    simp [hh, ZMod.card]
  have h := PowerSmooth320.kernel_mass (fun i : Fin 27 => (tent i : ℝ)) (ch p) p hortho
  have hs : (∑ i : Fin 27, (tent i)^2) = 1834 := by decide
  have hsr : (∑ i : Fin 27, (tent i : ℝ)^2) = 1834 := by exact_mod_cast hs
  simp only [Complex.ofReal_natCast, hsr] at h
  unfold K
  rw [← Finset.sum_div, h]
  have hpn : (p:ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne p)
  field_simp

private lemma proj_sum {p : ℕ} [NeZero p] (x : ZMod p) :
    proj p x = ∑ t, (PowerCorr320.sign p t : ℂ) * (K p (x-t) : ℂ) := by
  unfold proj PowerSmooth320.projection PowerSmooth320.coeff
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [← kfreq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  have he : conj (freq p a t) * freq p a x = freq p a (x-t) := by
    unfold freq
    rw [conj_std, ← ZMod.stdAddChar.map_add_eq_mul]
    congr 1
    ring
  rw [← he]
  ring

theorem proj_isReal {p : ℕ} [NeZero p] (x : ZMod p) : (proj p x).im = 0 := by
  rw [proj_sum]
  simp

theorem realProj_abs {p : ℕ} [NeZero p] (hp : 27≤p) (x : ZMod p) : |realProj p x| ≤ 1 := by
  have hsign (t : ZMod p) : |PowerCorr320.sign p t| ≤ 1 := by
    by_cases ha : t=0 <;> by_cases hb : 2*t.val<p <;> simp [PowerCorr320.sign,ha,hb]
  have hK (y : ZMod p) : 0 ≤ K p y := by unfold K; exact div_nonneg (Complex.normSq_nonneg _) (by positivity)
  have mass : ∑ t, K p (x-t) = 1 := by
    simpa only [Equiv.subLeft_apply] using (Equiv.sum_comp (Equiv.subLeft x) (K p)).trans (k_mass hp)
  rw [realProj, proj_sum]
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  calc
    _ ≤ ∑ t : ZMod p, |PowerCorr320.sign p t * K p (x-t)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ t : ZMod p, K p (x-t) := Finset.sum_le_sum fun t _ => by
      rw [abs_mul, abs_of_nonneg (hK _)]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hsign t) (hK (x-t))
    _ = 1 := mass

end PowerJackson320

end

section

namespace PowerCutoff320
open PowerCorr320 OMA.S_oeis_a320044

theorem sqrt_bound {x : ℝ} (hx : 300000 ≤ x) :
    Real.sqrt (x+(x-1)*Real.sqrt x) ≤ (429/10000)*x := by
  have hx0 : 0 ≤ x := by linarith
  have hs := Real.sqrt_nonneg x
  have hs2 := Real.sq_sqrt hx0
  have ht : (547 : ℝ) ≤ Real.sqrt x := by nlinarith
  have ht' : 547*Real.sqrt x ≤ x := by nlinarith [mul_nonneg hs (sub_nonneg.mpr ht)]
  have hb : 547*x*Real.sqrt x ≤ x^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left ht' hx0]
  have hb' : 300000*x ≤ x^2 := by nlinarith only [mul_le_mul_of_nonneg_left hx hx0]
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · nlinarith only [hb, hb', hs, sq_nonneg x]

theorem from_correlation {p : ℕ} [NeZero p] (hp : p.Prime) (hp6 : p % 6 = 5)
    (hlarge : 300000 ≤ p)
    (hcorr : ∑ x : ZMod p, sign p x * sign p (x^3) ≤
      (2203/1000:ℝ)^2 * Real.sqrt ((p:ℝ)+((p:ℝ)-1)*Real.sqrt p) +
        2*((p:ℝ)-(9376/10000:ℝ)*p)) :
    (p+1)/6 ≤ cnt 3 p := by
  have hodd : Odd p := Nat.odd_iff.mpr (by omega)
  rw [correlation hp hodd] at hcorr
  have hpre : (300000:ℝ) ≤ (p:ℝ) := by exact_mod_cast hlarge
  have hs := mul_le_mul_of_nonneg_left (sqrt_bound hpre) (by positivity : 0 ≤ (2203/1000:ℝ)^2)
  have hg : (p:ℝ)+1 ≤ 6*(cnt 3 p : ℝ) := by linarith
  have hnat : p+1 ≤ 6*cnt 3 p := by exact_mod_cast hg
  omega
end PowerCutoff320

end

section

open scoped BigOperators
namespace PowerBridge320
open PowerCorr320 OMA.S_oeis_a320044

lemma cubic_injective {p : ℕ} [Fact p.Prime] (hp6 : p%6=5) :
    Function.Injective (fun x : ZMod p => x^3) := by
  have hc : Nat.Coprime 3 (p-1) := Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)
  have hc' : (Nat.card (ZMod p)ˣ).Coprime 3 := by
    simpa only [Nat.card_eq_fintype_card, ZMod.card_units] using hc.symm
  intro x y h
  by_cases hx : x=0
  · subst x
    exact (pow_eq_zero_iff (by decide : 3≠0)).mp (by simpa using h.symm) |>.symm
  by_cases hy : y=0
  · subst y
    exact (pow_eq_zero_iff (by decide : 3≠0)).mp (by simpa using h)
  let a := Units.mk0 x hx
  let b := Units.mk0 y hy
  have he : a^3=b^3 := Units.ext (by simpa [a,b] using h)
  exact congrArg Units.val (hc'.pow_left_bijective.injective he)

theorem from_projection {p : ℕ} [Fact p.Prime] (hp6 : p%6=5) (hlarge : 300000 ≤ p)
    (F : ZMod p → ℝ) (hF : ∀ x, |F x| ≤ 1)
    (henergy : 9376/10000*(p:ℝ) ≤ ∑ x, sign p x*F x)
    (hchar : ∑ x, F x * F (x^3) ≤ (2203/1000:ℝ)^2 *
      Real.sqrt ((p:ℝ)+((p:ℝ)-1)*Real.sqrt p)) :
    (p+1)/6 ≤ cnt 3 p := by
  let T := Equiv.ofBijective (fun x : ZMod p => x^3)
    (Finite.injective_iff_bijective.mp (cubic_injective hp6))
  have hsign (x : ZMod p) : sign p x = 1 ∨ sign p x = 0 ∨ sign p x = -1 := by
    unfold sign
    by_cases hz : x=0 <;> by_cases hl : 2*x.val<p <;> simp [hz,hl]
  have hc := PowerSmooth320.correlation_bound (sign p) F T hsign hF
  simp only [ZMod.card, T, Equiv.ofBijective_apply] at hc
  apply PowerCutoff320.from_correlation Fact.out hp6 hlarge
  linarith

end PowerBridge320

end

section

namespace PowerJackson320

open Finset

theorem projection_energy {p : ℕ} [NeZero p] (hp : Odd p) (hlarge : 300000 ≤ p) :
    9376/10000*(p : ℝ) ≤ ∑ x, PowerCorr320.sign p x * realProj p x := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have hh := mul_le_mul_of_nonneg_right (amp_sum_bounds hp hlarge).2 (Nat.cast_nonneg (α := ℝ) p)
  rw [Finset.sum_mul] at hh
  apply hh.trans_eq
  unfold realProj proj
  rw [PowerSmooth320.projection_inner]
  apply Finset.sum_congr rfl
  intro a _
  unfold amp freq
  rw [Complex.normSq_eq_norm_sq]
  field_simp

theorem projection_harmonic {p : ℕ} [Fact p.Prime] (hodd : Odd p) (hlarge : 300000 ≤ p)
    (hreal : ∀ x, (proj p x).im = 0) :
    ∑ x, realProj p x * realProj p (x^3) ≤ (2203/1000:ℝ)^2 *
      Real.sqrt ((p:ℝ)+((p:ℝ)-1)*Real.sqrt p) := by
  let S := (univ : Finset Pair).filter (fun a => diff p a ≠ 0)
  let c := fun a : Pair => ((wt a / (p:ℝ) : ℝ) : ℂ) *
    PowerSmooth320.coeff (PowerCorr320.sign p) (freq p a)
  have hS (a : Pair) : a ∈ S ↔ diff p a ≠ 0 := by simp [S]
  have hF (x : ZMod p) : proj p x = ∑ a ∈ S, c a * ZMod.stdAddChar (diff p a * x) := by
    symm
    apply Finset.sum_subset (Finset.subset_univ S)
    intro a _ hn
    have hd : diff p a = 0 := by simpa [hS] using hn
    change (((wt a/(p:ℝ) : ℝ):ℂ) *
      PowerSmooth320.coeff (PowerCorr320.sign p) (fun t => ZMod.stdAddChar (diff p a * t))) *
        ZMod.stdAddChar (diff p a * x) = 0
    rw [hd, PowerSmooth320.zero_freq hodd]
    ring
  have hc : (∑ a ∈ S, ‖c a‖) ≤ 2203/1000 := by
    calc
      (∑ a ∈ S, ‖c a‖) ≤ ∑ a : Pair, ‖c a‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun a _ _ => norm_nonneg _)
      _ = ∑ a : Pair, wt a * amp p a := by
        apply Finset.sum_congr rfl
        intro a _
        dsimp only [c, freq, amp]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
        · unfold freq
          ring
        · dsimp [wt]; positivity
      _ ≤ _ := (amp_sum_bounds hodd hlarge).1
  have hb := PowerTransfer320.harmonic_bound (by omega : 5 ≤ p)
    ZMod.stdAddChar (ZMod.isPrimitive_stdAddChar p) S (diff p) c
    (fun a ha => (hS a).mp ha) (proj p) hF
  have he : ∑ x, realProj p x * realProj p (x^3) = (∑ x, proj p x * proj p (x^3)).re := by
    simp [Complex.mul_re, realProj, hreal]
  rw [he]
  refine (Complex.re_le_norm _).trans (hb.trans ?_)
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) hc 2) (Real.sqrt_nonneg _)

end PowerJackson320

end

section

namespace CubicPacked320

/-- Each digit occupies 144 binary positions. The quotient uses 80 fractional bits. -/
def lane : ℕ := 2^144
def scale : ℕ := 2^80
def flag : ℕ := 2^64

def top (m : ℕ) : ℕ := 1 <<< (144*m)
def ones (m : ℕ) : ℕ := (top m - 1)/(lane-1)
def linear (m : ℕ) : ℕ := (m*top m - ones m)/(lane-1)
def squares (m : ℕ) : ℕ := (m^2*top m - (2*linear m - ones m))/(lane-1)
def cubes (m : ℕ) : ℕ := (m^3*top m - (3*squares m - 3*linear m + ones m))/(lane-1)

def packedCount (p : ℕ) : ℕ :=
  let m := p/2
  let reciprocal := (scale+p-1)/p
  let quotients := ((cubes m*reciprocal) >>> 80) &&& (ones m*(flag-1))
  let residues := cubes m - p*quotients
  let flags := (2*residues + ones m*(flag-p-1)) &&& (ones m*flag)
  (flags >>> 64) % (lane-1)

end CubicPacked320

end

section

namespace CubicPacked320

private def mom (k m : ℕ) : ℕ := ∑ j ∈ Finset.range m, (j+1)^k * lane^j

private theorem mom_succ (k m : ℕ) : mom k (m+1) = mom k m + (m+1)^k*lane^m := by
  simp [mom, Finset.sum_range_succ]

private theorem top_eq_pow (m : ℕ) : top m = lane^m := by
  simp [top, lane, Nat.shiftLeft_eq, pow_mul]

private theorem moment_id (m : ℕ) :
    (mom 0 m : ℤ)*((lane : ℤ)-1)+1 = (lane : ℤ)^m ∧
    (mom 1 m : ℤ)*((lane : ℤ)-1)+(mom 0 m : ℤ) = m*(lane : ℤ)^m ∧
    (mom 2 m : ℤ)*((lane : ℤ)-1)+2*(mom 1 m : ℤ) =
      (m : ℤ)^2*(lane : ℤ)^m+(mom 0 m : ℤ) ∧
    (mom 3 m : ℤ)*((lane : ℤ)-1)+3*(mom 2 m : ℤ)+(mom 0 m : ℤ) =
      (m : ℤ)^3*(lane : ℤ)^m+3*(mom 1 m : ℤ) := by
  induction m with
  | zero => simp [mom]
  | succ m ih =>
    obtain ⟨h0,h1,h2,h3⟩ := ih
    simp only [mom_succ, pow_succ (lane : ℤ), Nat.cast_add, Nat.cast_one, Nat.cast_pow,
      Nat.cast_mul]
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination h0
    · linear_combination h1
    · linear_combination h2
    · linear_combination h3

private theorem decode_moments (m : ℕ) :
    ones m = mom 0 m ∧ linear m = mom 1 m ∧ squares m = mom 2 m ∧ cubes m = mom 3 m := by
  have hB : 1 < lane := by decide +kernel
  have hD : 0 < lane-1 := by omega
  obtain ⟨h0,h1,h2,h3⟩ := moment_id m
  have hc : ((lane-1 : ℕ) : ℤ) = (lane : ℤ)-1 := by omega
  rw [← hc] at h0 h1 h2 h3
  have e0 : mom 0 m * (lane-1)+1 = lane^m := by exact_mod_cast h0
  have e1 : mom 1 m * (lane-1)+mom 0 m = m*lane^m := by exact_mod_cast h1
  have e2 : mom 2 m * (lane-1)+2*mom 1 m = m^2*lane^m+mom 0 m := by exact_mod_cast h2
  have e3 : mom 3 m * (lane-1)+3*mom 2 m+mom 0 m = m^3*lane^m+3*mom 1 m := by exact_mod_cast h3
  have h01 : mom 0 m ≤ mom 1 m := by
    unfold mom
    apply Finset.sum_le_sum
    intro j _
    gcongr <;> omega
  have h12 : mom 1 m ≤ mom 2 m := by
    unfold mom
    apply Finset.sum_le_sum
    intro j _
    gcongr
    simp
    nlinarith
  have e0' : ones m = mom 0 m := by
    rw [ones, top_eq_pow, ← e0, Nat.add_sub_cancel, Nat.mul_div_cancel _ hD]
  have e1' : linear m = mom 1 m := by
    rw [linear, e0', top_eq_pow, ← e1, Nat.add_sub_cancel, Nat.mul_div_cancel _ hD]
  have e2' : squares m = mom 2 m := by
    rw [squares, e1', e0', top_eq_pow, show m^2*lane^m-(2*mom 1 m-mom 0 m) = mom 2 m*(lane-1) by omega,
      Nat.mul_div_cancel _ hD]
  have e3' : cubes m = mom 3 m := by
    rw [cubes, e2', e1', e0', top_eq_pow, show m^3*lane^m-(3*mom 2 m-3*mom 1 m+mom 0 m) = mom 3 m*(lane-1) by omega,
      Nat.mul_div_cancel _ hD]
  exact ⟨e0', e1', e2', e3'⟩

theorem ones_spec (m : ℕ) : ones m = ∑ j ∈ Finset.range m, lane^j := by
  simpa [mom] using (decode_moments m).1

theorem cubes_spec (m : ℕ) : cubes m = ∑ j ∈ Finset.range m, (j+1)^3 * lane^j :=
  (decode_moments m).2.2.2

end CubicPacked320

end

section

open scoped BigOperators
namespace CubicLanes320
open CubicPacked320

def pack (m : ℕ) (f : ℕ → ℕ) : ℕ := ∑ j ∈ Finset.range m, f j * lane^j

lemma pack_cons (m : ℕ) (f : ℕ → ℕ) :
    pack (m+1) f = pack m (fun j => f (j+1)) * lane + f 0 := by
  simp only [pack, Finset.sum_range_succ', pow_zero, mul_one, Finset.sum_mul,
    pow_succ, mul_assoc]

lemma pack_add (m : ℕ) (f g : ℕ → ℕ) :
    pack m (fun i => f i + g i) = pack m f + pack m g := by
  simp [pack, add_mul, Finset.sum_add_distrib]

lemma pack_mul (m : ℕ) (f : ℕ → ℕ) (k : ℕ) :
    pack m (fun i => f i * k) = pack m f * k := by
  simp [pack, Finset.sum_mul, mul_right_comm]

lemma pack_congr {m : ℕ} {f g : ℕ → ℕ} (h : ∀ i < m, f i = g i) : pack m f = pack m g := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (Finset.mem_range.mp hi)]

lemma and_blocks {t a b : ℕ} (x y : ℕ) (ha : a < 2^t) (hb : b < 2^t) :
    (x*2^t+a) &&& (y*2^t+b) = (x&&&y)*2^t+(a&&&b) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.mul_comm x, Nat.mul_comm y, Nat.mul_comm (x&&&y),
    Nat.testBit_two_pow_mul_add _ ha, Nat.testBit_two_pow_mul_add _ hb,
    Nat.testBit_two_pow_mul_add _ (Nat.and_lt_two_pow _ hb)]
  by_cases h : j < t <;> simp [h, Nat.testBit_and]

lemma pack_and {m : ℕ} {f g : ℕ → ℕ} (hf : ∀ i < m, f i < lane)
    (hg : ∀ i < m, g i < lane) :
    pack m f &&& pack m g = pack m (fun i => f i &&& g i) := by
  induction m generalizing f g with
  | zero => simp [pack]
  | succ m ih =>
    rw [pack_cons, pack_cons, pack_cons]
    unfold lane
    rw [and_blocks _ _ (hf 0 (by omega)) (hg 0 (by omega))]
    rw [ih (fun i hi => hf (i+1) (by omega)) (fun i hi => hg (i+1) (by omega))]

lemma limb_high {z : ℕ} (hz : z < lane) :
    z &&& ((flag-1)*scale) = (z/scale)*scale := by
  have hzq : z / scale < flag := (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [flag,scale,lane] using hz)
  have hsplit : z = (z/scale)*scale + z%scale := by simpa [Nat.mul_comm] using (Nat.div_add_mod z scale).symm
  conv_lhs => rw [hsplit, ← Nat.add_zero ((flag - 1)*scale)]
  unfold scale
  rw [and_blocks _ _ (Nat.mod_lt _ (by decide : 0<scale)) (by decide : 0<scale)]
  unfold flag scale at hzq
  unfold flag
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hzq]
  simp

lemma extract_quotient {m : ℕ} {z : ℕ → ℕ} (hz : ∀ i < m, z i < lane) :
    (pack m z >>> 80) &&& (pack m (fun _ => 1) * (flag-1)) =
      pack m (fun i => z i / scale) := by
  let M := pack m (fun _ => 1) * (flag-1)
  have hmask : M * scale = pack m (fun _ => (flag-1)*scale) := by
    dsimp [M]; rw [← pack_mul, ← pack_mul]; simp
  have hand := pack_and hz (g := fun _ => (flag-1)*scale) (fun _ _ => by decide)
  have hright : pack m (fun i => z i &&& ((flag-1)*scale)) =
      pack m (fun i => z i / scale) * scale := by
    rw [← pack_mul]; exact pack_congr fun i hi => limb_high (hz i hi)
  change (pack m z >>> 80) &&& M = _
  have hshift : (M*scale) >>> 80 = M := by simp [Nat.shiftRight_eq_div_pow, scale]
  rw [← hshift, ← Nat.shiftRight_and_distrib, hmask, hand, hright]
  simp [Nat.shiftRight_eq_div_pow, scale]

lemma reciprocal_exact {p x : ℕ} (hp : 0<p) (hx : x*p < scale) :
    x*((scale+p-1)/p)/scale = x/p := by
  let q := (scale+p-1)/p
  have hr := Nat.mod_lt (scale+p-1) hp
  have hd := Nat.div_add_mod (scale+p-1) p
  have hqlo : scale ≤ p*q := by dsimp [q]; omega
  have hqhi : p*q ≤ scale+p-1 := by dsimp [q]; omega
  have hqhi' : p*q ≤ scale+p := by omega
  have hxr := Nat.mod_lt x hp
  have hxd := Nat.div_add_mod x p
  have hm : p*(x/p) ≤ x := by omega
  have hn : x+1 ≤ (x/p+1)*p := by nlinarith
  apply Nat.div_eq_of_lt_le
  · apply Nat.le_of_mul_le_mul_right (c := p) _ hp
    change (x/p)*scale*p ≤ x*q*p
    nlinarith only [Nat.mul_le_mul_left x hqlo, Nat.mul_le_mul_left scale hm]
  · apply Nat.lt_of_mul_lt_mul_right (a := p)
    change x*q*p < (x/p+1)*scale*p
    nlinarith only [hx, Nat.mul_le_mul_left x hqhi', Nat.mul_le_mul_left scale hn]

lemma flag_limb {p r : ℕ} (hp : p < flag) (hr : r < p) :
    (2*r+(flag-p-1)) &&& flag = (if p<2*r then 1 else 0)*flag := by
  rw [show flag = 2^64 from rfl, Nat.and_two_pow, Nat.testBit_eq_decide_div_mod_eq]
  by_cases h : p < 2*r
  · have hdiv : (2*r+(flag-p-1))/flag=1 := by
      apply Nat.div_eq_of_lt_le <;> omega
    unfold flag at hdiv
    rw [hdiv, if_pos h]; rfl
  · have hdiv : (2*r+(flag-p-1))/flag=0 := Nat.div_eq_of_lt (by omega)
    unfold flag at hdiv
    rw [hdiv, if_neg h]; rfl

lemma pack_mod {m : ℕ} (f : ℕ → ℕ) :
    pack m f % (lane-1) = (∑ i ∈ Finset.range m, f i) % (lane-1) := by
  induction m with
  | zero => simp [pack]
  | succ m ih =>
    have hpow : lane^m ≡ 1 [MOD lane-1] := by
      have h : lane ≡ 1 [MOD lane-1] := by decide
      simpa using h.pow m
    simp only [pack, Finset.sum_range_succ] at *
    exact (Nat.ModEq.add ih (by simpa using hpow.mul_left (f m)))

end CubicLanes320

end

section

namespace CubicLanes320
open CubicPacked320 OMA.S_oeis_a320044

lemma sum_indicators_eq_count {p : ℕ} (hp : p%2=1) :
    (∑ i ∈ Finset.range (p/2), if p<2*((i+1)^3%p) then 1 else 0) = cnt 3 p := by
  rw [Finset.sum_boole]
  unfold cnt
  apply Finset.card_bij (fun i _ => i+1)
  · intro i hi
    obtain ⟨hi,hb⟩ := Finset.mem_filter.mp hi
    have := Finset.mem_range.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, by omega, hb⟩
  · intro _ _ _ _ h
    omega
  · intro b hb
    obtain ⟨_,h0,hb,hv⟩ := Finset.mem_filter.mp hb
    refine ⟨b-1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
    rwa [show b-1+1=b by omega]

theorem packedCount_sound {p : ℕ} (hp : 0<p) (hp2 : p%2=1) (hmax : p ≤ 400000)
    (hcubes : cubes (p/2) = pack (p/2) (fun i => (i+1)^3))
    (hones : ones (p/2) = pack (p/2) (fun _ => 1)) : packedCount p = cnt 3 p := by
  let m := p/2
  let c := fun i : ℕ => (i+1)^3
  let q := (scale+p-1)/p
  let r := fun i => c i%p
  let b := fun i => if p<2*r i then 1 else 0
  have hpflag : p < flag := lt_of_le_of_lt hmax (by decide)
  have hex : ∀ i < m, c i ≤ 400000^3 := by
    intro i hi
    unfold c
    gcongr
    dsimp [m] at hi
    omega
  have hq : q ≤ scale+400000 := by
    dsimp [q]
    have := Nat.div_le_self (scale+p-1) p
    omega
  have hz : ∀ i < m, c i*q < lane := by
    intro i hi
    exact lt_of_le_of_lt (Nat.mul_le_mul (hex i hi) hq) (by decide)
  have hsmall : ∀ i < m, c i*p < scale := by
    intro i hi
    exact lt_of_le_of_lt (Nat.mul_le_mul (hex i hi) hmax) (by decide)
  have hquot : ((cubes m * q) >>> 80) &&& (ones m * (flag-1)) = pack m (fun i => c i / p) := by
    rw [hcubes, hones, ← pack_mul, extract_quotient hz]
    exact pack_congr fun i hi => reciprocal_exact hp (hsmall i hi)
  have hres : cubes m - p*pack m (fun i => c i/p) = pack m r := by
    have he : pack m (fun i => c i/p) * p + pack m r = pack m c := by
      rw [← pack_mul, ← pack_add]
      exact pack_congr (fun i _ => by simpa [r, Nat.mul_comm] using Nat.div_add_mod (c i) p)
    rw [hcubes, Nat.mul_comm p]
    change pack m c - _ = _
    omega
  have hflags : (2*pack m r + ones m*(flag-p-1)) &&& (ones m*flag) = pack m b * flag := by
    let v := fun i => 2*r i + (flag-p-1)
    have hvl : ∀ i < m, v i < lane := by
      intro i _
      have hr := Nat.mod_lt (c i) hp
      dsimp [v,r]
      have hlarge : 2*flag < lane := by decide
      omega
    have hv : 2*pack m r + ones m*(flag-p-1) = pack m v := by
      rw [hones, Nat.mul_comm 2, ← pack_mul, ← pack_mul, ← pack_add]
      simp [v, Nat.mul_comm]
    rw [hv, hones, ← pack_mul]
    simp only [one_mul]
    rw [pack_and hvl (fun _ _ => by decide), ← pack_mul]
    exact pack_congr (fun i _ => flag_limb hpflag (Nat.mod_lt (c i) hp))
  have hcnt : (∑ i ∈ Finset.range m, b i) = cnt 3 p := sum_indicators_eq_count hp2
  have hlt : cnt 3 p < lane-1 := by
    have h : cnt 3 p ≤ p := by simpa [cnt] using (Finset.card_filter_le (Finset.range p)
      (fun k => 0<k ∧ 2*k<p ∧ p<2*(k^3%p)))
    exact lt_of_le_of_lt (h.trans hmax) (by decide)
  unfold packedCount
  change (((2*(cubes m - p * _) + ones m*(flag-p-1)) &&& (ones m*flag)) >>> 64) % (lane-1) = _
  rw [hquot, hres, hflags, Nat.shiftRight_eq_div_pow]
  change (pack m b * flag / flag) % (lane-1) = _
  rw [Nat.mul_div_cancel _ (by decide : 0<flag), pack_mod, hcnt, Nat.mod_eq_of_lt hlt]

end CubicLanes320

end

section

namespace CubicPacked320

/-- Small prime factors of composites occupy ten bits in the certificate. A zero asks the
checker to evaluate the packed count. -/
def checkedIndex (j d : ℕ) : Bool :=
  let p := 6*j+5
  if d=0 then decide (j+1 ≤ packedCount p) else decide (2 ≤ d ∧ d < p ∧ p%d=0)

def checkedBatch (start : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, code => checkedIndex (start+n) (code &&& 1023) && checkedBatch start n (code >>> 10)

theorem checkedIndex_sound {j d : ℕ} (hc : checkedIndex j d = true) (hp : (6*j+5).Prime) :
    j+1 ≤ packedCount (6*j+5) := by
  unfold checkedIndex at hc
  split at hc
  · exact of_decide_eq_true hc
  · obtain ⟨ha,hb,hd⟩ := of_decide_eq_true hc
    have := (Nat.dvd_prime hp).1 (Nat.dvd_of_mod_eq_zero hd)
    omega

theorem checkedBatch_sound {start n code j : ℕ} (hc : checkedBatch start n code = true)
    (lo : start ≤ j) (hi : j < start+n) (hp : (6*j+5).Prime) :
    j+1 ≤ packedCount (6*j+5) := by
  induction n generalizing code with
  | zero => omega
  | succ n ih =>
    obtain ⟨hx,hs⟩ := Bool.and_eq_true_iff.mp hc
    by_cases hj : j = start+n
    · subst j
      exact checkedIndex_sound hx hp
    · exact ih hs (by omega)

def Covered (a b : ℕ) : Prop :=
  ∀ j, a ≤ j → j < b → (6*j+5).Prime → j+1 ≤ packedCount (6*j+5)

theorem coverBatch {start n code : ℕ} (hc : checkedBatch start n code = true) :
    Covered start (start+n) := fun _ lo hi hp => checkedBatch_sound hc lo hi hp

theorem Covered.join {a b c : ℕ} (h₁ : Covered a b) (h₂ : Covered b c) : Covered a c := by
  intro j lo hi hp
  by_cases h : j < b
  · exact h₁ j lo h hp
  · exact h₂ j (by omega) hi hp

end CubicPacked320

end

section

namespace CubicPacked320
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert0 : Covered 0 64 :=
  coverBatch (start := 0) (n := 64) (code := 0x500000000000140001C00000050000000007014000000B0000501C0000000014000000702C050340000000014000000000005000070000D014000001101C0502C00000000140703400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert64 : Covered 64 128 :=
  coverBatch (start := 64) (n := 64) (code := 0x50000B01C000140004C00000050000002C000140001C0000005000110340701413000000000501C00000000140D000070440500000000000140B00000034050000705C000141102C0001C050000D) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert128 : Covered 128 192 :=
  coverBatch (start := 128) (n := 64) (code := 0x13014070000B000050000001C00014170000002C050000004C1D0140001C0D000050000000007014000000005C0501C13000000140004407000050000B0740D01400000000000504C0702C1101400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert192 : Covered 192 256 :=
  coverBatch (start := 192) (n := 64) (code := 0x340001C05000000000B0140700000000050441D01C000141F000000000500000034000140B01C1104C0500000000070140D02C170000501C00000000140007C07034050000000000014000940002C05) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert256 : Covered 256 320 :=
  coverBatch (start := 256) (n := 64) (code := 0x5C07000000140004C0001C050000000000014070001F0440502C0001C17014130000D000050000B000250141101C29074050340002C070140005C0007C0501C000440B0140000007000050000000013) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert320 : Covered 320 384 :=
  coverBatch (start := 320) (n := 64) (code := 0x14000341D0000509407000000140B0000001C050AC0004C000140702C00000050000001C00014000740B0000500013000110140D01C2502C0507C000000701417000000340501C000002B0141D00007) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert384 : Covered 384 448 :=
  coverBatch (start := 384) (n := 64) (code := 0x502C0D00000014000001105C050000700000014000000001C050000002C00014070000D04C050A41701C0B014000AC00000050341107C000140001C130000500025000070140B000000440501C00) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert448 : Covered 448 512 :=
  coverBatch (start := 448) (n := 64) (code := 0x140002C0700005000290001F014110000B000050000707400014130000001C050002F0340001407000000000505C0001C000140D000000000502C1D0A4000140001C00034050000B0AC0701425) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert512 : Covered 512 576 :=
  coverBatch (start := 512) (n := 64) (code := 0x44000000501C0D02C000141F000070BC050740004C0B0140005C0000005000070D429014000000D01C0504413094000140707C00000050340001C000140002C110000504C000000D0142F01C0B00005) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert576 : Covered 576 640 :=
  coverBatch (start := 576) (n := 64) (code := 0x5C07014000341F02C0501C000000001435000070AC05000110003B014170000004C0502C0703400014000001D01C050000B0BC00014070941305C050000001C000141100000034050002B0000B) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert640 : Covered 640 704 :=
  coverBatch (start := 640) (n := 64) (code := 0x140001C000D4050000D0440701400000000000501C000EC250140B0A4070000500000000000141D02C0D0000507C0700000014000440B01C050340000000014070001702C050943501C0D0140000029) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert704 : Covered 704 768 :=
  coverBatch (start := 704) (n := 64) (code := 0x50001F000000140001C000000502C3B04C070143D0002B0000501C0B0001D0140000007000050001302C1701400000000A405000070000B0140D0000001C0504C000742F0140705C00034050AC11) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert768 : Covered 768 832 :=
  coverBatch (start := 768) (n := 64) (code := 0x1C1F0140B00000000050EC0D000000140001C00044050001D000070140010C0B04C0501C0000000014110000702C050BC2505C2B0140000013000050340704400014000000001C0502C000000D01407) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert832 : Covered 832 896 :=
  coverBatch (start := 832) (n := 64) (code := 0x4C00000050000B01C00014000343D094050000002C000141301C2F05C050D400000070140007C470000501C290341101400000070740500017000000140B000000000504407000130140002C1F01C05) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert896 : Covered 896 960 :=
  coverBatch (start := 896) (n := 64) (code := 0x14070000B0F4050000D01C35014000000002C0500000094000140001C1707C0510C1300007014000740D11C0501C110AC000140000007000050340B00029014000003B044050000702C0D) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert960 : Covered 960 1024 :=
  coverBatch (start := 960) (n := 64) (code := 0x141D0D40001C05000000000B0140703400000050000001C000142B0000004C0507C00044000140B01C430BC0500000034070140002C130000501C00000490140D0EC07000050001F0001D0140004400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert1024 : Covered 1024 1088 :=
  coverBatch (start := 1024) (n := 64) (code := 0x2C050F40700025014290000001C050000D05C1101407000000000502C0001C000140000000000050440B000000141701C0D000050942B02C070143B0A4110000501C1D0000B014001240705C050003D) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert1088 : Covered 1088 1152 :=
  coverBatch (start := 1088) (n := 64) (code := 0xBC0D0140013C00000050000704C000140B0342501C0507411000000140702C29000050001301C00014350000B0440500043034000140001C0002C0504C00000070140D000000000501C470F40001400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert1152 : Covered 1152 1216 :=
  coverBatch (start := 1152) (n := 64) (code := 0x70340502C000440001400000000740500007000000144F07C0001C0505C2502C00014070BC00000050000001C0B014000440D10C050AC00000170140001C1F0000503400000070140B04C0009405) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert1216 : Covered 1216 1280 :=
  coverBatch (start := 1216) (n := 64) (code := 0x1C0011C0D0140002C0700005044351242F014130340B07C050A4070002B014000001101C05000000EC000140700000000050000001C0001443000000000502C0005C130140D01C00000050BC0B00007) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert1280 : Covered 1280 1344 :=
  coverBatch (start := 1280) (n := 64) (code := 0x14000AC000340501C0002C4701417000070440507C0D0000B014490000000005000070001D014110000001C05000000A400014070000D0000504C1F01C4F0143D02C350000503417074000145301C0B) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert1344 : Covered 1344 1408 :=
  coverBatch (start := 1344) (n := 64) (code := 0x50000000007014000000002C0501C0007C29014000340704C050EC1D0AC0001400000001240502C0700011014000001301C050D40B0341F014070F400000050440001C250140D04C000000505C00) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert1408 : Covered 1408 1472 :=
  coverBatch (start := 1408) (n := 64) (code := 0x13C0B0142B01C11034050002F00007014130000014C0501C0D000170140B000070000509400164350142902C000000500007000000141F05C0B01C0500000000130140710C0002C050340001C0001400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert1472 : Covered 1472 1536 :=
  coverBatch (start := 1472) (n := 64) (code := 0x25000050000004C0D0141101C1D0EC0502C4F0000701400034000000501C0B044000140011C07000050005302C000142F0741F0F40504C070340B014170002901C050005900043014070440000005) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert1536 : Covered 1536 1600 :=
  coverBatch (start := 1536) (n := 64) (code := 0x1C000140B0003B0340500025000110140001C0004C050000D0BC07014000000B0A40501C1700000014000000702C050000000000014000000D0940500007000000140004C4901C0502C000D41D) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert1600 : Covered 1600 1664 :=
  coverBatch (start := 1600) (n := 64) (code := 0x14070EC000000507C0B01C0D0141300017000051641102C000142501C00000050AC000740701400184000440501C1F00000014000000711C050A400034130140B0BC000000500007094170140D02C43) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert1664 : Covered 1664 1728 :=
  coverBatch (start := 1664) (n := 64) (code := 0x1C05124000442B014070000B034050000001C000140005C0002C050740D000000140001C00000050003D0000701400044000D40501C0000000014000AC07000050000B00011014000000013C0503407) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert1728 : Covered 1728 1792 :=
  coverBatch (start := 1728) (n := 64) (code := 0x2C61014000946501C05044000000B014070000004C050BC0001C0001417034110000514C350F4000140B01C130000500000000070140002C1D05C0501C000343B0140004C070000511C11000000140D) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert1792 : Covered 1792 1856 :=
  coverBatch (start := 1792) (n := 64) (code := 0x7C2F02C05000070AC00014130744F01C05094000000001407124000000502C0D01C3D014110001F000051840B000000141D01C001940519C0002C070142B0000D0000501C000000B014290000707C05) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert1856 : Covered 1856 1920 :=
  coverBatch (start := 1856) (n := 64) (code := 0x344704C00014000003510C0505C070000D0140B0440001C0500013000000140702C590AC050002F01C11014000A40B0000504C3B000000140001C0002C0504400034070140005C000000501C2507400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert1920 : Covered 1920 1984 :=
  coverBatch (start := 1920) (n := 64) (code := 0x140D14C070000502C2B11C0001443000290340500007000670143D0006B01C050000D02C000140700013094050EC1101C0B0144F000000000500000000350140001C0D044050740007C070140B00000) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert1984 : Covered 1984 2048 :=
  coverBatch (start := 1984) (n := 64) (code := 0x501C00000000141102C07000050000010C0D014000F40B05C05000070441F014000342B01C050000000000014070D400000050001701C1301449000000740502C00034000140001C00000050000B) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert2048 : Covered 2048 2112 :=
  coverBatch (start := 2048) (n := 64) (code := 0x4C070140D1B4000000501C0002C11014590000703405000130000B0141F000170EC050440700000014000000001C0504C0014C0001407074110000505C2901C2B0140002C0D12405000000000001400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert2112 : Covered 2112 2176 :=
  coverBatch (start := 2112) (n := 64) (code := 0x1C0B0000503461000070141D0BC0002C0501C110D40D0140010C0700005000650A42501447034130440502C0700000014000000001C050000B000000140704C0007C050000001C2F014530000000005) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert2176 : Covered 2176 2240 :=
  coverBatch (start := 2176) (n := 64) (code := 0x94490440B0140D01C00000050000005C07014000EC000340501C0013C430140B00007000050000D074000141702C25184050BC0700013014000000B01C0507C000AC11014070000D02C050001D01C59) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert2240 : Covered 2240 2304 :=
  coverBatch (start := 2240) (n := 64) (code := 0x140000000000050340019C000143B01C0014C0502C130000701429000111AC0501C0B000000142B034070000504C4F02C000140000047000050000707C0B014000000001C050001103400014070A417) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert2304 : Covered 2304 2368 :=
  coverBatch (start := 2304) (n := 64) (code := 0x50003D01C000140B0000004405000000001F0140001C490340505C0016407014110000B0000501C0D00065014000000702C0500000044170146704C1D11C0513C0700000014250000D01C0502C00) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert2368 : Covered 2368 2432 :=
  coverBatch (start := 2368) (n := 64) (code := 0xF43B0140705C00000050340B01C6D0141F044000A4050000002C0D0147101C3500005124000940701400034000BC0501C00184130141D07C07000050445905C000140B0000000005000070343D01400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert2432 : Covered 2432 2496 :=
  coverBatch (start := 2432) (n := 64) (code := 0x2C1101C050000000000014070000B000050D41301C000142F0000002C0500000000000140001C0005C0504C0D00007014000940007C0501C001AC000140000007044050AC0B1B400014000000D00005) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert2496 : Covered 2496 2560 :=
  coverBatch (start := 2496) (n := 64) (code := 0x11C0702C35014110005301C05034290000B014070000013C050000001C0D0140000013000050001D0002B0140B01C1710C0507C00000070146502C000000501C000A4000143D044070000505C6703400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert2560 : Covered 2560 2624 :=
  coverBatch (start := 2560) (n := 64) (code := 0x14130000002C0500007000110140D0AC0001C05000000001701407000250340502C0001C29014000BC4F000050000B07C130144301C11000050000002C07014000F4000740501C7104C0B0140000007) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert2624 : Covered 2624 2688 :=
  coverBatch (start := 2624) (n := 64) (code := 0x5000000001F0140000000000050340711C2F0140B1941D01C050000005C0D0140702C000440504C2501C00014000340B0EC050000010C530141101C3D02C05000000000701400000001640501C00) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert2688 : Covered 2688 2752 :=
  coverBatch (start := 2688) (n := 64) (code := 0x34000141F1AC0704C0502C00000610140D00000000051B40700047014350A41301C050001702C00014070443B000050000D01C0B0142504C2F0F40500000000110140001C650AC0500000000070140B) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert2752 : Covered 2752 2816 :=
  coverBatch (start := 2752) (n := 64) (code := 0x14C0D0000501C000001D0144902C070D4050340009400014001FC0B00005000070000D014000EC0001C0505C2B0741301407034000A4051840001C6B0140010C000000502C1104C170140001C0000005) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert2816 : Covered 2816 2880 :=
  coverBatch (start := 2816) (n := 64) (code := 0xB0340701400000000440501C1302C000140D05C0712405000000000B01411094710340504C0700000014470000001C050F40D0440001407164000000519C0001C430140002C2B0BC050A41F05C25) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert2880 : Covered 2880 2944 :=
  coverBatch (start := 2880) (n := 64) (code := 0x140001C0B04C050000000007014000446102C0501C000007F0141700007074051AC4907C0D01400000000000502C0714C000142F0343501C050440B00000014070001D0000510C0001C1F0141300011) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert2944 : Covered 2944 3008 :=
  coverBatch (start := 2944) (n := 64) (code := 0x5000170340B0145901C25000051C4000A4070140D074000000501C000BC670140B00007034050D4110F4130140002C00000050000713C000141D0000B01C050000004C29014070AC4302C0500000) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert3008 : Covered 3008 3072 :=
  coverBatch (start := 3008) (n := 64) (code := 0x1C00014110000D0000505C130EC000140001C000000502C25044070140007C6D20C0501C0B0000D0140000007000051940002C1D014000344900005000070000B014000441F01C050004F0007101407) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert3072 : Covered 3072 3125 :=
  coverBatch (start := 3072) (n := 53) (code := 0x6700013014000EC070440502C3500053014001842B000050340704C1F014110000001C050940002C0D01407074170BC050001301C0B0140003400000050002900000) (by decide +kernel)
theorem group0 : Covered 0 3125 :=
  (((((cert0.join (cert64.join cert128)).join (cert192.join (cert256.join cert320))).join ((cert384.join (cert448.join cert512)).join (cert576.join (cert640.join cert704)))).join (((cert768.join (cert832.join cert896)).join (cert960.join (cert1024.join cert1088))).join ((cert1152.join (cert1216.join cert1280)).join (cert1344.join (cert1408.join cert1472))))).join ((((cert1536.join (cert1600.join cert1664)).join (cert1728.join (cert1792.join cert1856))).join ((cert1920.join (cert1984.join cert2048)).join (cert2112.join (cert2176.join cert2240)))).join (((cert2304.join (cert2368.join cert2432)).join (cert2496.join (cert2560.join cert2624))).join ((cert2688.join (cert2752.join cert2816)).join ((cert2880.join cert2944).join (cert3008.join cert3072))))))

end CubicPacked320

end

section

namespace CubicPacked320
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert3125 : Covered 3125 3189 :=
  coverBatch (start := 3125) (n := 64) (code := 0x144901C001640504C00000070140B10C250000501C6D034000144F02C0700005000001FC170140D0000B000050F4070A4110140014C0001C05000002242B0140705C00000050440D01C610140007C13) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert3189 : Covered 3189 3253 :=
  coverBatch (start := 3189) (n := 64) (code := 0x502C000001D0140001C11124050000B0BC070144704C0D0000501C2502C00014000AC07000050343D05C0B014131AC0000005000070000D014000000001C050D400000000140703465044051B41D) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert3253 : Covered 3253 3317 :=
  coverBatch (start := 3253) (n := 64) (code := 0x1C3B0140002C000000500000000130141101C0B05C0510C49034070140011C6702C0501C00044000140D00007000050001700035014830BC000340502C070AC4F014001640001C0507C0B0EC0001407) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert3317 : Covered 3317 3381 :=
  coverBatch (start := 3317) (n := 64) (code := 0x44000000504C0001C00014000A400000050000014C0B0140001C0D074050001F000070142B0D4471940501C00000000140B0000704C0505C000000D0140002C11000050000707C00014000340B01C05) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert3381 : Covered 3381 3445 :=
  coverBatch (start := 3381) (n := 64) (code := 0x19C0013C17014070000002C050BC0001C000145904C0000005000110341F0140001C710A40502C00000070140D000490440501C0B000000141D20C07034050EC2B02C25014110002F000051AC070000B) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert3445 : Covered 3445 3509 :=
  coverBatch (start := 3445) (n := 64) (code := 0x14002240001C0522C00044130140700000000050004F01C000140B0000D1B4050944304C000141701C00000050340000007014000440B0000501C130000D0140007C0702C0500000000110143503425) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert3509 : Covered 3509 3573 :=
  coverBatch (start := 3509) (n := 64) (code := 0x504C0707400014000002B01C0502C1700000014070F41F000050000B01C7F014000001110C0513C1D02C000140D01C6B04C05194000000701400000830340501C00000490140000007000050740D) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert3573 : Covered 3573 3637 :=
  coverBatch (start := 3573) (n := 64) (code := 0xA4590140B0006D0BC0500007000890140002C3D01C0505C0000000014070000B000050000001C2B014110003B02C0503435000170140001C000940507C00044070142F000000740501C470007101400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert3637 : Covered 3637 3701 :=
  coverBatch (start := 3637) (n := 64) (code := 0x3407000050000B00013014000AC000F4050000702C00014250441D01C051FC000340B014070EC00184050000001C110140D00000000050001305C000140B01C000340504400094070142902C0013C05) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert3701 : Covered 3701 3765 :=
  coverBatch (start := 3701) (n := 64) (code := 0x1C0D11C00014170000700005000000001F0141D0003502C0522407000000143B0000D01C05000000AC00014070A40004C0502C1101C00014001C453254050000B1940D0140001C13044050006B02C07) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert3765 : Covered 3765 3829 :=
  coverBatch (start := 3765) (n := 64) (code := 0x1461034000000501C000000B0141104C07000050000012400014000007F0000500007034000140B0001701C0500000074250140702C00000050000001C2F014000000B0340505C00000350140001C00) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert3829 : Covered 3829 3893 :=
  coverBatch (start := 3829) (n := 64) (code := 0x2C0514C0D00007014000001F0000501C000001101400000070000502C0004C650144913C0D0000504407184000140005C8B01C050341302C43014070D411000050000001C0B01400000000000504C00) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert3893 : Covered 3893 3957 :=
  coverBatch (start := 3893) (n := 64) (code := 0xF4000146701C95000050A4000EC070140B0002F0000501C1105C530144702C07074050000003400014000000B0440507C07000000140D0000001C0510C290000001407000130340520C2501C3D01400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert3957 : Covered 3957 4021 :=
  coverBatch (start := 3957) (n := 64) (code := 0x5C0502C0D044000140001C00000050000B1C4070146B074000000501C1702C000141311C07094050AC0007C0B014000440019C0503407000000141D22C4301C05000000000D014070000016405) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert4021 : Covered 4021 4085 :=
  coverBatch (start := 4021) (n := 64) (code := 0xEC0001C130142502C1700005044000002B0143501C0B000050007F04C07014002541102C0501C0003400014651840700005000130941D0140D000000000502C07000170143D0AC0001C0504C0B1AC00) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert4085 : Covered 4085 4149 :=
  coverBatch (start := 4085) (n := 64) (code := 0x1407000000D4050000D01C4F0142F05C0004405000670000B0142901C590000500000000070141107C0D04C0501C1D1B4000140B0000711C0503489044000140002C130EC050000705C0D0148B0A40B) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert4149 : Covered 4149 4213 :=
  coverBatch (start := 4149) (n := 64) (code := 0x1C050740000061014070340002C050000001C0001417044001FC050000013C250141301C0007C0502C0003407014000002905C0501C0B000000140D164071C4050449702C000142B000000340509407) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert4213 : Covered 4213 4277 :=
  coverBatch (start := 4213) (n := 64) (code := 0x20C0B014000001101C051240D0000001407000000A4050006D01C000140B0BC1D0000507C00000000145301C0D0AC051841100007014000EC0B0F40501C0000000014000740702C0504C1F0000D01443) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert4277 : Covered 4277 4341 :=
  coverBatch (start := 4277) (n := 64) (code := 0x505C070002F014110340001C0502C2B00049014071AC00000050D40B01C17014000006704C050A47102C000143B01C000000500025000070140D05C1314C0501C000001F014000440703405) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert4341 : Covered 4341 4405 :=
  coverBatch (start := 4341) (n := 64) (code := 0x1B44710C830140B04C61000050000725C110140002C0001C050000000000014071240B274050440001C00014000000D02C050F400074000140001C1100005034000A40701417000000000501C000000D) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert4405 : Covered 4405 4469 :=
  coverBatch (start := 4405) (n := 64) (code := 0x14890D4070000519C0B11C00014000340005C050AC0702C8B0140007C0001C05000000940B0140700000044050741301C0001400000000000500000000000140B01C1F0000504C00000070140002C00) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert4469 : Covered 4469 4533 :=
  coverBatch (start := 4469) (n := 64) (code := 0x340501C2F044000140010C07000050000D00047014000001702C05000070EC95014000000001C05000000F497014070440D0000502C0001C6701429000130BC050340B000110149D01C1D0000500000) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert4533 : Covered 4533 4597 :=
  coverBatch (start := 4533) (n := 64) (code := 0x2C07014A304C710000501C612240B01400034070000507C3B164000141305C111B4051940722C3D0140B0004F01C0500000034000140702C53000050941F01C000140D0000B00005000110AC1301400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert4597 : Covered 4597 4661 :=
  coverBatch (start := 4597) (n := 64) (code := 0x1C2902C050000005C0701483000000440501C0D04C000140019C070D40502C000000001411000000000500007000000142B0000D01C050005902C1D0140713C0005C050340001C0B014000000012405) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert4661 : Covered 4661 4725 :=
  coverBatch (start := 4661) (n := 64) (code := 0x14C650000D0140001C6D0000500017074070140B034430AC0501C00274000143D02C0704C0500025000110140011C0B28C0500007034000141F0BC1301C0504400000000140700017000050A42B01C00) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert4725 : Covered 4725 4789 :=
  coverBatch (start := 4725) (n := 64) (code := 0x144F04C110340502C49000000146101C000000505C0B00007014130F4000000501C0002C2F014000000700005000111940B014250000D000050000700000014001B43501C0503400000130140705C3B) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert4789 : Covered 4789 4853 :=
  coverBatch (start := 4789) (n := 64) (code := 0x74050009501C0D0141102C0007C050BC0004C7F0149701C0B000050004304407014002241D02C0501C1319C000140014C07000050D46B03400014000000011C0502C07000290140D0442F01C050AC0B) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert4853 : Covered 4853 4917 :=
  coverBatch (start := 4853) (n := 64) (code := 0x1407000000340507CA301C1101400000830F4050000D0000B0141D01C4904C0504400000070146D000000000501C1F0002B0140B000070000500017000000143B02C0016405034070002501400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert4917 : Covered 4917 4981 :=
  coverBatch (start := 4917) (n := 64) (code := 0x4C0B01C050000007C0D014070000002C051FC1101C1D01413034001AC052542F000000144301C170440502C00000070140025C000000501C0B03400014110A4070000505C0002C130140D0000000005) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert4981 : Covered 4981 5045 :=
  coverBatch (start := 4981) (n := 64) (code := 0x11C070440B014000002501C050F41D04C17014072745920C050000D01C000140B00029000050001310C000141F01C0000005074000AC07014001840B19C0501C00000110142F29C0702C050344F0D400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert5045 : Covered 5045 5109 :=
  coverBatch (start := 5045) (n := 64) (code := 0x146B07C000A405044070000D014000007F01C0502C2505C00014070341104C050000B01C00014530001F074050000002C000141701C1300005224000340701435124000940501C111C46D0140D04C07) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert5109 : Covered 5109 5173 :=
  coverBatch (start := 5109) (n := 64) (code := 0x5C05000000F4000140B000000340513C0711C610141302C0001C050A40D00000014070740B000050003B01C000140010C0002C050002B0449D0140001C0D14C0500000000070141D194000000501C29) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert5173 : Covered 5173 5237 :=
  coverBatch (start := 5173) (n := 64) (code := 0x943D014590BC07000050000B04C0D01400044A3000050000702C47014000340001C0505C130000B0140700000000050000001C4301471000AD0000504400034170140B01C89000050000007C070140D) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert5237 : Covered 5237 5301 :=
  coverBatch (start := 5237) (n := 64) (code := 0x2C112540501C53124000140005C07034050000007429014000008B02C0520C070001F014000006501C050BC1100000014070001313C0502C1D01C25014000000D044050000B05C000143D01C0000005) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert5301 : Covered 5301 5365 :=
  coverBatch (start := 5301) (n := 64) (code := 0x340002C0701411000350000501C7F0000B01413000070EC050946D0442B0141F034001C40500007000000140B0006701C0500000000000140702C430000528C0001C13014000440B000050D41700000) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert5365 : Covered 5365 5429 :=
  coverBatch (start := 5365) (n := 64) (code := 0x140D01C0002C0529C0004C07014000A43B0340501C000000001400000071240502C0D000000140022C1D2CC0500007000000140011C1101C0504C2F02C35014070000D07C050000001C0B0140007400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert5429 : Covered 5429 5493 :=
  coverBatch (start := 5429) (n := 64) (code := 0x503425000000140001C001FC0519C11164070140B0000004C0501C000AC170141D02C07044050004900000014000D40B09405000070006B0141105C4701C0507C43034000140704C000000514C00) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert5493 : Covered 5493 5557 :=
  coverBatch (start := 5493) (n := 64) (code := 0x1C000140D000000000502C89000000141301C00034050000B000070144F000000000501C0D02C00014000440700005000590000B0148B254A70AC050A40707411014170000D01C05000000BC0001407) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert5557 : Covered 5557 5621 :=
  coverBatch (start := 5557) (n := 64) (code := 0x50340001CAD0147F02C0005C051941D0D40D0140001C0B000051AC1300007014000340002C0501C170000001400000070000504C000000001400000491840502C070343B014430940001C05) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert5621 : Covered 5621 5685 :=
  coverBatch (start := 5621) (n := 64) (code := 0x1640B0A4000140700000044050000001C000141F0001703405000000000B0141101C001B4050000D000070140014C130740501C3D044290140B07C0700005000650EC4F0140002C0D0D4051240710C17) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert5685 : Covered 5685 5749 :=
  coverBatch (start := 5685) (n := 64) (code := 0x14950000B01C05034001FC2F014070441F02C050000001C0D0146105C00000050AC97000110140001C000000502C000F407014000002507C0501C0B00013014002B407000050BC0002C000141D00011) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert5749 : Covered 5749 5813 :=
  coverBatch (start := 5749) (n := 64) (code := 0x50000704C0B0140D2CC6D01C052D447000000140700000034050001301C000140B00000000051C40D0003D0140001C2F0000504C0000007014000AC0B0440501C251841D014000000702C0500000) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert5813 : Covered 5813 5877 :=
  coverBatch (start := 5813) (n := 64) (code := 0x8B0141110C00000050340714C00014001242901C0502C4F0440D0140700035094050000B01C000140003413000050000002C000140001C00000050001D25C0701400044170A40501CA70346501425) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert5877 : Covered 5877 5941 :=
  coverBatch (start := 5877) (n := 64) (code := 0x7000050002F0AC110140B000590000505C07000710140002C0001C050446B00047014070000B0EC0513C0D01C17014830001102C0500000000130142B01C000BC050000000007014B305C0D27405) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert5941 : Covered 5941 6005 :=
  coverBatch (start := 5941) (n := 64) (code := 0x1CB504C350141F1FC07074050340B22C000146700000000050000702C0D014000F43B01C05000001240B014070341D0000504C0001C95014110940014C0500029000000140B01C00000050000003407) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert6005 : Covered 6005 6069 :=
  coverBatch (start := 6005) (n := 64) (code := 0x141702C1F1AC0501C2B000970140D0000704C05000000BC25014000EC3D02C05000070A4000141D0441301C050000D000000140720C000000502C1701C110140004C0019C050940B000000145901C0D) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert6069 : Covered 6069 6133 :=
  coverBatch (start := 6069) (n := 64) (code := 0x13C050445302C0701413000000000501C002B40B0143B000070F4050008B0000D0149D000170000507C070D4000140B0340001C0500000000130140702C001240505C1101C00014000000B000050001F) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert6133 : Covered 6133 6197 :=
  coverBatch (start := 6133) (n := 64) (code := 0x34000140001C0002C050AC002FC070140D0004F0000501C130000001411000070340502C6707C2F014A305C000000504C0704400014001948301C050740002C2B0140722447000051844901C0B01400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert6197 : Covered 6197 6250 :=
  coverBatch (start := 6197) (n := 53) (code := 0x29034000147F000000EC0529C07000130140D0001701C0502C0000043014070006B034050000B01C000148B000710000505C0D02C1D0141101C00164050941300007) (by decide +kernel)
theorem group1 : Covered 3125 6250 :=
  (((((cert3125.join (cert3189.join cert3253)).join (cert3317.join (cert3381.join cert3445))).join ((cert3509.join (cert3573.join cert3637)).join (cert3701.join (cert3765.join cert3829)))).join (((cert3893.join (cert3957.join cert4021)).join (cert4085.join (cert4149.join cert4213))).join ((cert4277.join (cert4341.join cert4405)).join (cert4469.join (cert4533.join cert4597))))).join ((((cert4661.join (cert4725.join cert4789)).join (cert4853.join (cert4917.join cert4981))).join ((cert5045.join (cert5109.join cert5173)).join (cert5237.join (cert5301.join cert5365)))).join (((cert5429.join (cert5493.join cert5557)).join (cert5621.join (cert5685.join cert5749))).join ((cert5813.join (cert5877.join cert5941)).join ((cert6005.join cert6069).join (cert6133.join cert6197))))))

end CubicPacked320

end

section

namespace CubicPacked320
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert6250 : Covered 6250 6314 :=
  coverBatch (start := 6250) (n := 64) (code := 0x14000009D0000501C0004417014000D4070000504C00074000140B0F4000000503407194290140002C2501C0510C1F1840D014070440B2CC050001D01C00014000346D02C0513C00000110140001C2B) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert6314 : Covered 6314 6378 :=
  coverBatch (start := 6314) (n := 64) (code := 0x525C0007C07014530EC132240501C00034A301400000072FC053040B124000140D04C11000051C40702C1F014170BC4301C050AC250000B0140700000000050000D01C0001400000A705C0500011) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert6378 : Covered 6378 6442 :=
  coverBatch (start := 6378) (n := 64) (code := 0x650140B01C000740500000000070140002C0D0440501C1700013014470A40714C050340000000014111B41D02C050000704C0D014351640001C0500000044AD01407034000000502C1301C0001400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert6442 : Covered 6442 6506 :=
  coverBatch (start := 6442) (n := 64) (code := 0x7417000050BC0B000000140001C000000504C0002C07014890440013C0501C970940B0140D11C070D405000000001101400184000340500007000170140B28C2F01C050440D0003B0140702C0007C05) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert6506 : Covered 6506 6570 :=
  coverBatch (start := 6506) (n := 64) (code := 0x1C8B0145905C0B000050F400000000146D01C0D02C05000350AC070140004CC50000501C000000001400094071AC0502C110000D014130000010C050000705C00014000340001C0507C9D02C00) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert6570 : Covered 6570 6634 :=
  coverBatch (start := 6570) (n := 64) (code := 0x14071C40019C050003D01C0B014111FC00000050001D034130140001C00000050001F044070140B2B40005C0501C2904C000140002C07034050743B25C000144313C0B000050000707C000140004435) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert6634 : Covered 6634 6698 :=
  coverBatch (start := 6634) (n := 64) (code := 0x1C05000000F40001407000000000504C0001C110146B2CC0D0000502C2B0001F0140001C00000050340B0000701400000170740501C6702C0D0142F1940704C050D40010C0B01400034000000505C07) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert6698 : Covered 6698 6762 :=
  coverBatch (start := 6698) (n := 64) (code := 0x3D0144F20C1301C05000A70007F0140700000000052FC1101C170141F02C0027405000250BC950140D01C0B0440514C00000070141305C2B02C0501C00000000141107C070000511C0D1AC000141D) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert6762 : Covered 6762 6826 :=
  coverBatch (start := 6762) (n := 64) (code := 0x940502C0704497014290006101C051240B16413014070000D000050AC8B01C00014000D4000EC050340004C0B0142501C00000050000000007014170A40007C0501C1328C110140B0340700005) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert6826 : Covered 6826 6890 :=
  coverBatch (start := 6826) (n := 64) (code := 0x470002B014B302C8305C050440709400014000000B01C05000B503449014070001102C050001701C4F0140D0000000005000590002F0140001C000340502C1D254070149D0F4671940501C0B00043) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert6890 : Covered 6890 6954 :=
  coverBatch (start := 6890) (n := 64) (code := 0x1400000070A4050000002C000140014C1704405074070000B0147104C0D01C050BC0000000014071240000005034C501C000140B0000000005000000440D0140001C3D00005000002B407014350340B) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert6954 : Covered 6954 7018 :=
  coverBatch (start := 6954) (n := 64) (code := 0x501C6D0AC00014000000702C0500061000130143B04400000050A40703400014A30000001C0502C0004C11014070001D000050000B01C000142B00000034050441302C890140001C00000050000D) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert7018 : Covered 7018 7082 :=
  coverBatch (start := 7018) (n := 64) (code := 0x5C0701400074111C40501C952D4000141F000070000500000274000140B0000D0AC0500007000000141D02C0001C05034110A4000140707C0B04C051B40001C0D014970000002C05000000006B01400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert7082 : Covered 7082 7146 :=
  coverBatch (start := 7082) (n := 64) (code := 0x1C13000051941700007014110001F0000501C252FC290140004C070BC050000B0341D0144700000000050000702C000140D0000001C050F4000000B0140700017034050007101C00014490440028C05) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert7146 : Covered 7146 7210 :=
  coverBatch (start := 7146) (n := 64) (code := 0x2240D0EC000140B01C000000505C43000070146102C350000501C1D000000142500007000050440004C170142911C0002C0503407000B30140019C1101C05074130BC0D0140705C0022C0502C3B01CB5) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert7210 : Covered 7210 7274 :=
  coverBatch (start := 7210) (n := 64) (code := 0x1400034001240504C0B000000140001C5910C0520C1102C07014000000014C0501C000340B0140000007044050000005C000140D0004704C05000071842B0140B0002901C050EC00000350140702C13) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert7274 : Covered 7274 7338 :=
  coverBatch (start := 7274) (n := 64) (code := 0x50000D01C1F014000940B1B40500049194BF0144301C6B02C050000000007014C10AC0D0A40501CA30003D01413044070000502C1700025014C50D40011C05000070000D014000004F01C0500000) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert7338 : Covered 7338 7402 :=
  coverBatch (start := 7338) (n := 64) (code := 0x2C2F014070348B1FC050440001C0B0140027400000050948310C000140001C110000500000034070140B07C970000501C00000000140D02C070EC0505C130AC65014000000B034050000719C1D01459) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert7402 : Covered 7402 7466 :=
  coverBatch (start := 7402) (n := 64) (code := 0x1F01C0504C0D000170140713C00044050000001C0001400000000000502C29074000141101C0D07C050000B00007014000003B04C0501C0002C000140018407000050001D0000B014000001300005) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert7466 : Covered 7466 7530 :=
  coverBatch (start := 7466) (n := 64) (code := 0x11C070A4000147F0340001C051C40005C000140704453000050740001C000144F02C003040507C00034110141301C0B094051246B000070140D0000002C0501C2B314000140000007034050001F31C00) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert7530 : Covered 7530 7594 :=
  coverBatch (start := 7530) (n := 64) (code := 0x1400000110D40502C07000130142529C0001C050000B00061014070003D000050008901C430143B0000D0000514C110000B014B501C1D0BC05034130940701400000000440501C350000D0140B00007) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert7594 : Covered 7594 7658 :=
  coverBatch (start := 7594) (n := 64) (code := 0x504C001FC000141102C2B19C050000711C000146D0000B01C0505C0004483014070009502C0510C0001C000141D0A4A304C0500000000170140D01C000000502C00000070141F044130340501C0B) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert7658 : Covered 7658 7722 :=
  coverBatch (start := 7658) (n := 64) (code := 0x140005C07000052740D02C11014BF04C2900005000070000B0140007C0001C05044C10001D014071940D224050000001C000140B1C411000050346705CA70140001C1F0A40500000074070146B) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert7722 : Covered 7722 7786 :=
  coverBatch (start := 7722) (n := 64) (code := 0xB0000501CC713C13014170340702C050F4110EC00014000006107C050D40704C00014002D40001C0502C5903400014070BC25000050000B01C000140D25400000050741702C000140001C0003405) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert7786 : Covered 7786 7850 :=
  coverBatch (start := 7786) (n := 64) (code := 0x4C000440701400000650000501C0D1243501400000070000507C4F0002F0140B000AD00005000070AC000144702C0D01C0525C431AC6D014070000B074050341F01C11014000001302C0505C000000D) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert7850 : Covered 7850 7914 :=
  coverBatch (start := 7850) (n := 64) (code := 0x140001C0000005044000F4070142B0341D0000501C0007C1701449000070940529C0B0A40001413000000000513C0702C000140005C0001C050000014C0B014070002F0AC050001101C000142531467) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert7914 : Covered 7914 7978 :=
  coverBatch (start := 7914) (n := 64) (code := 0x340500000000130140B01C000440531C0D1C4070140002CB50000501C6104C000141100007124050002B09400014000000D02C0500007044A3014170004701C05034002240001407000000EC0502C97) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert7978 : Covered 7978 8042 :=
  coverBatch (start := 7978) (n := 64) (code := 0x1C0D0145334C0005C052B40B000000140001C00000050002F02C0701429000000000501C170740B0143520C0704C0519C4903400014000941F164050440710C000140B0001301C050001D22C0001407) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert8042 : Covered 8042 8106 :=
  coverBatch (start := 8042) (n := 64) (code := 0x2C11034050006D01C000140004C0B07C050000D000250140001C0002C05074000000701413000C10000501C110000001400000072CC0502C00000000142F0EC00044050340700017014000F40001C05) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert8106 : Covered 8106 8170 :=
  coverBatch (start := 8106) (n := 64) (code := 0x1FC0002C0D01407000592D40507C3501C0B014000344F0740500000044000146101C25000050009D0BC070140B000830000501C130346B0143B02C071C4051B400000AD0140D0440B0000504C0705C00) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert8170 : Covered 8170 8234 :=
  coverBatch (start := 8170) (n := 64) (code := 0x14000000001C0511C8B07C110140707400000050000D01C0001417000D30000502C65000000140001C0004C050A40B000070141D0000D05C0501C0002C950140019C070F405034001840B014000BC7F) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert8234 : Covered 8234 8298 :=
  coverBatch (start := 8234) (n := 64) (code := 0x5124070000D0140004C0001C05000110AC000140703400000051AC0001C000141302CB304405304710001D0141F01C0B20C050D40003407014110001702C0501C000A4000140D000072740510C00) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert8298 : Covered 8298 8362 :=
  coverBatch (start := 8298) (n := 64) (code := 0x44130140007C000340502C0700049014000005301C0522C0B04C00014070000031C050BC1D01C17014000441F0AC05000130000B0140001C0D000050F400000070140005C000000501C00000000140B) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert8362 : Covered 8362 8426 :=
  coverBatch (start := 8362) (n := 64) (code := 0x707C05044002540D0140002C2F1B4050000700089014000340B01C050003B00047014070940002C0514C0001C65014000000034C050003D034000142901C130740502C11000070140D1840000005) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert8426 : Covered 8426 8490 :=
  coverBatch (start := 8426) (n := 64) (code := 0x1C0B19C250140004C070340537C0002C4F014002CC1D05C050EC0728C0B014110A40001C050001F000C1014070002B000050941701C590140B0740D000052D400000530140001C6D000050347F07C07) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert8490 : Covered 8490 8554 :=
  coverBatch (start := 8490) (n := 64) (code := 0x14000000B0000501C430000D0141D0440702C050AC0004C0001400034170BC052240713C1101400000C701C0502C131243D01407000000A4050440B01C00014350000029C0504C0002C2B0140D01C11) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert8554 : Covered 8554 8618 :=
  coverBatch (start := 8554) (n := 64) (code := 0x500000164070142F14C000340501C00000000140000007000050000D000000140B05C0004C0500007074000140002C0001C050004F000000140711C0B044051C40001C00014A307C0002C050341D) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert8618 : Covered 8618 8682 :=
  coverBatch (start := 8618) (n := 64) (code := 0x141101C3B000052FC0005C07014430000019C0501C00044000141303407000050740B000000141730489000050000702CDF01400000E301C05254830340B014070444705C0513C0001C130140D) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert8682 : Covered 8682 8746 :=
  coverBatch (start := 8682) (n := 64) (code := 0xEC001AC0500000094110140B01C00034050001704C070146D02C000740501C0D00000014A70F4070000500013000710142B31C1102C050000714C000140025C0D01C0504C6700029014070001711C05) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert8746 : Covered 8746 8810 :=
  coverBatch (start := 8746) (n := 64) (code := 0x2C4901C2F0140000035000050000B0000D0140001C000AC0505C1F02C07014000343D0440501C000000B01400000070000500000000170141100013000050BC07034250140B0006501C050D42B04400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert8810 : Covered 8810 8874 :=
  coverBatch (start := 8810) (n := 64) (code := 0x140702C0000005000BF01C00014290000B0340534C000001F0141301C0002C050940D2D407014000442F0000501C000001D014AD000070000502C0005C11014000A40D00005000071FC130140022C25) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert8874 : Covered 8874 8938 :=
  coverBatch (start := 8874) (n := 64) (code := 0x1C050340002C000140737C970000511C0001C0B0141F3941114C05000C51AC430140001C2905C0500013000070140B0D44F1640501C000EC6D014C702C070000504C1103483014000000B0000507407) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert8938 : Covered 8938 9002 :=
  coverBatch (start := 8938) (n := 64) (code := 0x140D0006701C050002500000014070001F034050F44701C00014110000004C0502C0D000000140001C17000050000B04407014000001307C0501C0002C000140013C070740505C000000B01400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert9002 : Covered 9002 9066 :=
  coverBatch (start := 9002) (n := 64) (code := 0x4C5918405034072FC000148B0440001C050003D0D40D014070AC1D2B4050A40001C110142F02C4325C050ECD3304490140001C0B000050440000007014000740002C0501C0003413014000000722405) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert9066 : Covered 9066 9130 :=
  coverBatch (start := 9066) (n := 64) (code := 0x29000000140D000000000502C0704C9D0141D0000001C050000B05C000140716400314050000D01C470146100000000051940007C0B0141701C950440504CE300007014E51FC0D0D40501C0000000) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert9130 : Covered 9130 9194 :=
  coverBatch (start := 9130) (n := 64) (code := 0x140B0940705C050346D0001D0140002C5300005000070440D0142B0000B01C05000172CC00014070340002C050004301C25014710BC130000500035000000145901C000000502C00034070148304C00) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert9194 : Covered 9194 9258 :=
  coverBatch (start := 9194) (n := 64) (code := 0xAC0501C0B184110140D00007000050946502C000141329C3B03405044070000B014000000001C0505C0D0004F0140707C1110C052742B01C000140B00025000051B40034C130140001C0D0000500000) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert9258 : Covered 9258 9322 :=
  coverBatch (start := 9258) (n := 64) (code := 0x124070143D2540B0000501C1104C000140005C0702C05000000000D014000003504405000070008B014C50340001C0502C000000001407000000000504C0B01C530140011C1D000050002502CC701400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert9322 : Covered 9322 9375 :=
  coverBatch (start := 9322) (n := 53) (code := 0x70AC000146B000DF01C050340000000014072CC890000505C1D01C0D01400000000000502C11000250141F01CE9164050000B04C070142B000430440501C0002C00) (by decide +kernel)
theorem group2 : Covered 6250 9375 :=
  (((((cert6250.join (cert6314.join cert6378)).join (cert6442.join (cert6506.join cert6570))).join ((cert6634.join (cert6698.join cert6762)).join (cert6826.join (cert6890.join cert6954)))).join (((cert7018.join (cert7082.join cert7146)).join (cert7210.join (cert7274.join cert7338))).join ((cert7402.join (cert7466.join cert7530)).join (cert7594.join (cert7658.join cert7722))))).join ((((cert7786.join (cert7850.join cert7914)).join (cert7978.join (cert8042.join cert8106))).join ((cert8170.join (cert8234.join cert8298)).join (cert8362.join (cert8426.join cert8490)))).join (((cert8554.join (cert8618.join cert8682)).join (cert8746.join (cert8810.join cert8874))).join ((cert8938.join (cert9002.join cert9066)).join ((cert9130.join cert9194).join (cert9258.join cert9322))))))

end CubicPacked320

end

section

namespace CubicPacked320
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert9375 : Covered 9375 9439 :=
  coverBatch (start := 9375) (n := 64) (code := 0x147F0000729C052D4130340B0141105C000D40509407274000140D1C40001C0504C0004449014070BC00034052540001C000140002C1F000050000D000C1014A301C0B074050000005C070142904400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert9439 : Covered 9439 9503 :=
  coverBatch (start := 9439) (n := 64) (code := 0x2C0501C350003D014000000707C050002B20C11014170001334C0502C070006D0144F0000001C050440B0000D0140704C0005C050000001C00014000341118405000000000B0141301C00000050BC17) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert9503 : Covered 9503 9567 :=
  coverBatch (start := 9503) (n := 64) (code := 0x1FC07014000003B0000501C00034000140B000070000500011000000140D02C00000050000700013014001640B01C050001F2B400014070001702C0537C0D01C0001411000530A40519CB5000000143D) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert9567 : Covered 9567 9631 :=
  coverBatch (start := 9567) (n := 64) (code := 0x1C0010C0502C1304407014250000D3940501C0B00083014610000728C050340002C1701447000003BC050D4070740B014000440001C0519489094000140703400000050000001C110140B0F40004C05) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert9631 : Covered 9631 9695 :=
  coverBatch (start := 9631) (n := 64) (code := 0x1D000000144301C97000050442F03407014001AC0B0000501C00000350140D0000702C050740005C670141F04C00034050000700000014000000001C0502C0D18400014070943D0BC050000B01C00) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert9695 : Covered 9695 9759 :=
  coverBatch (start := 9695) (n := 64) (code := 0x144907C00000050000002C000148B01C0D044050006529C07014AD31C000740501C000A413014110000700005000170000D0140B0004700005000070443B0140002C1D01C05000A30AC6B014071FC0B) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert9759 : Covered 9759 9823 :=
  coverBatch (start := 9759) (n := 64) (code := 0x7C050941301C290140019C0002C05000BF034DF0140001C170000504C4F0BC070140D0000025C0501C00000110142B000070340505C0B0EC590141D14CE511C050440702C00014000000001C0507C00) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert9823 : Covered 9823 9887 :=
  coverBatch (start := 9823) (n := 64) (code := 0xB0140700011000050000001C000140010C0D0AC0500049000000140B01C001C4050341F000070140002C950000501C110000D0143500007000050F425000B3014130340002C0534C0707C7F01489) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert9887 : Covered 9887 9951 :=
  coverBatch (start := 9887) (n := 64) (code := 0xA40001C050000005C0001407000000000502C0001C430140000000094050000B044130140D01C000D4050EC1D02C0701400000290340501C3D04C0B014000000705C050000D00000014250440000005) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert9951 : Covered 9951 10015 :=
  coverBatch (start := 9951) (n := 64) (code := 0x7407000000140B0000001C05000172FC110140702C0D0A40504C3501C610141F20C0B00005034590948B0140001C4902C05000000F4070140037C110000501C0030400014000340704C0502C0000000) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert10015 : Covered 10015 10079 :=
  coverBatch (start := 10015) (n := 64) (code := 0x14000002F13C052740722400014000001301C0505C1102C00014073941D0EC050000001C0B0140D04C00044050A4002CC170145301C0003405124AD000070140B0740007C0501C0D000000146702C07) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert10079 : Covered 10079 10143 :=
  coverBatch (start := 10079) (n := 64) (code := 0x314053C40004400014000000B0000525C0711C250141D0AC0D01C0500000000130140700083000050342F01C00014650446D0000502C0004C0D0140001C000000507C0B0A407014000347F14C0501C13) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert10143 : Covered 10143 10207 :=
  coverBatch (start := 10143) (n := 64) (code := 0x2C00014170000700005044000000B014950EC000BC0504C0703447014000001101C0500043000290140713C9D19C050006B01C350140002C71034050001707C00014C101C0B04C050000D000070142F) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert10207 : Covered 10207 10271 :=
  coverBatch (start := 10207) (n := 64) (code := 0x1240002C0501C1D000A70143B1940704405000530001F0142B1B40D0000502C07000000141104C1701C050340B00000014070000016405000E301C0D01413000000000505C8B0000B014E501C000AC05) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert10271 : Covered 10271 10335 :=
  coverBatch (start := 10271) (n := 64) (code := 0x7014C5000000940501C67000170140B044071AC0500000034130140002C3D074051C40734C110140D05C0B01C050002B04CC70140707C6502C05044F101C00014000001D000050000D0003B) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert10335 : Covered 10335 10399 :=
  coverBatch (start := 10335) (n := 64) (code := 0x146D01C110000502C000D407014000BC1F0000501C0B05C0001400074070F4050006102C000140000000000050340710C0B0141711C0001C0529C000000D0140700053044050007F01C2F0140B0342B) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert10399 : Covered 10399 10463 :=
  coverBatch (start := 10399) (n := 64) (code := 0x5C0522C00000A30141101C13000052CC0000007014000000B1940501C17034000144904C0702C0500000000890140D000000000507C0737C1D014130004701C0502C3B000950140704400184050A40B) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert10463 : Covered 10463 10527 :=
  coverBatch (start := 10463) (n := 64) (code := 0x1C25014002D4170000514C1F02C110140001C0038C050F40000007014000000D0000501C9D13C000140000007124050341D04C000140B10C11000050EC0731C0D0145902C0001C05000133A40001407) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert10527 : Covered 10527 10591 :=
  coverBatch (start := 10527) (n := 64) (code := 0x340B000050740001C1F014BF05C2502C0504C110A4970140001CA700005000000340701461000000440501C003C4000140D28C07000052240B000430141100000034052B40702C29014000000001C05) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert10591 : Covered 10591 10655 :=
  coverBatch (start := 10591) (n := 64) (code := 0x19C0D0440B0140700013000050000001C00014170003500005000250AC000140B01C0D0000519400000070140002C0005C0501C83000000141314C070000510C000000D0147F074B502C0513C0718400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert10655 : Covered 10655 10719 :=
  coverBatch (start := 10655) (n := 64) (code := 0x142B0341F01C05044001B43D01407000000000502C0001C130141D0001122C050000B034000142501C3B07C050000002C070140D000170AC0501C000000B014E30A407034050001100035014001AC49) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert10719 : Covered 10719 10783 :=
  coverBatch (start := 10719) (n := 64) (code := 0x505C07094E50140B2FC0001C0504C470001D0140702C00000050002B01C17014110EC0B0000507C951C4AD014E901C0002C0503400044070140005C0004C0501C6D1FC0D01400000070000502C1F) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert10783 : Covered 10783 10847 :=
  coverBatch (start := 10783) (n := 64) (code := 0x164000143D034130A40512407000EF014000440001C050000002CF10140704C0013C050000001C0B014000BC8B00005074001946B0140D01C2B2D40504400000070140B000000340501C430001F01497) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert10847 : Covered 10847 10911 :=
  coverBatch (start := 10847) (n := 64) (code := 0x2C07000050000D00000014000000B05C050000700013014713140001C05094590D447014070000D074051B41101C00014530004F37C0502C0028C830140001C00044052540B000070141F0001D10C05) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert10911 : Covered 10911 10975 :=
  coverBatch (start := 10911) (n := 64) (code := 0x1C2902C2B01411034070000504C000000B014352B417000051AC0704400014D30740001C05000000346101407000B30000505C0001C000140D02C2F04C0516400274000141D01C0B034050000000007) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert10975 : Covered 10975 11039 :=
  coverBatch (start := 10975) (n := 64) (code := 0x14430001302C0501C0D0EC1101400000073A40500000000290140004C0007C0502C0719C00014000000D01C050000B000000140700011094050340001C1D014001FC0000005000353BC0B0140001C6B) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert11039 : Covered 11039 11103 :=
  coverBatch (start := 11039) (n := 64) (code := 0x51843B05C070144F0340029C0501C11074130140B000070000507C00000C50141702C00044050000703400014290000B01C050001D124000140711C0002C050F41301C000148B00000034050EC00) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert11103 : Covered 11103 11167 :=
  coverBatch (start := 11103) (n := 64) (code := 0x44000146701C002FC0502C0D00007014000A4002240501C0B07C00014652CC070AC050000002C00014000440D16405000070000B0142F34C9701C050343D000110140700017000053040001C0D0140B) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert11167 : Covered 11167 11231 :=
  coverBatch (start := 11167) (n := 64) (code := 0x9413074050442B000000140001C000000505CE5000070140004C0B0000501C000BC00014000000702C050000003417014130006D19C05000070F4000140D0005301C0502C11000000140705C5903405) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert11231 : Covered 11231 11295 :=
  coverBatch (start := 11231) (n := 64) (code := 0xB01C000140000000044050940D02C130140001C00000050006B00007014110002B0000501C0004C00014000000700005000EF0443D0140B2741F000050340713C00014F102C0001C05000000000D) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert11295 : Covered 11295 11359 :=
  coverBatch (start := 11295) (n := 64) (code := 0x14070D40B25C0504C4901C00014B30340002C0510C670001D0140001C7105C05000290000701400000650000501C610342F014FB0EC0704C050440B0742B0140D00095000050000702CC10140000011) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert11359 : Covered 11359 11423 :=
  coverBatch (start := 11359) (n := 64) (code := 0x1C050004F0A40B01407000000000507C0D01C8B0140004C43000050BCA329C530140B01C170940500011224070141302C0D0000501C1F0D4290145900007044050340000000014000008302C0500007) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert11423 : Covered 11423 11487 :=
  coverBatch (start := 11423) (n := 64) (code := 0xD014110002F01C051C40007C1301407034000000502C4701C00014AD00049000050000B04C000143501CC5074050000002C070146B14C000000501C130AC0B0140D0440700005000000000001429) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert11487 : Covered 11487 11551 :=
  coverBatch (start := 11487) (n := 64) (code := 0x1D0340504C07000110140B2540001C050000D05C000140702CC70D4050444301C3B0142B0740B000051242F000000141701C0D02C05000000000701400094000000501C00000710141D3040705C05) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert11551 : Covered 11551 11615 :=
  coverBatch (start := 11551) (n := 64) (code := 0x2C002D40D0140007CDF0AC050000700000014000342901C050001702C250140700000044050000001C0B014133EC1F0000527400034490141101C0013C0525C2B000070140B404000A40501C00044E3) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert11615 : Covered 11615 11679 :=
  coverBatch (start := 11615) (n := 64) (code := 0x142F02C070340519C0018413014000000B000051940707400014000000001C0505C0004C6D0140704425000050008B01C00014001C40D0000502C130BC110140001C35000050340B16407014000004F) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert11679 : Covered 11679 11743 :=
  coverBatch (start := 11679) (n := 64) (code := 0x501CBF02C0D0140005C0700005074000000B0140003411000050F407000000140031CA301C050001F10C000140729C0004C050D42501C670144702C00000050AC1105CB50140D01C0B0000500000) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert11743 : Covered 11743 11807 :=
  coverBatch (start := 11743) (n := 64) (code := 0x7C07014000009D02C0501C971B4000141704C07094050000D0000001411000F10000502C070A41F014130001D01C0537C0B04400014071AC0D1FC0522CAD01C000142511C0014C05034170000B01400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert11807 : Covered 11807 11871 :=
  coverBatch (start := 11807) (n := 64) (code := 0x1C000EC0520C001240701400044000000501C000F4000140B03407000050000004C110141D02CFB0000538C072CC000140010C0B01C050441303400014070000002C050006D01D010140D07C1139405) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert11871 : Covered 11871 11935 :=
  coverBatch (start := 11871) (n := 64) (code := 0x4C002FC000140001D070340502C531C40701449000000000501C0B000170142900007000050001102C00014C70940004C05000070000B0147F05C0D01C053A40007400014070EC1307C050340001C65) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert11935 : Covered 11935 11999 :=
  coverBatch (start := 11935) (n := 64) (code := 0x140B0A40011C05224830000D0142B01C00000050001D04407014000340B1240501C0005C00014130000702C051B400000000140000029000050740703400014170440001C0502C2F0004F0140700000) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert11999 : Covered 11999 12063 :=
  coverBatch (start := 11999) (n := 64) (code := 0x51AC0B01C110143D00000034051840002C000140001C250A4050440D04C0701400000001640501C1719CA3014000000707405000131FC000140B0000D3140529C0707C970140002C0001C050349D) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert12063 : Covered 12063 12127 :=
  coverBatch (start := 12063) (n := 64) (code := 0xBF014070F40B22C050001101C0D014000001702C0511C000001F0142F01C00044050002525407014B5074E504C0501C000003B01411000071C4050000B034000140000013000054040702C170140D) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert12127 : Covered 12127 12191 :=
  coverBatch (start := 12127) (n := 64) (code := 0x3D01C0514C000BC0B0140704CAD0340541C2901C000141F05C00434050000D000E90140B01C00000050AC000EC070142502C000000501C00000110140007C0700005000430A41D014000000002C05) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert12191 : Covered 12191 12255 :=
  coverBatch (start := 12191) (n := 64) (code := 0x340705C130140028C3501C052CCD30940D01407164110000502C0001C5301417034A7274050000B11C290140001CEF0000513C1302C07014001940005C0501C110340B014C50AC0710C0504C0000000) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert12255 : Covered 12255 12319 :=
  coverBatch (start := 12255) (n := 64) (code := 0x140D000000440500007000000140B0000001C05074000002F0140702C00000050EC0D01C00014000000B04C0500000044470145901C6D02C0507C6100007014290000D0000501C00000250144300007) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert12319 : Covered 12319 12383 :=
  coverBatch (start := 12319) (n := 64) (code := 0x3040502C6B0004901400044000740505C070AC0D014000006501C050006702C110140703400000050948901C0B014970D41D000050440007C000140001C2F000050003D034070140B05C110000501C00) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert12383 : Covered 12383 12447 :=
  coverBatch (start := 12383) (n := 64) (code := 0x10C130140D02C0713C05254000001F014001240B034050000704D07014001B40001C050000D34C00014070010D0AC050001301C7F01400000000440502C000F4000144701C0D1940504C0B3140701411) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert12447 : Covered 12447 12500 :=
  coverBatch (start := 12447) (n := 53) (code := 0x1C400014070000B0000507C0001C00014000941102C0520CEF13C170140001C00074050000D0000701400000002B40501C1F00089014F105C070F4051840B04C25) (by decide +kernel)
theorem group3 : Covered 9375 12500 :=
  (((((cert9375.join (cert9439.join cert9503)).join (cert9567.join (cert9631.join cert9695))).join ((cert9759.join (cert9823.join cert9887)).join (cert9951.join (cert10015.join cert10079)))).join (((cert10143.join (cert10207.join cert10271)).join (cert10335.join (cert10399.join cert10463))).join ((cert10527.join (cert10591.join cert10655)).join (cert10719.join (cert10783.join cert10847))))).join ((((cert10911.join (cert10975.join cert11039)).join (cert11103.join (cert11167.join cert11231))).join ((cert11295.join (cert11359.join cert11423)).join (cert11487.join (cert11551.join cert11615)))).join (((cert11679.join (cert11743.join cert11807)).join (cert11871.join (cert11935.join cert11999))).join ((cert12063.join (cert12127.join cert12191)).join ((cert12255.join cert12319).join (cert12383.join cert12447))))))

end CubicPacked320

end

section

namespace CubicPacked320
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert12500 : Covered 12500 12564 :=
  coverBatch (start := 12500) (n := 64) (code := 0x14000000D000050000702C2F014293040001C050341307C0B0140738CA3000050000001C0D014110749D0000504C0005C000140B01C490000514C4F044070147F02C000000501C00000B30141700007) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert12564 : Covered 12564 12628 :=
  coverBatch (start := 12564) (n := 64) (code := 0x50000003435014000002502C050EC0711C000140D0440001C05000000000001407000130340502C8301C11014000002F000050000B000000141F01C00000050440002C07014000D40034C0501C00) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert12628 : Covered 12628 12692 :=
  coverBatch (start := 12628) (n := 64) (code := 0xB01413000070A405000BF000B50146507C6B0000503407074470140B1641701C05000AD25C0D0140702C00000050001101C13014000340B1C40505C1D1FC000140001C0002C0528D0D04C070150F) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert12692 : Covered 12692 12756 :=
  coverBatch (start := 12692) (n := 64) (code := 0xEC0501C2F034170141131C0707C0502C13000000140D14C00000050A407044A70142505C0001C0504C0002C00014073C4001B4050000D01C0B01459194000BC0500000000E30140001C3B19C05) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert12756 : Covered 12756 12820 :=
  coverBatch (start := 12756) (n := 64) (code := 0x29094070140B1240D04C0501C0005C110140002C07000050340000000014350000B13C05044070000D014170001D01C050001F0A43D0140703411000050AC0001C97014000EC0005C0502C0000000) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert12820 : Covered 12820 12884 :=
  coverBatch (start := 12820) (n := 64) (code := 0x141301C00000050000B0340701400094000D40501C1102C290140D3EC07000050009D0000B0141D10CE90340500007000130140011C4F01C050000D000250140700000000050000001C000140002C17) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert12884 : Covered 12884 12948 :=
  coverBatch (start := 12884) (n := 64) (code := 0x1840529C35044000140001C0B0000537C1330407014C70008B02C0501C001241D01400000070000504CB30000D0141F044000000502C0700017014000344701C050000B074110140713C251940500000) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert12948 : Covered 12948 13012 :=
  coverBatch (start := 12948) (n := 64) (code := 0x1C000140005C0004C05044000340B0145301C001AC050001D000070140D454110000501C000AC2F0140B0F4070340510C950003B0140002C35000050740705C00014B50000B01C05000111640001407) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert13012 : Covered 13012 13076 :=
  coverBatch (start := 13012) (n := 64) (code := 0x28C7102C050002501CBF014170000D044050BC00000000140001C003140502C89000070141122C3D05C0501C0B0EC0D0140000007074050000002C7F0146D034670AC050000704C0B0146B0002F01C05) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert13076 : Covered 13076 13140 :=
  coverBatch (start := 13076) (n := 64) (code := 0x7C0018400014070001D000053A41301C000140B044FB000052CC59000350140D01C000F40504C1F00007014970740B0340501C00000DF014830000702C050440D0940001400000000000505C0707C00) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert13140 : Covered 13140 13204 :=
  coverBatch (start := 13140) (n := 64) (code := 0x141D0001101C0502C0000101014070D40D000050000B01C170149D00013000050342902C1F0140001C00224052B4111AC070148B04C003BC0501C4300000014000340704405000000001D0140B094E3) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert13204 : Covered 13204 13268 :=
  coverBatch (start := 13204) (n := 64) (code := 0x5000070A4000141102C0001C050004703400014070000B000050F40001C000140D0010F02C050AC00000130140001CE50340500065000070141720D1910C0501C0D04C000142F04407000050000B) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert13268 : Covered 13268 13332 :=
  coverBatch (start := 13268) (n := 64) (code := 0x67014001844905C050940702C11014000000D01C050743D11C0B014070001F000050341701CC7014000000000005000000BC0D0140B01C110000500000274070144302C0007C0501C000000001429) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert13332 : Covered 13332 13396 :=
  coverBatch (start := 13332) (n := 64) (code := 0x704C050004F28C000140037C1702C0512407034AD014001C41301C05000000004701407000B50440502C0001C610140004C1D0340514C0B000000141101C830000507C0D02C07014131AC0000005) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert13396 : Covered 13396 13460 :=
  coverBatch (start := 13396) (n := 64) (code := 0x1C000440B014BF0740700005404000AC3D0140005C0D0000513C07000490140B000EF01C0503400314130140702C00254050000001C0D014000000B000050000004C110142B01C5902C0541C0005C07) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert13460 : Covered 13460 13524 :=
  coverBatch (start := 13460) (n := 64) (code := 0x1425000000000501C1334C0001400394070000502CC10341F01417000110000504C070001D0140D1240001C050BC6D02C6B0140700000034050000001C0B014000000020C050000D074000140001C35) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert13524 : Covered 13524 13588 :=
  coverBatch (start := 13524) (n := 64) (code := 0x4C0545417000070140B000000440501C2B000000141F02C072D4050001D00000014113A40B29C0503407000000140004C6101C050007F0440D0140707C1713C050742901C3B01413034950000502C00) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert13588 : Covered 13588 13652 :=
  coverBatch (start := 13588) (n := 64) (code := 0x430140001C000000505C0B22C07014000441F0000501C0002C25014000000700005000000A40B0140D0002B00005000070003501459274B301C050442F04C000140705C47000050940D01C0001465) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert13652 : Covered 13652 13716 :=
  coverBatch (start := 13652) (n := 64) (code := 0x2C110000510C13000290140001C0B28C050AC0000007014000000D02C0501C00000D3014670D4070BC050341105C0001471074001FC0502C070000D014E50000001C050000B14C2B014070346B04C05) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert13716 : Covered 13716 13780 :=
  coverBatch (start := 13716) (n := 64) (code := 0x1D070141122443000050001F0000B0142F01C1305C050008B0340701429000000000501C00000000140B04C07000050EC1707C000140002D0D034050000700000014130440B01C0520C0D0BC1D) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert13780 : Covered 13780 13844 :=
  coverBatch (start := 13780) (n := 64) (code := 0x14070A4BF02C050000001C1101453000000940500000000000140001C0D1C40502C00074070144F2CC000000501C0B0011B0147F314071B40505CA302C0D0142500000000050F4070AC0B0143503400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert13844 : Covered 13844 13908 :=
  coverBatch (start := 13844) (n := 64) (code := 0x1C053EC130001701407000651840511C1101C890140B000C10A40504C00034000140001C000440522C00000070140D07C0B38C0501C6729C00014110000702C0531C3D16400014EF0000004C052D407) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert13908 : Covered 13908 13972 :=
  coverBatch (start := 13908) (n := 64) (code := 0x4400014000001F01C0502C7105C2F0140700013074050000B01C00014000000D00005000F102C000141701C0007C05034351FC07014610001D1940501C530F40D014130000705C050BC2B0004F0140B) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert13972 : Covered 13972 14036 :=
  coverBatch (start := 13972) (n := 64) (code := 0x34002FC0504407000250140002C0001C050001700000014070EC0B000052240001C13014000004902C0507C00000000140D01C2F000050949704C0701400000000340501C110A40001400434071AC05) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert14036 : Covered 14036 14100 :=
  coverBatch (start := 14036) (n := 64) (code := 0xB20C00014AD1B4000440543C0702C000143B0002501C0504C0010C0B014070000D000050000001C1D01400000000000503400044170140B01C0000005000B5000070140002C6704C0501CFB0741F) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert14100 : Covered 14100 14164 :=
  coverBatch (start := 14100) (n := 64) (code := 0x14D303407000050D42F00000014E30441302C050000700000014000005301C050001D034110140704C890000502C0001C2B0140D00071000050440B05C490141301CA3034050740002C070141F00011) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert14164 : Covered 14164 14228 :=
  coverBatch (start := 14164) (n := 64) (code := 0x940501C0D25C0B014170000700005001013C495014000AC000000500007000130140B07C0D01C0519C11000000140702C00000050340001C00014470D40B04405314170000D0140001C1F02C0500013) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert14228 : Covered 14228 14292 :=
  coverBatch (start := 14228) (n := 64) (code := 0xEC07014110342937C0501C000940001400184070000502C00044C1014E90000007C051C40703443014000001701C050000002C0001407074000A4050000001C0B01400044000340505C3B0005301400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert14292 : Covered 14292 14356 :=
  coverBatch (start := 14292) (n := 64) (code := 0x1C8B31C050000D000070140B000130000501C00000170142B02C07000050450F0D4970140004C0B0F40510C072547F0140005C1101C050340038C61014070BC59000050EC1F01C0D01400000470AC05) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert14356 : Covered 14356 14420 :=
  coverBatch (start := 14356) (n := 64) (code := 0x2D151941D0140001C0013C050000B124070143514C000000501D1902C13014000000704405094AD0340B0140000043000050000704C000140D19C0001C05000890001F01407000C5034050001301CF1) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert14420 : Covered 14420 14484 :=
  coverBatch (start := 14420) (n := 64) (code := 0x140002C2505C050000D000000148301C0B4040504C000A407014493044F02C0501C17000B50140004407000051FCDF00065014001AC000EC0502C07000110141F0000001C050000B1B40D014071C42B) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert14484 : Covered 14484 14548 :=
  coverBatch (start := 14484) (n := 64) (code := 0x3A4050440001C00014000341300005000250000B0140001C11074050003D41C070140004C001240501C00034000140B13C07000050AC432CC000140D02C1D094050000714C17014000000B01C05000BF) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert14548 : Covered 14548 14612 :=
  coverBatch (start := 14548) (n := 64) (code := 0x14070000002C0529C0D01C000142905C0007C0511C000F4130141101C002740502C2F00007014000EC0D0000501C0B044000141D0000710C050340002CFB0144F0A400000050000705C0B01400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert14612 : Covered 14612 14676 :=
  coverBatch (start := 14612) (n := 64) (code := 0xAC0001C05000E53BC0001407034000BC0504C0001C3D0140B00000454050D447000110143B01C29000050000003407014000000B05C0501C1F464000140D0000702C050000046C000142F0001103405) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert14676 : Covered 14676 14740 :=
  coverBatch (start := 14676) (n := 64) (code := 0x1AC0707400014890941301C0502C0D07C350140731C83000051B40B01C590140004C0014C050001102C000146701C0D00005000E90BC0701413000170440501C6110C000149D0000734C05074002FC0D) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert14740 : Covered 14740 14804 :=
  coverBatch (start := 14740) (n := 64) (code := 0x140B0D4000000505C07000000143D02C0001C050940004413014071940B000050A40001C170150725C0002C0500000034470141F01C6B0AC0500053164070140D044250740501C13000000140000007) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert14804 : Covered 14804 14868 :=
  coverBatch (start := 14804) (n := 64) (code := 0x34051240B00011014B507C0019C0504C0702C00014710001D01C050442B3040B0140700000000050007F01D0D014000000D00005394000A48B0140B01C0004C05034EF000070141702C650000501C25) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert14868 : Covered 14868 14932 :=
  coverBatch (start := 14868) (n := 64) (code := 0xD014000000707C0500011000490141D0340002C052CC0727429014C704C0001C05000000000001407000DF0940502C1701C00014110002B1B4050000B000000140D01C97254050000002C0701400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert14932 : Covered 14932 14996 :=
  coverBatch (start := 14932) (n := 64) (code := 0x340501C000000B0142500007000050000D404130151B124170D4050AC07000000140B0440001C051641F04C000140702C0D0000505C0001C11014000000B000050341322C000152501C0002C05) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert14996 : Covered 14996 15060 :=
  coverBatch (start := 14996) (n := 64) (code := 0x441D07C0701400000003140501C350000001400034070000502C00184E3014C105C6D00005074070001F014000000001C0514C0002C00014070AC0004C050001101C0B0140D094290EC050F4A700000) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert15060 : Covered 15060 15124 :=
  coverBatch (start := 15060) (n := 64) (code := 0x140001C13034050000005C070140B0009525C0501C0D000AD0141102C070740520C0000025014172240B0A4053BC0704400014130000D01C050000043400014070001D05C050343D01C530140007C67) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert15124 : Covered 15124 15188 :=
  coverBatch (start := 15124) (n := 64) (code := 0x502C8B0AC0D014A301C0011C050000B000070142F034001640501C0002C11014000000713C0534C0004C0B01400000250000504407034000141D0ECB501C050A4130F400014070001107C0500000) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert15188 : Covered 15188 15252 :=
  coverBatch (start := 15188) (n := 64) (code := 0x1C000140002C000340504C4300000014C501C0B0000505C0D000070146B1840002C0501C111FC35014002540729C0519C00000170143B0000D0440502C070003D0146D0000001C050340B0000001407) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert15252 : Covered 15252 15316 :=
  coverBatch (start := 15252) (n := 64) (code := 0x5C13000050002B01C0D014000000010C0522C650440B0140001C710940511C1F00007014000BC004940501C1D000C70140B0000728C0500107034290140002C00394050000707C610140D13C0B01C05) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert15316 : Covered 15316 15380 :=
  coverBatch (start := 15316) (n := 64) (code := 0x74491AC11014071640002C050000001C130144300000000050440D0001F0140001C2B05C0502C4704C07014003EC112D40501C0B0009D0143D00007000052241302C00014950000007405034070D40B) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert15380 : Covered 15380 15444 :=
  coverBatch (start := 15380) (n := 64) (code := 0x1429000F101C0504C110000D0140700000000050000001C000140B0341D04405184C10EC000145901C17000053A40011C07014110940B04C0501C000342B014350740702C0505C00044000140D00013) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert15444 : Covered 15444 15508 :=
  coverBatch (start := 15444) (n := 64) (code := 0x50000700000014530000001C0502CA3000170140704C1F000050000B01C6501400044E3000050000002C830141301C3D0D4050000031C07014000000D07C0501C0000071015192FC070A40503400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert15508 : Covered 15508 15572 :=
  coverBatch (start := 15508) (n := 64) (code := 0x140B0000000005274070000D0140002C1101C050EC9705C00014070340B14C051243501C00014000000002C05000000744F0141701C000000507C110340701400000000BC0501C001B4000140D) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert15572 : Covered 15572 15625 :=
  coverBatch (start := 15572) (n := 53) (code := 0xDF01C110141302CD300005000000000D0142901C0B16405044000000701400034AD02C0501CB33EC000141D09407124050BC71000130140014C1F0000502C07034F1) (by decide +kernel)
theorem group4 : Covered 12500 15625 :=
  (((((cert12500.join (cert12564.join cert12628)).join (cert12692.join (cert12756.join cert12820))).join ((cert12884.join (cert12948.join cert13012)).join (cert13076.join (cert13140.join cert13204)))).join (((cert13268.join (cert13332.join cert13396)).join (cert13460.join (cert13524.join cert13588))).join ((cert13652.join (cert13716.join cert13780)).join (cert13844.join (cert13908.join cert13972))))).join ((((cert14036.join (cert14100.join cert14164)).join (cert14228.join (cert14292.join cert14356))).join ((cert14420.join (cert14484.join cert14548)).join (cert14612.join (cert14676.join cert14740)))).join (((cert14804.join (cert14868.join cert14932)).join (cert14996.join (cert15060.join cert15124))).join ((cert15188.join (cert15252.join cert15316)).join ((cert15380.join cert15444).join (cert15508.join cert15572))))))

end CubicPacked320

end

section

namespace CubicPacked320
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert15625 : Covered 15625 15689 :=
  coverBatch (start := 15625) (n := 64) (code := 0x14000A44F01C0511C0B04C0001407000671AC050001101C250150D0000003405000130000B0140001C2F044050000D0000701417000292540501D0F274000140B1B407000050944922C000140002C0D) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert15689 : Covered 15689 15753 :=
  coverBatch (start := 15689) (n := 64) (code := 0x5C050000704400014351840B01C05034470EC000140713C0002C0507C1701C0D014B500025404050001D000000147F01C130000502C0010C0701400000000000501C0B000110146B04C070D4050742F) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert15753 : Covered 15753 15817 :=
  coverBatch (start := 15753) (n := 64) (code := 0x2C00014000001700005044070000B0140D1640001C052B46507C0001407224110340505D1901C000140B0003D34C050A40D304610140001C000BC050003500007014000000B0740501C113BC000142B) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert15817 : Covered 15817 15881 :=
  coverBatch (start := 15817) (n := 64) (code := 0x702C050EC8B04C000140005C49044050340700000014000001D01C0502C130000D01407000000F4050000B01CFB01459034000AC0504C0002C000141F01C00000050008305C07014000000000005) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert15881 : Covered 15881 15945 :=
  coverBatch (start := 15881) (n := 64) (code := 0x1CE9034BF014C70000700005184A70BC000140B0440004C0512407094000140002C3501C050013300011014070000B05C050000D01C000140038C1F02C0504400000430140001C000EC050001743C07) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert15945 : Covered 15945 16009 :=
  coverBatch (start := 15945) (n := 64) (code := 0x14A319C0D14C0501C000001D014130000707C050340B000000140025400000050F40702C0D015010940001C05000110740B0140703417314053940001C13014290003B0440510C0020C6D0140B01C00) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert16009 : Covered 16009 16073 :=
  coverBatch (start := 16009) (n := 64) (code := 0x505C1D034070141102CDF4540501C0013C000140D00007000050AC1304417014000A40002C050740700000014001240001C0504C0D000000140705C0029C0502C0001C710140004443000050000B) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert16073 : Covered 16073 16137 :=
  coverBatch (start := 16073) (n := 64) (code := 0x2B0140001C0D000050BC0002C07015070002504C0501C000F40B0140000007074050444F05C0D014F11FC1328C05000071B41F0140B0341101C0500000164000140702C1D0000525C0001C8301400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert16137 : Covered 16137 16201 :=
  coverBatch (start := 16137) (n := 64) (code := 0xB2CC05000000349D0141301C0002C050001119C070140D074000000501C254940001400000070340502C170D46B0141F1C4003040513C0700013014110008901C050000002C00014070005309405) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert16201 : Covered 16201 16265 :=
  coverBatch (start := 16201) (n := 64) (code := 0xA44301C0B0140007C0D0000534C590010F0140001C174CC05034134DC070140B000000000501C004040D0142502C0722C0504C290001D0142B0340B000050000700011014670000001C050000000017) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert16265 : Covered 16265 16329 :=
  coverBatch (start := 16265) (n := 64) (code := 0x14070000007C05044A301C000143D1940004C0502C970A4C70140D01C110AC053BC0B0EC0701515000130340501C1D02C000140000007000050000D0000B0142F04CB30000500007000290140000000) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert16329 : Covered 16329 16393 :=
  coverBatch (start := 16329) (n := 64) (code := 0x1C050742B05C00014070F40D0440511C0001D190140002CE941C050343B000000141101C0B19C051FC1F0BC070151B0000002C0501CC104413014610340705C0538C0031425014000006B0740502C07) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert16393 : Covered 16393 16457 :=
  coverBatch (start := 16393) (n := 64) (code := 0x4C00014830003D01C050000B034000140704400000050EC1301C950140D0001D00005094D30000B0140001C000340504C0025C0701400000350000501C0D000000140B0740739405000004340001525) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert16457 : Covered 16457 16521 :=
  coverBatch (start := 16457) (n := 64) (code := 0x2C110F4050AC072B4DF014000000B01C0505C0018400014070000002C050340001C000141F00013000050D4110000D0140001C000000502C000000701400034000440501C0B000000147105C0700005) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert16521 : Covered 16521 16585 :=
  coverBatch (start := 16521) (n := 64) (code := 0x2C000141120C000A405000070340B0153910C0001C050000004435014070AC1F1B4050BC0001C470140B00049034050000005C130140001C59094050000D454070144F0440B07C0501C0004C97) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert16585 : Covered 16585 16649 :=
  coverBatch (start := 16585) (n := 64) (code := 0x14170000702C050001D00011014000D40D224050000700043014253ECE301C0502D0714C0001407000000000504C0B01C0D01400000111C4051241702C00014AD01C000000507C3D09407014000ECBF) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert16649 : Covered 16649 16713 :=
  coverBatch (start := 16649) (n := 64) (code := 0x46C0501C29000000148B1640704C0500011034000140B184670000510C07000000140D02C1301C05194C7000000140737C0B034050002F01C000141104C0002C0505C0D07C490143B01C1D1AC0500095) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert16713 : Covered 16713 16777 :=
  coverBatch (start := 16713) (n := 64) (code := 0x440701413094000AC0501D0D000170140029C07000050000B0001F01489074430BC050340702C00014590440001C05000000000B01407000C10000528C2B01C110141D034003BC0519C9D04C000140B) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert16777 : Covered 16777 16841 :=
  coverBatch (start := 16777) (n := 64) (code := 0x1C0014C0504465000070142F02C0020C0501C13034000141F0000700005000B5000000140D0000002C0504C0713CE9014170000001C05000000001D0140707C253C40502C0D01C00014000004705C05) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert16841 : Covered 16841 16905 :=
  coverBatch (start := 16841) (n := 64) (code := 0xB000D30140001C2B044050000002C07014000A40D0000501C170000B01411000071FC0503443224670146D000000000531C070440D0140B04C0001C050AC4F000A70140702C29000050002501C00) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert16905 : Covered 16905 16969 :=
  coverBatch (start := 16905) (n := 64) (code := 0x14133940B11C0507400000000140001C0002C050000003407014000BC002740501D1B000110140D000070940502C3B00013014000F400034050440700017014000006101C050000D02C000140700011) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert16969 : Covered 16969 17033 :=
  coverBatch (start := 16969) (n := 64) (code := 0x740513C0001C0B0142505C0000005000132D4650140001C0D0000543400000070140B0001D0000501C11001010144302C07000050000007C0D014000000B044050A40705C00014000345301C0500000) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert17033 : Covered 17033 17097 :=
  coverBatch (start := 17033) (n := 64) (code := 0xB30140725C0004C050012501C1F014173A4000000502C00034000141D01C130000529C0B0AC070140D0002F05C0501C0002C350140004C07034051C4000000B0149D0440000005000070006D01413) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert17097 : Covered 17097 17161 :=
  coverBatch (start := 17097) (n := 64) (code := 0x1C05000590A41101407000003EC0514C0001C1D0140002C0D0EC05044471FC250140001C0B13C050340037C07014E507C1102C0501C490740D01400224070AC050006104C00015370340025405) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert17161 : Covered 17161 17225 :=
  coverBatch (start := 17161) (n := 64) (code := 0x2C07000B5014000001F01C053140B00000014070003B000050008301C1701465464970440504C2B11C0B0140D01C2507C05074001B4070141105C4F0340501C8B2CC000140B00007000052FC0D04400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert17225 : Covered 17225 17289 :=
  coverBatch (start := 17225) (n := 64) (code := 0x142902CA704C05000070D400014000EC0B01C05000002746B014073BC0D02C050003D01C000142F04400074050340000047014D301C000000502C25000070141714C2B31C0501C0B000890141303407) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert17289 : Covered 17289 17353 :=
  coverBatch (start := 17289) (n := 64) (code := 0x38C050441F02C000143B0010F05C05000070BC0B014001C41101C053C46D034000140707400000050AC1701C130140B000AD0000500000000000140001C000340510C1104C070141D0000B0A40501C0D) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert17353 : Covered 17353 17417 :=
  coverBatch (start := 17353) (n := 64) (code := 0x1F014DF0000702C05124130002B0144F0001716405000070003D014111FC0D01C0502C0009400014070006519C050340B01C00014000BC000000541C0002C0D0144701C4300005000BF28C070141F) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert17417 : Covered 17417 17481 :=
  coverBatch (start := 17417) (n := 64) (code := 0x340004C0501C00000000140004407000050A400074490140B05C130000500007034110140002C0001C0500000000000140704C0B000050441D01C00014004DD1902C05000290EC000141301C1100005) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert17481 : Covered 17481 17545 :=
  coverBatch (start := 17481) (n := 64) (code := 0xD05C07014EF4F4001940501C670AC250143D00007000052B40B0007F014171240D07C050000702C13014E30010101C05034000000B0140700000044050943B01C0D0142B0002F000050004300000) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert17545 : Covered 17545 17609 :=
  coverBatch (start := 17545) (n := 64) (code := 0x140B01C47074050D413000070140002C890000501CA704400014000000743C0504C0003400014A30001D02C0500007000000140D0000001C050EC00000E501407044170340502C1F01C350149507400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert17609 : Covered 17609 17673 :=
  coverBatch (start := 17609) (n := 64) (code := 0x4C053EC0B000110140001C3D11C0505C2B02C07014000001322C0501C2F07C0B0141D184071B40525C25000170147104C110000503407124000140B0D40001C05000000000D0140702C00000050006B) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert17673 : Covered 17673 17737 :=
  coverBatch (start := 17673) (n := 64) (code := 0x1CAD014430340B0940545411000000140001CD302C05194530000701400000670440501C0003413014832D4070EC0502C0005C9D0140D00029000050000704C000141F0000001C050000002C6101407) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert17737 : Covered 17737 17801 :=
  coverBatch (start := 17737) (n := 64) (code := 0x28C050000D01C0B014E90006D464050AC1D095330140001C7F05C0504CC50D4070140B0440D0000501C000BC000140002C071AC050341700011014000000B00005000073C40D014000010D01C05) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert17801 : Covered 17801 17865 :=
  coverBatch (start := 17801) (n := 64) (code := 0x44DF0013D0140703400000050000001C59014350001107C0502C00394000140001C17000051840B034070140004C000740501C0002C000140D2B4070000505C110000B014131B453034050000700025) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert17865 : Covered 17865 17929 :=
  coverBatch (start := 17865) (n := 64) (code := 0x14000BC1D01C052740D000170140710C000000507C2901C000141102CB5000050000019413014A701C0B34C05094A3044070140022C0002C0501C1F04C2F014C10000713C05494350A40D0141D41C61) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert17929 : Covered 17929 17993 :=
  coverBatch (start := 17929) (n := 64) (code := 0x2CC0502C0700000014000342501C0514C0B05C4301407000000000504C0001C110140000115314050BC000340B0141701C832240504400000070140D000003A40501C000001D0140B000070340500059) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert17993 : Covered 17993 18057 :=
  coverBatch (start := 17993) (n := 64) (code := 0x1AC650140002C4F00005000070003B0140019C0B01C0510C1707400014070004902C050001101C530140004C0D0000500101000F10141F01C000440502C1D0000701413000000940501C0B2540D01411) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert18057 : Covered 18057 18121 :=
  coverBatch (start := 18057) (n := 64) (code := 0x7000054CC0002D1B01400034002D405074070440B0140013C4301C0505C0000013014070A4004DC051240001C970140B0001F20C054E42F04C170140D01CB33040543C003EC07014470000B03405) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert18121 : Covered 18121 18185 :=
  coverBatch (start := 18121) (n := 64) (code := 0x1C13094110140005C0702C050000D00035014000002B1FC050440700000014000000001C0502C0000000014070000D000050000B01C49014000F4000A4050340002C00014BF01C0004C050AC0000007) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert18185 : Covered 18185 18249 :=
  coverBatch (start := 18185) (n := 64) (code := 0x1400074000000501C112B400014170340700005000953BC000140B1AC00044051C40719D250141D02C0001C050001F0342B014070000B000050000001C250140D1240002C0500017044000140001CDF) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert18249 : Covered 18249 18313 :=
  coverBatch (start := 18249) (n := 64) (code := 0x34050A40007C0701400000471640501C0D000000147F0AC07000050940B14C13014000440010C053940702C1F014002CC0D01C050002904C0B01407194000EC05034C101C0001400000250000504413) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert18313 : Covered 18313 18377 :=
  coverBatch (start := 18313) (n := 64) (code := 0xD0140B01C000000534C00000070140002C1111C0501C1D0A4170150D0BC07000050009D000000141F46C5902C0525407034000145305C3B01C0507411000FB014072FD3304C0502C0001C2901400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert18377 : Covered 18377 18441 :=
  coverBatch (start := 18377) (n := 64) (code := 0x7C00034050000B1242F0140001C130000528C0D02C070141129C650D40501C6D05C0B0140004C07000050F40004539014000EC0D074051AC07000E30140B0000001C0503400000000140702D3D07C05) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert18441 : Covered 18441 18505 :=
  coverBatch (start := 18441) (n := 64) (code := 0xEF01C0D014000440B05C050003541C000142501C0002C050000022C07014B3000000000501C1731C000143B074070000502C2B0340001400000000000500007094000140D0A41101C0507C1302C00) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert18505 : Covered 18505 18569 :=
  coverBatch (start := 18505) (n := 64) (code := 0x140749400034051B51501C0B014F1224170000504C0D000000145901C6B12405000110F4070140B000292B40501C47000000150102C070440513C00000A3014000000B04C050340707C17014110942B) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert18569 : Covered 18569 18633 :=
  coverBatch (start := 18569) (n := 64) (code := 0x1C050002F0000D01407000130A4050000001C0001400034000000502D190741F0140001C00000050000B0000701400184000000501CB502C4301413044070BC050001D20C0B0140D000000000500007) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert18633 : Covered 18633 18697 :=
  coverBatch (start := 18633) (n := 64) (code := 0x5C11014000000001C050940000000014071FC00254050440D01C130141702C00000050A4001C4350142F01C0B00005000C704C07014000000D02C0501C00000470140007C070000503413000DF01400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert18697 : Covered 18697 18750 :=
  coverBatch (start := 18697) (n := 53) (code := 0x2B25C000140B01C000340500000000070141302C2F0000501C0D07C110140000007000050013919C6D014A70000002C0504407074E50148B1AC0D01C05000C505C13) (by decide +kernel)
theorem group5 : Covered 15625 18750 :=
  (((((cert15625.join (cert15689.join cert15753)).join (cert15817.join (cert15881.join cert15945))).join ((cert16009.join (cert16073.join cert16137)).join (cert16201.join (cert16265.join cert16329)))).join (((cert16393.join (cert16457.join cert16521)).join (cert16585.join (cert16649.join cert16713))).join ((cert16777.join (cert16841.join cert16905)).join (cert16969.join (cert17033.join cert17097))))).join ((((cert17161.join (cert17225.join cert17289)).join (cert17353.join (cert17417.join cert17481))).join ((cert17545.join (cert17609.join cert17673)).join (cert17737.join (cert17801.join cert17865)))).join (((cert17929.join (cert17993.join cert18057)).join (cert18121.join (cert18185.join cert18249))).join ((cert18313.join (cert18377.join cert18441)).join ((cert18505.join cert18569).join (cert18633.join cert18697))))))

end CubicPacked320

end

section

namespace CubicPacked320
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert18750 : Covered 18750 18814 :=
  coverBatch (start := 18750) (n := 64) (code := 0x14070941120C0502CF101C000140000000000050000B04C0D0141701C001FC051C43D02C07014000342B0A40501C1113C0B014890000705C05074002540001461195010440504C07034000140B0009D) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert18814 : Covered 18814 18878 :=
  coverBatch (start := 18814) (n := 64) (code := 0x1C0500017000000140702C352CC050940001C00014670000B0340500000044000140001C0002C050000D0000701400000000740501C000000001400000070000502C4F0002B014C70440D434050D407) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert18878 : Covered 18878 18942 :=
  coverBatch (start := 18878) (n := 64) (code := 0x38C00014C104C1D01C050340002C110140700000124050004701C0B014130006507C050442900017014E901D1B00005000DF000070140B0001143C0501C00224350140002C0719C0500025034130141D) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert18942 : Covered 18942 19006 :=
  coverBatch (start := 18942) (n := 64) (code := 0xB3140513C070A4430140D0000001C051AC1104C0001407000000340507C4901C0001459000000440502C0D05D070140001C00000050000B0000701411000000000501C1F02C1D014171C40719405) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert19006 : Covered 19006 19070 :=
  coverBatch (start := 19006) (n := 64) (code := 0x3B0440B014250000000005034070008B0143D4DC0001C05000000740D014070000004C050006701C470142B02CA30000500017094000140001C0B000051B41D2B407014000006B02C0501C0003400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert19070 : Covered 19070 19134 :=
  coverBatch (start := 19070) (n := 64) (code := 0x142904C073040504400000000140D0F4430AC0502C070D42F014131841101C052540B00000014070005313C050000D01C00014000A4490000505CFB0000B0141F01C00000050001100007014BF0000D) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert19134 : Covered 19134 19198 :=
  coverBatch (start := 19134) (n := 64) (code := 0x501C00000170140B52C07044050348304C590149702C29464050000722C0D0141105C0B01C050001300000014070341D02C050000001C00014472CC1F0EC0504C00000610140001C000A40502CE5) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert19198 : Covered 19198 19262 :=
  coverBatch (start := 19198) (n := 64) (code := 0x340701400074000F40501C0B05C000140D0440707C050004302C00014000000003405000071C40B0141729C2501C050000D164F10140741C13000050443501C000140B11C0005C050AC000004901400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert19262 : Covered 19262 19326 :=
  coverBatch (start := 19262) (n := 64) (code := 0x1C0D00005000C100007014000000B1B40501C1720C00014131FC0702C05184000000D014000000000005000070002B014000340001C0502C1F000000140700000044050000B01C13014002FC170BC05) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert19326 : Covered 19326 19390 :=
  coverBatch (start := 19326) (n := 64) (code := 0xF45902C000141101D37000052D40004C070140D0AD150940501C1D044000144314C0703405000130A4000140B000DF00005000073EC170142F02C0001C0504CE900000014070440B1AC054943D01D3D) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert19390 : Covered 19390 19454 :=
  coverBatch (start := 19390) (n := 64) (code := 0x140005C0D02C05000003BC110140001C002B4050340019407014004340004C0501C000940D0140000007000053940B0AC000141F034110740522C0702C000149D0000001C05000000F40B0140704C97) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert19454 : Covered 19454 19518 :=
  coverBatch (start := 19454) (n := 64) (code := 0x1C4050000001C350141707C1D0000543C1131C000140B01D4B0000522400124070142902C000340501C00001510146B07407000050000D0004F014110000002C050000700013014000BCBF01C05000B5) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert19518 : Covered 19518 19582 :=
  coverBatch (start := 19518) (n := 64) (code := 0x4400014070A40D07C0502C0001C250140028C00000050340B0EC000140001C95000050001302C0701449044170000501C2B0000B01400034070000504C710001101400000004040505C0713C1D0140B) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert19582 : Covered 19582 19646 :=
  coverBatch (start := 19582) (n := 64) (code := 0x1C05044D3034000140702C00164054CC3B01C170140D0000B04C050BC47074000140001C8902C050001F0D4070140005C131240501C0D000000143D000070000502C11000000140004C2B4DC05) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert19646 : Covered 19646 19710 :=
  coverBatch (start := 19646) (n := 64) (code := 0x707C00014000000D01C050EC4F02C00014070007F00005034C701C0B0141100000184050002511C0D0150D01C5914C050A400044070140B034000000501C492D4130140002C072FC054F40000000) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert19710 : Covered 19710 19774 :=
  coverBatch (start := 19710) (n := 64) (code := 0x14650000B05C0546407034B3014F10440001C05000290002B01407314A70000513C1301C110141F000000340502C2F000470142501C1D000050440B19C070140046C000000501C5302C000146107C07) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert19774 : Covered 19774 19838 :=
  coverBatch (start := 19774) (n := 64) (code := 0xEC05000350000B014000740D0000538C0709400014000007101C050340034C000140720C1F52C0505C1101C0D0141D02C130F405000000006D0140001C0B0440554400000070150104C3B02C0501C00) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert19838 : Covered 19838 19902 :=
  coverBatch (start := 19838) (n := 64) (code := 0x1411000070000530400034000141305C8B0000502C07044000140D0940001C0531C0B1841D0140700000034053BC0001CB50140000035394050000D0BC0B0142901C0013C0507D1505C070142B) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert19902 : Covered 19902 19966 :=
  coverBatch (start := 19902) (n := 64) (code := 0x1330000501C0004C110140B27407000051247F0006B0141702CAD00005034071B4C5014000A40B01C05094000000D014070001102C0504C0001C000143B0340010C050740007C000140001C0019C05) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert19966 : Covered 19966 20030 :=
  coverBatch (start := 19966) (n := 64) (code := 0x2C170000701400494250000501C0B03539014000BC0704C050002B02C1F0140D22C0004405000070000B014000001301C050000043CD301407000170740514C0D01C710140B04D3D224051AC000442F) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert20030 : Covered 20030 20094 :=
  coverBatch (start := 20030) (n := 64) (code := 0x150701C470000505C6D00007014130D40B1FC0501C25000000141F13C0702C05034970F417014000440020C05000070000D014000742B01C0502CB3000110140703400094052FC0B01C000140000000) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert20094 : Covered 20094 20158 :=
  coverBatch (start := 20094) (n := 64) (code := 0x50440002C530141D01C0011C05000000340701400000110000501C130003D0140D00007000053140005C000140B1C46B0340504C07000950140002C0001C051B40D0D400014070000B0000500000) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert20158 : Covered 20158 20222 :=
  coverBatch (start := 20158) (n := 64) (code := 0x1C1D014890015102C0500000000000147F01C0D04C05000000A4070141114D5B28C0501C3B074000140000007000050000B0440D014350ACF10000507C0702C00014000340001C051941D0000B01407) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert20222 : Covered 20222 20286 :=
  coverBatch (start := 20222) (n := 64) (code := 0x10C00000052740001C00014130440029C050001F034000140B01C170000507400000070140D02C000D40501C00000000140000007034050440007C13014000006702C05000074650F014490001101C05) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert20286 : Covered 20286 20350 :=
  coverBatch (start := 20286) (n := 64) (code := 0x4C17014074E40041C0502C0001C1F014290F40D074050940B000E90142F01C00000050341102C0701400000C50000501C0046C0B0142B000070440500000000000140003425000050000714C00) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert20350 : Covered 20350 20414 :=
  coverBatch (start := 20350) (n := 64) (code := 0x140B0006101C0510C0005C970140702C3D04C050000001C00014003EC0B0AC0519C00000000140D01C1302C050000011C070141D07C000340501C0000000014A70440705C0502C0D0008B0140000035) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert20414 : Covered 20414 20478 :=
  coverBatch (start := 20414) (n := 64) (code := 0x50000719411014132D41F01C050001702C00014070000D000050449501C0B014002B4003C4050344F0001D0151501C1107C0500083000070140B000C70000501CE32FC000147102C070000500000) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert20478 : Covered 20478 20542 :=
  coverBatch (start := 20478) (n := 64) (code := 0x4C67014000EC0B164050000743400014250000001C0505C130342F014070002B044050A41D01C000140D0000014C0502D33000170141101C000340513C0B0940701400574000000501C0D02C000143B) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert20542 : Covered 20542 20606 :=
  coverBatch (start := 20542) (n := 64) (code := 0x5C07000050AC1F22C0B014001FC0004C0500007495190146B0000D01C050000029C000140704413000050353701C000140002C001C4052540005C0D0140001C0B07405000530000701447034B502C05) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert20606 : Covered 20606 20670 :=
  coverBatch (start := 20606) (n := 64) (code := 0x1C3D0001F01413000072CC050000030400014000001110C0502C0703429014000AC0001C050000B000250140734C00184051240001C13014000740003405000110000B0149701C00000050000D04C07) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert20670 : Covered 20670 20734 :=
  coverBatch (start := 20670) (n := 64) (code := 0x141F11CA30440501C000D47F0140B0000713C0500013000000141102C0D38C050000700000014DF07C0B01C050340004489014070002502C05000C501C0D01465000000000505C004543D0143501C1F) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert20734 : Covered 20734 20798 :=
  coverBatch (start := 20734) (n := 64) (code := 0xBC0502C0000007014610444704C0501C0B00017014590A407000050010D02C110142B0001307C05000070740B0140D05C0001C050443B000000140704C00034050002501C000140B12411000050000D) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert20798 : Covered 20798 20862 :=
  coverBatch (start := 20798) (n := 64) (code := 0x141301C000AC051FC0000007014C125C0B11C0501C0005C000150F1940702C05074110BC00014003BC000A40503407184130141713C0001C0502C2B0000D01407000D3274050000B01D0101411) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert20862 : Covered 20862 20926 :=
  coverBatch (start := 20862) (n := 64) (code := 0x340005C050000002C000140001C003EC0500013044070155D1AC000740501C17034000146710C0746C0504C00094000140B29C0000005000070006D0140002C1D01C050A4004E41F014070BC0B37C05) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert20926 : Covered 20926 20990 :=
  coverBatch (start := 20926) (n := 64) (code := 0x3C40D01C11014000001702C0500000124000140001C35000050440000007014000000D0EC0501C2900043014AD00007000050340B0002F0141D04C3D4F4050AC0702C0D0141F0008901C05000000000B) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert20990 : Covered 20990 21054 :=
  coverBatch (start := 20990) (n := 64) (code := 0x14070340019C050D41101CA30140005C0030405000003A4250140B01C3B044050BC00034070140002C001940501C47000130140D184070F4051C40000029014BF0001F02C0509407044350140000000) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert21054 : Covered 21054 21118 :=
  coverBatch (start := 21054) (n := 64) (code := 0x1C050000D07400014070AC2F34C0502C1301CA7014170EC0007C050000B0004F0140001C0D1240504C1D02C070140043C4305C0501C6711C0B014000D40722C05000590000D014C520C0025C0504407) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert21118 : Covered 21118 21182 :=
  coverBatch (start := 21118) (n := 64) (code := 0x140B0340001C050006D52C610140702C112B40507C0001C00014000000B494052D4DF03471014B301C0002C050F42513C070140D04C170000501C112744701400000070340502D1B14C0001413) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert21182 : Covered 21182 21246 :=
  coverBatch (start := 21182) (n := 64) (code := 0x254000440505C07000000142B0000001C05164C102D37014070001D0BC050000001C0B014000000D000050003D044130140001C0056C0503443000070140B05C000AC0501C4F04C0D014E902C070A405) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert21246 : Covered 21246 21310 :=
  coverBatch (start := 21246) (n := 64) (code := 0x3B0142F0340B0000500007394C70141D1C40001C05000000941101407000000000504C2B01C0001400454000000502C00000000140D01C0010C050000B0BC0701417000110340501CAD02C00) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert21310 : Covered 21310 21374 :=
  coverBatch (start := 21310) (n := 64) (code := 0x14470000704C0513C0D0000B0140007C6105C050A40700000014950001301C05000110003D014070940D14C0541C1701C000140002C1F0440503400000000144301C0B0000500029000070141100101) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert21374 : Covered 21374 21438 :=
  coverBatch (start := 21374) (n := 64) (code := 0x2C0501C1D00025014000340707C050000004400014000BC172240502C070000001400464A701C050740B0341301407000000000505C6B01C000140D044BF000050EC5304C0B0140001C000340500125) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert21438 : Covered 21438 21502 :=
  coverBatch (start := 21438) (n := 64) (code := 0x4CC070147F000000000501C0D000290140B000071B4050440031D4B0143D02C590740504C0700000014000000B01C050001F00000014072740002C05034E501C00014000AC1D00005000000000D01400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert21502 : Covered 21502 21566 :=
  coverBatch (start := 21502) (n := 64) (code := 0x1C0004C0502C1105C0701551034000000501C0B000000148B07407044050D42502C65014170002F00005000070340B0141104C0001C0500000000EF014071644F05C050000001D150140B10C6D03405) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert21566 : Covered 21566 21630 :=
  coverBatch (start := 21566) (n := 64) (code := 0x971FC000155B01C00000050000D0AC07014000000B0000501C0000000015610440702C0500000000130141F38C0D00005000074F4110140019C2901C0502C0004C000140700017000050440B01C0D) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert21630 : Covered 21630 21694 :=
  coverBatch (start := 21630) (n := 64) (code := 0x146B07C0043C0520C1302C9D0145901C110F40505C0000007014A3000AD0A40501CC700000014000EC070AC0511C1D034170140B1B4000BC0514C07000000140D02D1901C05000002CCB50140705C0B) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert21694 : Covered 21694 21758 :=
  coverBatch (start := 21694) (n := 64) (code := 0x3405074D301C00014003140002C050000D000000141101C131C4053940025C070142F000000000501C00044000146504C07000050A40B05C00014490011B000050340702C25014130000001C0507C00) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert21758 : Covered 21758 21822 :=
  coverBatch (start := 21758) (n := 64) (code := 0xB0140704443000050F48301C0001400034000000530429254110140B01C1D05C050941F3BC070143502C2B0000501C000348B0140000007000050001704C000140D0741102C0537C0707C5901537) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert21822 : Covered 21822 21875 :=
  coverBatch (start := 21822) (n := 53) (code := 0x7F09407014AD04C0038C0501C65434000140B034070EC0507453000350141302D5107C050000705C00014C74E40B01C050002F03411014072CC0002C050010701C00) (by decide +kernel)
theorem group6 : Covered 18750 21875 :=
  (((((cert18750.join (cert18814.join cert18878)).join (cert18942.join (cert19006.join cert19070))).join ((cert19134.join (cert19198.join cert19262)).join (cert19326.join (cert19390.join cert19454)))).join (((cert19518.join (cert19582.join cert19646)).join (cert19710.join (cert19774.join cert19838))).join ((cert19902.join (cert19966.join cert20030)).join (cert20094.join (cert20158.join cert20222))))).join ((((cert20286.join (cert20350.join cert20414)).join (cert20478.join (cert20542.join cert20606))).join ((cert20670.join (cert20734.join cert20798)).join (cert20862.join (cert20926.join cert20990)))).join (((cert21054.join (cert21118.join cert21182)).join (cert21246.join (cert21310.join cert21374))).join ((cert21438.join (cert21502.join cert21566)).join ((cert21630.join cert21694).join (cert21758.join cert21822))))))

end CubicPacked320

end

section

namespace CubicPacked320
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert21875 : Covered 21875 21939 :=
  coverBatch (start := 21875) (n := 64) (code := 0x140D000FB0AC0504400000130140001C3D0340502C0000007014000941105C0501C0B04CA701400000070BC0507C0002C00014000015B0000519C070000B014002540D01C050001119425014070008B) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert21939 : Covered 21939 22003 :=
  coverBatch (start := 21939) (n := 64) (code := 0x50341F01D610140B0004F044050006B2740D0142F01D67000050000000007014110340B3040501C0007C000140028C0702C0500029044000141D000000000505C0703400014BF1641301C0502C61) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert22003 : Covered 22003 22067 :=
  coverBatch (start := 22003) (n := 64) (code := 0xBC1F0140700025000050000B01C170143B044000340511C0002C670151B01C0020C0510C0D124070141305C0037C0501C000001D014B30000700005045331C4000140B0000D1AC0500007000290141F) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert22067 : Covered 22067 22131 :=
  coverBatch (start := 22067) (n := 64) (code := 0x2C1101C0503400074130140722C0B224050002501C0D014590000002C0514C4704C2B014C501C43184050001100007014170006D0D40501C134540001400000070440552C0B034000140019C1F05C05) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert22131 : Covered 22131 22195 :=
  coverBatch (start := 22131) (n := 64) (code := 0x4C0702C3B0140D0AC0001C05000000000B0140700000034050001701C00014250000007C050000D11C000140B01C0004C0525CAD3A4070150F02C001240501C00000000140004407074050BC0009400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert22195 : Covered 22195 22259 :=
  coverBatch (start := 22195) (n := 64) (code := 0x14610001702C05034071FC110140004C0001C05000000000D014071B41D0000502C0001C000141303429000050000B000470146501C11000050013D02C0701400074000000501C1F0340B0140014C07) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert22259 : Covered 22259 22323 :=
  coverBatch (start := 22259) (n := 64) (code := 0x5000DF000130140D05C350A405000071AC000140B5740001C050000004C000140702C000440520C0D01C00014005840B10C050001328C250141101C0002C050EC0005C070152559C0D0000501C97) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert22323 : Covered 22323 22387 :=
  coverBatch (start := 22323) (n := 64) (code := 0x44000146D000070000502C2F19C1D0141719400000050940713C0D014000000001C050A42B02C00014070340004C050000001C0B014430000000005434F1000110141F01C130BC0500017034070140B) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert22387 : Covered 22387 22451 :=
  coverBatch (start := 22387) (n := 64) (code := 0x501C1D000000140D02C070000540400394B3014E907C0B03405000072D400014130000001C050740D14C9D014070D4170EC050000001C00014670F41F0000502C114DC000140001C0D00005) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert22451 : Covered 22451 22515 :=
  coverBatch (start := 22451) (n := 64) (code := 0x5C0B31C07014001FC000440501C0002C00014A30000707C051240004C0B0141100000074050AC074E400014000343B01C05000130448B0140705C3D0000513C0001C000145302C1D0000504C0003400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert22515 : Covered 22515 22579 :=
  coverBatch (start := 22515) (n := 64) (code := 0x140001C0B0000500151254070140D0440002C0501C000D40001400074070340534C0005C11014000ECC104C0502C0720C00014290000001C050440B09400014070AC132FC05000A701C00014000000D) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert22579 : Covered 22579 22643 :=
  coverBatch (start := 22579) (n := 64) (code := 0x5274002CC0B0143501C0005C050351B07C07014000A4000000501C000000D0140B0000749405000113C42F0140002C7100005000070001D0155D2240B01C053ECE522C43014070942902C0500067) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert22643 : Covered 22643 22707 :=
  coverBatch (start := 22643) (n := 64) (code := 0x1C13014110000000005000C7074000140D01C1713C0502C000440701533454000340501C0B0002501567000070A40505C0D02C830141F31400000052B4070000B0142B0440001C0504C000001701407) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert22707 : Covered 22707 22771 :=
  coverBatch (start := 22707) (n := 64) (code := 0xD164050740001C110140B07D0F00005034000003B0140001C000000504400000070140038C0B04C0501C3D000EF014000340702C05000D3001370140000013000050A40712489014000004301C05) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert22771 : Covered 22771 22835 :=
  coverBatch (start := 22771) (n := 64) (code := 0x2C8B034000140704C6107C050000B01C000140D0000000005000A302C000141301C1D03405000290F407014004646B0000501C0D000000141113C0705C0525425000000140B07400000050000704413) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert22835 : Covered 22835 22899 :=
  coverBatch (start := 22835) (n := 64) (code := 0x144902C0D01C0507C170A471014070000B0BC050340001CF10141D0000002C05394000000D0140001C2B000051B41311C070153D034000000501CFB0001101400164070000504C0B000000142500000) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert22899 : Covered 22899 22963 :=
  coverBatch (start := 22899) (n := 64) (code := 0x50440702C35014A70000001C0505C000000B01407000110000514C0001D0701497000000340537C00094170140B01C00000052CC0D074070148302C130000501C110002B014B505C0756C0500000) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert22963 : Covered 22963 23027 :=
  coverBatch (start := 22963) (n := 64) (code := 0x34CE30142904C0D02C05000074CC00014590000001C05034493BC00014070000043C0502C0001C0D0141F0AC00000050740B044530140001C00000050000002C0701400000000EC0501C6B0000B01417) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert23027 : Covered 23027 23091 :=
  coverBatch (start := 23027) (n := 64) (code := 0x7C070000500000034000144304489000050000704C250140B0F42901C050009D000110140702C1F034050001301C00014000000B184050440D29C000140001C3B02C0504C000AC070144714C1107C05) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert23091 : Covered 23091 23155 :=
  coverBatch (start := 23091) (n := 64) (code := 0x1C7F0000001400000070000502C0010C00014000003D4E405034070014B014350741701C050001102C0D01407304491AC050BC0001C0B01400034130440505CBF000000141D01C000000507C0000007) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert23155 : Covered 23155 23219 :=
  coverBatch (start := 23155) (n := 64) (code := 0x140B04D1B0000501C00034170146102C070AC050A501044D30140D0000B00005000071C4000140005C0001C0538C254F400014070006D000051240D01C1D01400044832740502C2907C130140001C00) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert23219 : Covered 23219 23283 :=
  coverBatch (start := 23219) (n := 64) (code := 0x1FC054540B00007014000000D0940501C0002C000146B10C0700005034001640B014650000031C05000070A40D014170001101C050001D1840001407034950000504C2F01C490140002CC505C0528C00) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert23283 : Covered 23283 23347 :=
  coverBatch (start := 23283) (n := 64) (code := 0x140001C0B000050741103407014710002B02C0501C17094430140D1B40704405000890003B01400000B50340502C070015D014110001301C050000B2FC000140707CE920C050AC0001C000147F) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert23347 : Covered 23347 23411 :=
  coverBatch (start := 23347) (n := 64) (code := 0x4C17074050003D0000B0156101C0D000050000019C07014130001F4640501C000EC000140B0440725C050D4002B40D0140002C00000050000700011014000340B01C050000000013014070740002C05) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert23411 : Covered 23411 23475 :=
  coverBatch (start := 23411) (n := 64) (code := 0x440001C250146D05CE314C0516539034000156F01C114040502C3B000070140D000430000501C0B000A30140043407034050940002C0001400184290000504C0705C0B0146722C0001C05000001FC3D) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert23475 : Covered 23475 23539 :=
  coverBatch (start := 23475) (n := 64) (code := 0x1407000B3044050000001C000140B0D40D000050EC1F1241D0141101D1504C050345300007014000BC0B05C0501C470440D014000000702C0500071074BF014000344F0000543C07544000140004C00) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert23539 : Covered 23539 23603 :=
  coverBatch (start := 23539) (n := 64) (code := 0x1C0502C000000001407044E5194050000B01C1F014131AC00000050002502C110140D01C0019C053A44300007014003C4170340501C0011C00014894CC07000050000D0D4130140B000110940505C07) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert23603 : Covered 23603 23667 :=
  coverBatch (start := 23603) (n := 64) (code := 0x148B02C0001C050000004C00014070000B000050002901C17014000000002C05034110006D0142501C00074050002B000070143505C2F0440501C0056C470140003407000050000B0A46B01411) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert23667 : Covered 23667 23731 :=
  coverBatch (start := 23667) (n := 64) (code := 0x1D000050000702C00014000001F01C0525C000340B014074DC5904C050000001C000140D074000D40500000000290140B01C13034050004941C070141702C3D0000501C0D2251B0141D04C072B405) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert23731 : Covered 23731 23795 :=
  coverBatch (start := 23731) (n := 64) (code := 0x8300011014000000002C0529C071B400014130940D01C050443559C0001407000000000502C1701C0001400000110000507C0B10C0D0154B01C000F4054940002C0701429034000BC0501C005BC0B) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert23795 : Covered 23795 23859 :=
  coverBatch (start := 23795) (n := 64) (code := 0x144700007000050001104CE90140034C175D405000070342B0140B000F101C050941337C000140702C000000505C9701C53014112740B0340504C1D0004F014C701C0002C050000D04407014000AC25) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert23859 : Covered 23859 23923 :=
  coverBatch (start := 23859) (n := 64) (code := 0x501C0020C1F0145911C073140502CE3000000140005C0D04C05000070BC8B014FB0440001C050340002D330140700013304050F4AD01C0B014BF10CA70A4050D400000000140001C000000504400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert23923 : Covered 23923 23987 :=
  coverBatch (start := 23923) (n := 64) (code := 0x5C070140B000000740501C2528C000141302C073BC050006103400014170000B0000500007194000140D07C1D01C051B43D0EC350140700000034050001101C13015070BC000000502C0D25C000142B) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert23987 : Covered 23987 24051 :=
  coverBatch (start := 23987) (n := 64) (code := 0x1C1F044050A40B04C0701400225370000501C4F02C490141146C0711C05000132540B0141D0D4D307C05034070442F014000000001C0504C290000D014073A4171840510CB501C59014DF02D3900005) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert24051 : Covered 24051 24115 :=
  coverBatch (start := 24051) (n := 64) (code := 0x115000650140001C0B3C40505D6100007014C50000002C0501C2B0341101400124070000507C0014C170140D1C4130000502C0700000014A32FC0001C050000B074000140704C11000050000D01C29) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert24115 : Covered 24115 24179 :=
  coverBatch (start := 24115) (n := 64) (code := 0x14000942F00005000000D40B0141301C00000050001D16407014613EC0D0000501C1107D3D0140B00007000050340005C250140002C2B04405074070000D014530000B01C05000000001F01407034EF) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert24179 : Covered 24179 24243 :=
  coverBatch (start := 24179) (n := 64) (code := 0x2C050017501C000140019C00000050957B044B30142901C0005C0502C13034070143D544000000501C0B000000140D000070740504C1702C00014000442503405000071840B0141F0A40001C050000D) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert24243 : Covered 24243 24307 :=
  coverBatch (start := 24243) (n := 64) (code := 0x11014070001D14C050000001D0D0140B0003B04C0504400314000140001C0D37C052240000007014000740B0000501C3500000014000AC0702C0505C0011C0D0144904C1F0000522C07000000141D) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert24307 : Covered 24307 24371 :=
  coverBatch (start := 24307) (n := 64) (code := 0x349D01C0502C111C417014070EC4F0A4050000B01C00014E30003D044050005302C000140001C000940500000000070140D56C000000501C000BC130140019407034054E47F0441D0140B4940012405) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert24371 : Covered 24371 24435 :=
  coverBatch (start := 24371) (n := 64) (code := 0x5740704C000142502C0001C050000005C000140720C0B0F40507C1301C00014000440D02C050A400000B50141701C8929C0503400094070142B3BC000000501C1D0000D014711840705C050440B00000) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert24435 : Covered 24435 24499 :=
  coverBatch (start := 24435) (n := 64) (code := 0x14970354B000050D40702C00014000BC1101C050741707C0B01407404650AC054F40001CE501400000130000559C00000000140B01CC12FC05000110A4070140002C000340501CDF4642F0146700007) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert24499 : Covered 24499 24563 :=
  coverBatch (start := 24499) (n := 64) (code := 0x44050000D3A400014130013302C050F40700000014110008301C0505C0043425014075BC0D0000502C0001C00014000001D1C4050340B000130141F01C0000005000B302C0701400000001940501C00) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert24563 : Covered 24563 24627 :=
  coverBatch (start := 24563) (n := 64) (code := 0x4C0B0140003407000055EC3D46C00014A707C5922C0514C07000110140B25C2B01C0500000034AD0140702C2519C050440001C000140D0000B254050003B05C000147F01C1102C051849D0000701400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert24627 : Covered 24627 24691 :=
  coverBatch (start := 24627) (n := 64) (code := 0x1AC000000501C0D0F44F014170000704C0502CC700043014000A44720C0534C070D41D014EF3140D01C051240002C530140716400044050342501C0B0140004C0000005000170740D0141101C2900005) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert24691 : Covered 24691 24755 :=
  coverBatch (start := 24691) (n := 64) (code := 0x394070140B034000000501C67044000143502C070940510C1D13D01014000AC0B11C05000070346D014000001701C052CC1F000130140704497000050740001C000142514CA30340502C0004C11) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert24755 : Covered 24755 24819 :=
  coverBatch (start := 24755) (n := 64) (code := 0x145901C950D4051940B07C07014B52B56152C0501C1302C170142F0000727405000F10940B014000000D0EC0504C070001F0140005C0001C05034000AC000140712400000050A43501C0D0143D02C00) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert24819 : Covered 24819 24883 :=
  coverBatch (start := 24819) (n := 64) (code := 0x22405000110BC000140001C0B04C05000001B407014000000002C0501C0005C000142B000070000500029034C501411074000000502C07000C10140D04C0001C0513C0B04400014070F4710340554400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert24883 : Covered 24883 24947 :=
  coverBatch (start := 24883) (n := 64) (code := 0x1C000141307C0005C050000D0A40B0140001C0000005000000000701400044670000501C1714C000140B0BC0700005000E5000110140002D750000503407000290149D0000B01C050446D04C0D01407) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert24947 : Covered 24947 25000 :=
  coverBatch (start := 24947) (n := 53) (code := 0xB51AC0B0140000007000052240D044000140004C650BC050EC07094E90140B0001D01C0500000000430140702C0D000050013901C00014710440B000050347F0003D) (by decide +kernel)
theorem group7 : Covered 21875 25000 :=
  (((((cert21875.join (cert21939.join cert22003)).join (cert22067.join (cert22131.join cert22195))).join ((cert22259.join (cert22323.join cert22387)).join (cert22451.join (cert22515.join cert22579)))).join (((cert22643.join (cert22707.join cert22771)).join (cert22835.join (cert22899.join cert22963))).join ((cert23027.join (cert23091.join cert23155)).join (cert23219.join (cert23283.join cert23347))))).join ((((cert23411.join (cert23475.join cert23539)).join (cert23603.join (cert23667.join cert23731))).join ((cert23795.join (cert23859.join cert23923)).join (cert23987.join (cert24051.join cert24115)))).join (((cert24179.join (cert24243.join cert24307)).join (cert24371.join (cert24435.join cert24499))).join ((cert24563.join (cert24627.join cert24691)).join ((cert24755.join cert24819).join (cert24883.join cert24947))))))

end CubicPacked320

end

section

namespace CubicPacked320
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert25000 : Covered 25000 25064 :=
  coverBatch (start := 25000) (n := 64) (code := 0x140001C4702C05000E3000070141F000000000501C000AC1301400034070D40502C1741C4F0141D00000000050000704C000155B07C1101C0510C0002C00014072FC00000052541301C0B0140D00000) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert25064 : Covered 25064 25128 :=
  coverBatch (start := 25064) (n := 64) (code := 0x19405000000015D0140001C170340504C11000070140B000000EC0501C0D0001D0140002C070440505C000A449014000000B07C051840713C00014111640D01C050940007417014074CC001FC0503400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert25128 : Covered 25128 25192 :=
  coverBatch (start := 25128) (n := 64) (code := 0x1C0001400000133BC0502C000000D014FB01C3B000050000B00007014E5034250000501D0F02C00014DF044070000507C000000B0141312483000050740703411014000F43501C050004F05D6701407) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert25192 : Covered 25192 25256 :=
  coverBatch (start := 25192) (n := 64) (code := 0x50441F01C2F0145902C610340500000000130141701C0B0000511C0D54407014290000002C0501C2504C00014000000705C050D4A3000C7014004DC0D29C0502C07314000147F0000001C05) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert25256 : Covered 25256 25320 :=
  coverBatch (start := 25256) (n := 64) (code := 0x340B0001F014070A41D0440504C0001C0D014000000022C050AC000000B0141101C0034C052B44700007015070742F0000501C00044000140B0000704C0500000034B50140002C0010C05000071242B) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert25320 : Covered 25320 25384 :=
  coverBatch (start := 25320) (n := 64) (code := 0x140D0000B01C0505C0014D7B014070440002C054640001C000157F04C000A4050000D000110140001C002540502C0011C07014130AC000000501C0B000000140005C07000051AC0002C1D0144300011) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert25384 : Covered 25384 25448 :=
  coverBatch (start := 25384) (n := 64) (code := 0x37C050340756C0B014493EC0001C05000610000D0140700000000050009D01C000140B0348B07C050001104C000140001C6713C050A40043C070154B0000B0440501C1303400014170000702C05000B3) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert25448 : Covered 25448 25512 :=
  coverBatch (start := 25448) (n := 64) (code := 0xAC250140D000000000504C07000AD014E30000001C0502C290440001407000005840507C0B01C000142F0006B000050941702C000142B01C9704C050003B00007014350440D2240501C1F0A40001400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert25512 : Covered 25512 25576 :=
  coverBatch (start := 25512) (n := 64) (code := 0x70000503400000110140B000250740519C070BC0D0140002C1701C050444907D25014070340B000050000001C290141322C1102C0505C59000000140001CA32740520C0003407014470000000005) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert25576 : Covered 25576 25640 :=
  coverBatch (start := 25576) (n := 64) (code := 0x1C2B29C170140D07407000050000B000130146100000034051B40702D0D0140005C0001C050000D04C0B014073BD39000050011901C00014110BC00000052CC135BC670140B01C0D09405304C704407) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert25640 : Covered 25640 25704 :=
  coverBatch (start := 25640) (n := 64) (code := 0x148902CFB25C0501C0005C43014002540700005000000000D0144F07C2B02C05000073A41D014170340001C050000000000014070004904C0502C0001C110148B0001F05C050000B0350F0140001C13) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert25704 : Covered 25704 25768 :=
  coverBatch (start := 25704) (n := 64) (code := 0x50440002C070140D000294540501C170000B0149D04C070340528C1D0013D0143D19C3B000054CC07614000140B4045301C053C4000002B0140702C000A4050741101C7F0140052C0B000050D55D) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert25768 : Covered 25768 25832 :=
  coverBatch (start := 25768) (n := 64) (code := 0x146501C0002C050340022407014000944311C0501C000000D014110AC070000502C0004C0001495034001AC050000704417014000000001C052FC1302C2501407000001640514D6101C0B01400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert25832 : Covered 25832 25896 :=
  coverBatch (start := 25832) (n := 64) (code := 0x5C000000504C00394C50140D01C1D000050000007C070140B2D43D0340501C2F000110140002C074DC050000D43400014000740B04C050440705C1F014001840001C051FC00000A3014075440D3EC05) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert25896 : Covered 25896 25960 :=
  coverBatch (start := 25896) (n := 64) (code := 0x1C0001417124000BC0502D67000530146B01C590F4050000B0A4070142B0006D05C0501C1102C000141303407000050000019C0B0141F000000440525C07000000142F0000001C05000000341D) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert25960 : Covered 25960 26024 :=
  coverBatch (start := 25960) (n := 64) (code := 0x1407000000AC050002501C130140D02C65000050004F044610140001C0B03405000F104C070151514C1702C0501C0D0BD01014001640709405000131C400014000447F0000502C071AC00014003040D) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert26024 : Covered 26024 26088 :=
  coverBatch (start := 26024) (n := 64) (code := 0x1C0504C0B0EC11014071B4B507C050340001C17014250013300005045751240B0144301CDF0000513C0000007014000341104C0501CE511C000140B000071940518400094A70140002C130D40500007) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert26088 : Covered 26088 26152 :=
  coverBatch (start := 26088) (n := 64) (code := 0x3400014590BC0B01C0507C11000950140704C0002C050017F01C000140000000034055740010C000141301C290000502C0D34C07014110001D3A40501C0B0002F0146D38C0719C050EC0002C00014AD) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert26152 : Covered 26152 26216 :=
  coverBatch (start := 26152) (n := 64) (code := 0x940D05C050000707C0B01400074B301C0503400000000140700061000050001701C0D0140B04400000050BC000001F0141D01C0012405000132FC07014000000B0000501C0000000014000000702C05) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert26216 : Covered 26216 26280 :=
  coverBatch (start := 26216) (n := 64) (code := 0x44000343D014830AC1700005094073C5510140D1AC1101C0502C000013901407000350340505C0B01C1D0141F10C0004C054040D02C000140001C250EC0559C11454070151B000130000501C0007400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert26280 : Covered 26280 26344 :=
  coverBatch (start := 26280) (n := 64) (code := 0x144707C070440500029000000140B04C4F0000503407000000141102C0001C050001D0AC0D014070000B000050000001C43014000343B02C052242F0A4EF0140001C00000050742505C070143D2CD07) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert26344 : Covered 26344 26408 :=
  coverBatch (start := 26344) (n := 64) (code := 0x7C0501C71034130142B04407000050000B1646D0140D5BD3D000050000702C110140013C0001C050006528C0B014070EC0005C050440D01CBF0140000000074053EC95000970140B01C110000504C17) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert26408 : Covered 26408 26472 :=
  coverBatch (start := 26408) (n := 64) (code := 0x304070142502C0D0000501C00494000142F0000752C05034000015B01400000C702C05000070000D0143B0000001C051AC590940001407034170440502C0001C000140000013184055EC0B07CF101411) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert26472 : Covered 26472 26536 :=
  coverBatch (start := 26472) (n := 64) (code := 0x1C000000505C0002C070141D04C830000501C000440B0140D0A40711C05000AD00017014130000003405274070D4000140B43D0101C056140D000000140702C2B0F4050000001C00014006340B00005) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert26536 : Covered 26536 26600 :=
  coverBatch (start := 26536) (n := 64) (code := 0x1640000011014A301C0D02C052540000007014004E46B46C0501C0004C250141F0BC070000502C0005C0D01400000110A4052D40700065014000340001C050004302C000140707C000000504C1D01C0B) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert26600 : Covered 26600 26664 :=
  coverBatch (start := 26600) (n := 64) (code := 0x14C1000000000541C110342B0140001C0005C05000000EC070140B0001F0440501CC5000000140002C070340511C1700000014110000B000050F4071FC00014000AC1301C050A53304467014070009D) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert26664 : Covered 26664 26728 :=
  coverBatch (start := 26664) (n := 64) (code := 0x22C050003501C000140004C0D0000502C3B000000140001C17074050340B13C0701413044000000501C2902C0D014970000728C0505C250000B015250341D1640507C07000000144337C0001C0504400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert26728 : Covered 26728 26792 :=
  coverBatch (start := 26728) (n := 64) (code := 0x130140700000000050EC8901C530151902C11094050001F04C000140D01C0B39405000B500007014D319C0002C0501C130F4000141D000070000556C0D07C29014250010F0000502C0710C0001400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert26792 : Covered 26792 26856 :=
  coverBatch (start := 26792) (n := 64) (code := 0x17501C050000B05C71014070000D00005000EF01C1F014110000057405034000940B0141701CE304C050D40004407014C7000E90000501D1B000000140B0340705C0513C00000470144902C000EC05) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert26856 : Covered 26856 26920 :=
  coverBatch (start := 26856) (n := 64) (code := 0x707400014290440B01C050001703507014070017F02C0520C0001C110140D19400000055841D000000142F01C000340502C003EC070140007D511B40501C0B00000014001C40729C050740002C13) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert26920 : Covered 26920 26984 :=
  coverBatch (start := 26920) (n := 64) (code := 0x140010C0012405000070000B014000D40D01C0505C0004C000140722C29434050341101C610140B0002B00005000130000D0140001C00044050940019C07014000340B0740501C9D000000141105C07) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert26984 : Covered 26984 27048 :=
  coverBatch (start := 26984) (n := 64) (code := 0x2C05000C114C430144700095000050AC0703400014000001D01C0502C8300000014070F46D04C052B40B01C00014C5464000340507D0102C7F0143B01C13000050000D0D40701400000000000501C00) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert27048 : Covered 27048 27112 :=
  coverBatch (start := 27048) (n := 64) (code := 0x110141704C0743C0510C1F2CC000140B11C0D0000504407000000141302C3D01C05034250002F014070AC0B1940552C0001C0D014350000002C055BC17001150140001C0000005000294DC0701400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert27112 : Covered 27112 27176 :=
  coverBatch (start := 27112) (n := 64) (code := 0x940501C110001D014001B407000050BC0B034000140041C47044050000702C000140D2541701C05000130740B01407000BF034051FC0001C590140013D5D0000504C0D044000140B01C2F19C05) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert27176 : Covered 27176 27240 :=
  coverBatch (start := 27176) (n := 64) (code := 0x1D4E4070141F02CD30000501C0009417014003C407000050003500000014000440002C05034070EC000142B05D0D01C05124003140D01407000135EC0502C0001CC70146D03400000050440B00161) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert27240 : Covered 27240 27304 :=
  coverBatch (start := 27240) (n := 64) (code := 0x144F01C1F000050000002C0701471000110AC0501C430340B0141309407074050002F000830140D0000007C0500007000000140B0007F01C0519411000490140702C1D614050000D01C13014001AC0B) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert27304 : Covered 27304 27368 :=
  coverBatch (start := 27304) (n := 64) (code := 0x440500000000000140001C0002C050003D04C07014110740D10C0501C170000001400000076440502C130440001400001672FC0511C070000D0141D0002901C0504C0002C8B01407034001C4050001F) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert27368 : Covered 27368 27432 :=
  coverBatch (start := 27368) (n := 64) (code := 0x1C0B014000441700005454000F4000140001C2B0000500065034070140B0000004C0501C0007C4F0140D02C0700005044000BC1D014000000B034052CC0700017014002241101C050AC0D31C1F01407) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert27432 : Covered 27432 27496 :=
  coverBatch (start := 27432) (n := 64) (code := 0x4CF1184050000001C3D014E505C000EC0502C252746D0141301C0D0000525C0B10C07014000D56F0000501C1D02C2B0140000007044050A47113C0B014B5434670940514C0705C13014110340001C05) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert27496 : Covered 27496 27560 :=
  coverBatch (start := 27496) (n := 64) (code := 0x740022C00014070BC3B38C050000001C000141702C00000051AC29034A30142501C0B3BC0500013000070140D3A40002C0501C7F0017501501044070340504C000002F014000001F0740502C0709411) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert27560 : Covered 27560 27624 :=
  coverBatch (start := 27560) (n := 64) (code := 0x143D0EC0001C053040B0D4530140700000000050455101C000144929C0D04C0519C000000B0140001C1100005034000AC0701400000131640501C970000D0140B0740737C0500000000000143502C6B) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert27624 : Covered 27624 27688 :=
  coverBatch (start := 27624) (n := 64) (code := 0x505C07184000153D0940B01C0513C8B0017F014070002F02C0507C0001C17014FB14D15124050000041C430140D01C001FC0502C6D000070140005C000340501C0B044130142928C070AC0546C0D) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert27688 : Covered 27688 27752 :=
  coverBatch (start := 27688) (n := 64) (code := 0x2C670140000059000052240704C0B0144759C7101C050940007C00014070440D000050001301C000140B0A58D000050342B07411014E301C000000504C2F25407014170000B0F40501C0052CA70150D) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert27752 : Covered 27752 27816 :=
  coverBatch (start := 27752) (n := 64) (code := 0x340702C050001D25CC1014002741105C0500007000000140011C0001C0502C000340001407164000BC050740B01C000140D19C1313C050001102C000141F01C000340500000000070140004C2B04405) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert27816 : Covered 27816 27880 :=
  coverBatch (start := 27816) (n := 64) (code := 0x1C0D14C0001400184070000531C00000000140B07C170000500007000000140002C0D01C050000004400014070000B094050343B01C000155D0001F02C050F50F0000D0145901C1D00005000000BC07) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert27880 : Covered 27880 27944 :=
  coverBatch (start := 27880) (n := 64) (code := 0x14AD035250000501C9504C00014251940707C050000B000110145305C00000050000702C97014005D40001C05044BF1FC0B014070000020C0504C2901C710141D000110340500000000350140B01C00) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert27944 : Covered 27944 28008 :=
  coverBatch (start := 27944) (n := 64) (code := 0x1AC051240D05C070140002CB30000501C0038C00014000000704C05000110A51B014170BC0D02C050000700000014005EC1301C050341F0F41D014070D46505C0502C0001C0D0141104C00000053140B) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert28008 : Covered 28008 28072 :=
  coverBatch (start := 28008) (n := 64) (code := 0x28C290140001C00000051841702C07014135FC002D40501CD30AC0B0144F000070EC052540003425015371C40000005000070001F0140B0440001C0511C00000130140702C17034050BC5301C110142B) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert28072 : Covered 28072 28125 :=
  coverBatch (start := 28072) (n := 53) (code := 0x18502C000141D0341352C050000729C0B014110000001C050A4490EC650140704C350000519C0001C000140B224BF05C0507C000942B0140D01C00000050000000007) (by decide +kernel)
theorem group8 : Covered 25000 28125 :=
  (((((cert25000.join (cert25064.join cert25128)).join (cert25192.join (cert25256.join cert25320))).join ((cert25384.join (cert25448.join cert25512)).join (cert25576.join (cert25640.join cert25704)))).join (((cert25768.join (cert25832.join cert25896)).join (cert25960.join (cert26024.join cert26088))).join ((cert26152.join (cert26216.join cert26280)).join (cert26344.join (cert26408.join cert26472))))).join ((((cert26536.join (cert26600.join cert26664)).join (cert26728.join (cert26792.join cert26856))).join ((cert26920.join (cert26984.join cert27048)).join (cert27112.join (cert27176.join cert27240)))).join (((cert27304.join (cert27368.join cert27432)).join (cert27496.join (cert27560.join cert27624))).join ((cert27688.join (cert27752.join cert27816)).join ((cert27880.join cert27944).join (cert28008.join cert28072))))))

end CubicPacked320

end

section

namespace CubicPacked320
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert28125 : Covered 28125 28189 :=
  coverBatch (start := 28125) (n := 64) (code := 0x140011C0B0340501C170001D015910440702C050000D000000151900000000050D4073EC11014F10AC6B01C0502C000755B014070000D000050440B01C000152500017000050340002D070148301C11) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert28189 : Covered 28189 28253 :=
  coverBatch (start := 28189) (n := 64) (code := 0x13C050001322C07014005BC470000501C003141F01400034070000504C6D000290140B000000000507407000170140002C0001C053A43D03400014070000B044053BC0001C890140D05C0002C055451B) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert28253 : Covered 28253 28317 :=
  coverBatch (start := 28253) (n := 64) (code := 0x2F0141101C000340509443000070141F0001311C0501C0D044000140000007074050000B37C000142B04C00434050000702C000142907C0D01C050BC000000B014070441D000050350101C0001417) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert28317 : Covered 28317 28381 :=
  coverBatch (start := 28317) (n := 64) (code := 0x20C00000051B4000000D0140B01C1F0AC050008B000070140002CC105C0501C00000130140013C0700005001370003D014003941102C055EC07034000141D0000001C050002500000014070002900005) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert28381 : Covered 28381 28445 :=
  coverBatch (start := 28381) (n := 64) (code := 0x2C1301C49014B50003B034050000B000000144301C0014C0504C0D02C0701400000170440501CE30000B0143529C070A40507C0031C1D014114640D0000505C07000000140B0000001C050342F04400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert28445 : Covered 28445 28509 :=
  coverBatch (start := 28445) (n := 64) (code := 0x140702C8334C050001F01C0D014001240B000056140010CE90140001C0002C0522C00000070143D044001AC0501C1D07D1501400000070BC0502C00034110141328C654CC050A407000000140D00000) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert28509 : Covered 28509 28573 :=
  coverBatch (start := 28509) (n := 64) (code := 0x1C050440002C1F0140763489034050003501C0B0140000011000053040D000130142F01C001B40500029000070140B274000000501C0004C000140002C0757405664110016F014002D40B05C0503407) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert28573 : Covered 28573 28637 :=
  coverBatch (start := 28573) (n := 64) (code := 0x2B4000141F0000001C050013D0A40D014070AD510000504C1701C25014110341D1940502C00124000140001C00000050000B0440701467000000000501CC702C29014000740704C05094950000B0140D) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert28637 : Covered 28637 28701 :=
  coverBatch (start := 28637) (n := 64) (code := 0x1738C050000700000014000441301C05584000000001407001750F40505C0D01C110140002C2507C05000590AC000144901C0B00005044000EC07014130000D02C0501C001AC00014003A40700005) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert28701 : Covered 28701 28765 :=
  coverBatch (start := 28701) (n := 64) (code := 0x34000009D0142905D190000502C070000D0142B0000001C050000B00013014070340037C0507C1101C3501400000000000552C2504C0B014AD01CB50440529C0003407014001B4000AC0501C1300000) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert28765 : Covered 28765 28829 :=
  coverBatch (start := 28765) (n := 64) (code := 0x140B00007000050BC1D000000141702C000340504C0704400014000D40B01C050000D07CC5014070004302C050742B01C00015331FC000000500000000530142501C0D04C0502C1728C070150143400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert28829 : Covered 28829 28893 :=
  coverBatch (start := 28829) (n := 64) (code := 0xA40501C0B1C4110140011C070000520C3D02C0D01400000B300005044070940B014000355B01C05274000000001407000110000534CBF01C000140B000003C40500000034000141F01C1D1840505C00) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert28893 : Covered 28893 28957 :=
  coverBatch (start := 28893) (n := 64) (code := 0xD4070140D14C0B4F40501C110F400014FB1AC0702C050A42F0001301400074A7044050000700000014000940001C0502C4304C7F0140705D91164050000B01C000141D0000D0000543C1302C0001400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert28957 : Covered 28957 29021 :=
  coverBatch (start := 28957) (n := 64) (code := 0x1CEF0BC05034000000701497000490000501C8341C0D014000000707C050000005C000140B0340046405314070A4000140002C0001C050940019411014070000B04C050000001C6B014000AC9D02C05) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert29021 : Covered 29021 29085 :=
  coverBatch (start := 29021) (n := 64) (code := 0x4400000000140D01C1305C055D40007407014000EC110340501C00000E50140004C07000050000B0BC00015390004F1C4051FC0702C00014130000001C05000110000B014070000D25405000D301C6D) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert29085 : Covered 29085 29149 :=
  coverBatch (start := 29085) (n := 64) (code := 0x143D0000004405034AD38C000140B01C170000546C0007C070141102C000000501C254CC4901429034075EC0505C0004400014000000002C0519C0710C1F0140013D6701C050001303417014070BC00) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert29149 : Covered 29149 29213 :=
  coverBatch (start := 29149) (n := 64) (code := 0x740502C0001C000140D044350000504C0B3A4000148B01C00034055FC7102C07014000001D0000501C0D0000B01425124070AC05044471B42F0141F3BC2904C0500007224000140B0740D01C050D400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert29213 : Covered 29213 29277 :=
  coverBatch (start := 29213) (n := 64) (code := 0x5C3B0140702C1331C050350F01C000140007C0B14C050002B0000D0141701C0002C050BC110000701400034000000501CA7000BF01413574070440502D5111C350140010C970F405000070340001411) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert29277 : Covered 29277 29341 :=
  coverBatch (start := 29277) (n := 64) (code := 0x1840001C050001702C00014070002F07C052D40001C0B014000956F034050006D304000146501C00000056340D04C070140B0D42B0000501C00074000140002C070000500013124250140019C0B64405) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert29341 : Covered 29341 29405 :=
  coverBatch (start := 29341) (n := 64) (code := 0x700011014000012501C050341D000000140758400000050442901C0D01400000004E40502C00000170140001C11664050740B00007014000000004C0501C0002C00014E905C0768C0510C000340B) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert29405 : Covered 29405 29469 :=
  coverBatch (start := 29405) (n := 64) (code := 0x144919413000051B40707C000140D000C701C05000000D4000140704C00034050000001C00014EF02CAD074050000D05C1F0141101C0B000050003D13C07014000000002C0501C00044000141700007) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert29469 : Covered 29469 29533 :=
  coverBatch (start := 29469) (n := 64) (code := 0x5184B5164000142F224531240502C0700013014000000001C050000B43C0D014070457B41C05000E501CD30141F034650EC051C4170F40B0140001C0009405000130BC070141D000000D40501C4F) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert29533 : Covered 29533 29597 :=
  coverBatch (start := 29533) (n := 64) (code := 0x34000140B07C070000504C0019C000140D02C111AC05464070017F014250000B01C0514C59000B3014070A41F02C050000D01C3D0142B0000004C0505C1122C1D014A701C000000502D150940701537) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert29597 : Covered 29597 29661 :=
  coverBatch (start := 29597) (n := 64) (code := 0x4040D0440501C0B000170155D00007194050340002C890141104C470AC0537C070000B0140005D8501C05000000450D01407034A3000054941D01C530140B000000A405164002D4000146B01C003EC05) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert29661 : Covered 29661 29725 :=
  coverBatch (start := 29661) (n := 64) (code := 0x7C2B03407014000440B10C0501C0005C130140D0000702C0500139000110143B00035034050000704C00014170004901C0502C0D00025014070018D000050BC0B01C00014000001105C0525C8B02C00) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert29725 : Covered 29725 29789 :=
  coverBatch (start := 29725) (n := 64) (code := 0x140001C0D0740504C0000007014431C46D0000501C172CC00014000000719C052241129C0D0140B0F41D00005000071AD0F0140002C0001C0512429000E3014075D40B314050000001CAD0141107413) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert29789 : Covered 29789 29853 :=
  coverBatch (start := 29789) (n := 64) (code := 0x2C050AC00034350140001C000000528C00044070140D04C000000501C000A4000141D00007034050000B1FC95014132FC001640511C0702C17014000440001C05000003C40B0140707C4F0000500025) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert29853 : Covered 29853 29917 :=
  coverBatch (start := 29853) (n := 64) (code := 0x1C110156705C0D1840522CE90EC130140B01C004540503497000070140002C1F0F40501CC104C0D0140000007094050000014C00014000340002C050000705C00014004DC0001C0500065000EF01407) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert29917 : Covered 29917 29981 :=
  coverBatch (start := 29917) (n := 64) (code := 0x124590000502C1101C000141713C00000050000B001250140D01C00044050000002C070142F000000340501C000D40B014112B40704C050740D094A301400000000000507C07044000140B0A41301C05) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert29981 : Covered 29981 30045 :=
  coverBatch (start := 29981) (n := 64) (code := 0xEC00000000140702C0D000050000001C000140004C0B000050341F000430142B01C0002C05000001940701413614170740501C0025C1101400034070000502D6F07D330140009400000050440700047) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert30045 : Covered 30045 30109 :=
  coverBatch (start := 30045) (n := 64) (code := 0x14000001D01C050000002C1301407000110A4050003D01C0B0140D37C000000510C0004C250147101C000340500000000070140B05C000000501C0D000000145902C070EC052CC00000000141D0000B) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert30109 : Covered 30109 30173 :=
  coverBatch (start := 30109) (n := 64) (code := 0x440504C0746465014002740D01C05000950F4000140728C00000050340001C2F0144934C4322C0502C530440D0151501C2504C0520C0B3BC07014170343B0000501C8902C1D014004F407000050010D) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert30173 : Covered 30173 30237 :=
  coverBatch (start := 30173) (n := 64) (code := 0x3140B014000442B05C050BC070343D0144704C1F01C051AC00074110140766400000050001701C7F0141302C000340504400000C70140001C0B07C050AC0D0A407014004941102C0501C0046C0001400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert30237 : Covered 30237 30301 :=
  coverBatch (start := 30237) (n := 64) (code := 0x68C07000056940013C130155B1840D0000502C07000A70157B11C0001C050340B04C2901407000C10000505C4301C0D0143B0008B0440507C131B40B0140001D07000050000000007014110006B22405) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert30301 : Covered 30301 30365 :=
  coverBatch (start := 30301) (n := 64) (code := 0x1C712B55D0140B0AC07074050001F034000146502C000000500007000350140D0000B01C051FC0009400014070001D02C054CC0001C6101429044D3000050000D000000140001C130000502C0005C07) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert30365 : Covered 30365 30429 :=
  coverBatch (start := 30365) (n := 64) (code := 0x1400075010BC0501C0B0001F0140004C07000050440002C00014170A40000005034070AC0B014130001101C0513C000000D014070940005C05000FB01C000140B034E50000529C00454000140001C29) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert30429 : Covered 30429 30493 :=
  coverBatch (start := 30429) (n := 64) (code := 0x527411000070141F0000B0000501C0003425014000000702C050005904C1D0140D0007F2CC05304070BC000141107C0001C0502C1310C5301407000170AC050940B01D3D01400000000F40504C00) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert30493 : Covered 30493 30557 :=
  coverBatch (start := 30493) (n := 64) (code := 0x2C000140001C1F0000505D8D00007014000000D0000501C1D37C000151B04407000050342B5D4170140B0007104C05000070000D0143502C6101C050759100083014070340B000050440001C000148B) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert30557 : Covered 30557 30621 :=
  coverBatch (start := 30557) (n := 64) (code := 0xBCB502C053A40000000014F101C11254050EC00034070140043C000000501C00000000140D000070D40507C0B05C000140000000034050000702C2F0159910C2B01C050F40D0000B014070000004405) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert30621 : Covered 30621 30685 :=
  coverBatch (start := 30621) (n := 64) (code := 0x4E41F01C130140025C1D094053BC000A4000140B01C0D05C051C43504C070140002D332B40501C00044C1015A30740700005000133EC0D014250000002C050000700029014670340001C0504CE311C1F) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert30685 : Covered 30685 30749 :=
  coverBatch (start := 30685) (n := 64) (code := 0x1407044000EC0502C0001C2B014000002F000050000B034110140001C17000050007F02C070140D13C9504C0501C0014C0B0146B52C070340505C610F400014DF0AC112D40510C070001D0140B00035) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert30749 : Covered 30749 30813 :=
  coverBatch (start := 30749) (n := 64) (code := 0x1C0500000000170140702C00000050000001CC50156F0000B5840500011074000141301C9702C05034BF0000701400000000440501C2F1240D0144F0A40746C0502C1D00000014110341F0000531C07) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert30813 : Covered 30813 30877 :=
  coverBatch (start := 30813) (n := 64) (code := 0x49413014002CC0001C05194AD02C00014070006D184050740001C0B014000002907C0500000000000140D01D0F0000509413000070140B044000340501C00000000142B02C0705C0504C0D00011014E5) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert30877 : Covered 30877 30941 :=
  coverBatch (start := 30877) (n := 64) (code := 0xB0A40500007000000142F0002501C050441700000014071640D6340507C9D01C00014000D41104C0502C00000FB0143D01C1D000050000B00007014610001325C0501C1F02D39014000340712405) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert30941 : Covered 30941 31005 :=
  coverBatch (start := 30941) (n := 64) (code := 0x116440B0140004C0000005000070004F015190000001C0505C25034000140711C00000050005301C000140D02C004340534C00000170145901C0B034050000004407014B30000002C0501C0D00013) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert31005 : Covered 31005 31069 :=
  coverBatch (start := 31005) (n := 64) (code := 0x140005C0710C05000490D57B01495000000000502C0704C00014000440D01C050000B13C1D014070002B000050341301C110146D1ACF1000050000005C0B0141F01D4B2740504400074070143503483) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert31069 : Covered 31069 31133 :=
  coverBatch (start := 31069) (n := 64) (code := 0x501C000942F0140B41C07000050AD1B694290157F02C6729C050000703400014000000B01C052D43B6BC00014070000002C050001101C00014000001303405074170002B0140001C000440502C0D) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert31133 : Covered 31133 31197 :=
  coverBatch (start := 31133) (n := 64) (code := 0x5BC07014E304C534040501C0B10C00014110940707C054DC0002C6B014130000D000050EC070440B014290AC1701C050343500000014070000007405000DF01C0D0140B000000000505CD30001301400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert31197 : Covered 31197 31250 :=
  coverBatch (start := 31197) (n := 53) (code := 0x700083014000000001C051C42902CC70140700013044052746101C0B014250000D0000500000000000141101CC10000503417000070140B07C000000501D390440D) (by decide +kernel)
theorem group9 : Covered 28125 31250 :=
  (((((cert28125.join (cert28189.join cert28253)).join (cert28317.join (cert28381.join cert28445))).join ((cert28509.join (cert28573.join cert28637)).join (cert28701.join (cert28765.join cert28829)))).join (((cert28893.join (cert28957.join cert29021)).join (cert29085.join (cert29149.join cert29213))).join ((cert29277.join (cert29341.join cert29405)).join (cert29469.join (cert29533.join cert29597))))).join ((((cert29661.join (cert29725.join cert29789)).join (cert29853.join (cert29917.join cert29981))).join ((cert30045.join (cert30109.join cert30173)).join (cert30237.join (cert30301.join cert30365)))).join (((cert30429.join (cert30493.join cert30557)).join (cert30621.join (cert30685.join cert30749))).join ((cert30813.join (cert30877.join cert30941)).join ((cert31005.join cert31069).join (cert31133.join cert31197))))))

end CubicPacked320

end

section

namespace CubicPacked320
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert31250 : Covered 31250 31314 :=
  coverBatch (start := 31250) (n := 64) (code := 0x141302C074540529C00094000146B0340B1B4050740728D75014000001F01C05000430D43B0140704417544050015B01C130140059C0019C0502C00000110140D01C0007C0505C0B04C070140000000) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert31314 : Covered 31314 31378 :=
  coverBatch (start := 31314) (n := 64) (code := 0x340501C0002C710140011C07074051940D0000B014350941139405000070EC2B014AD1643D01C0504C7F3BC4F0140705C0D2CC050BC0001C000140002CE300005034111AC250142901C0B0000500049) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert31378 : Covered 31378 31442 :=
  coverBatch (start := 31378) (n := 64) (code := 0x7014000740002C0501C530014B0140003407000054041F05D2501411000130F40502C0731C000141D0A40001C053EC0B034000140704CA7664053046501C000140D1C40000005000350000B01413) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert31442 : Covered 31442 31506 :=
  coverBatch (start := 31442) (n := 64) (code := 0x1C2503405000000000701400044290000501C0D0001F0140B4DC0711C05000170AC110140002C001FC050000710C13014001B40B01C05044000000001407000E902C050342F01C00014000001169405) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert31506 : Covered 31506 31570 :=
  coverBatch (start := 31506) (n := 64) (code := 0x4F1840D0142B01C172B40502C13464070141F034490000501C0B1948B01515224076BC0504C1102C0001400000350BC052FC070340B0140007C5301C05074000001701407000E5000050000001D33) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert31570 : Covered 31570 31634 :=
  coverBatch (start := 31570) (n := 64) (code := 0x140B00185034050A400000000140001C1F0000513C0D044070142520C0B28C0501C2B000000147F0000702C0511CC7000590140004C0D0740500007000C1015510440001C0502C0005C65014070003B) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert31634 : Covered 31634 31698 :=
  coverBatch (start := 31634) (n := 64) (code := 0x56C0514C0B01C0D014005D41D2D4050000002C350141701D0100005044000A4070150F000000000501CFB22C13014000740705C0507C47034430140B0002B25C050000704C6B0140D02D8D01C0500017) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert31698 : Covered 31698 31762 :=
  coverBatch (start := 31698) (n := 64) (code := 0x16429014070940B0340519C1101C3D014002CC0002C050000D000530140001C830440504C001FC07014000BC000000501CBF07C25014111240713C0510C0B11CC50143B4F400000050340702C1D01495) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert31762 : Covered 31762 31826 :=
  coverBatch (start := 31762) (n := 64) (code := 0x1C0505C000000B014075ED37000050940001C2F01429034130000543459074170140B01C00000051AC00000070140002C000000501C8B034110140005C07000050001D000470140D0A44F02C05) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert31826 : Covered 31826 31890 :=
  coverBatch (start := 31826) (n := 64) (code := 0x4407584000141F0019901C05000000000001407000112740502C0D01C00014DF5FC0020C050000B05C130143501C290000541D6F02C07014000000D0000501C1104C0B01417000071C4050342512400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert31890 : Covered 31890 31954 :=
  coverBatch (start := 31890) (n := 64) (code := 0x14B30F41F04405184070AC0D0140B13C6B01C0500000000000140702DA30D40504C0001C00014000000B07C0500017044000151B01C1D02C0500000034070142B000890000501C43000000140D00007) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert31954 : Covered 31954 32018 :=
  coverBatch (start := 31954) (n := 64) (code := 0x4C0502C00544E90142504400034050000714DB1014000001301C050000D02C11014071FC000AC0507C3B01C0B0141D04C610000504471094000149D01C0D000052D400000070140B3C4110BC0501C1F) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert32018 : Covered 32018 32082 :=
  coverBatch (start := 32018) (n := 64) (code := 0x17014E502C0700005000290000D0140011C0B1240534C0700000014000340001C050EC1107C130140700000164050000001C950142F000000440502C000353D0140001C3537C050000B074070140D) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert32082 : Covered 32082 32146 :=
  coverBatch (start := 32082) (n := 64) (code := 0xA34DC0501C1302C00014A70000703405000000440B01400000470000504C070BC25014170002B01C0520C6B19CBF0140700000000050D40001D070140002C0D05C05074970004F0141F01C0B04C05) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert32146 : Covered 32146 32210 :=
  coverBatch (start := 32146) (n := 64) (code := 0x340010C070157B0000002C0501C172740D01400000070EC0504501000FB014000340011C0502C07000350156104C1101C054E40B00000014073A400074050003D01C2B014130BC1731C052B4002540B) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert32210 : Covered 32210 32274 :=
  coverBatch (start := 32210) (n := 64) (code := 0x140D01C0046C050001113C07014670001D0340501C00000000140B0A407044051FC0D000130140002C000000528C0700017014110740B01C050002504C00014070000D02C050000001C00014E305C29) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert32274 : Covered 32274 32338 :=
  coverBatch (start := 32274) (n := 64) (code := 0x503413494000141D01C001840502C0025C0701400000000940501C0B0000001400034073BC050000002C0001400000000A40511C0705C0B014590000001C051241F034000140768C0004C0504400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert32338 : Covered 32338 32402 :=
  coverBatch (start := 32338) (n := 64) (code := 0x1C1D0140B0002F0000569400000430158501C11034050009507C07015194540B05C0501C0D075670142B04C0702C0513C0020CAD0146152C53000054F4075D41F0141341C0D01C0502C1D5744901407) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert32402 : Covered 32402 32466 :=
  coverBatch (start := 32402) (n := 64) (code := 0x6C4C7044050340B01CA3014006DC000AC0510C0002C0D0141101C0040405074672CC0701400034170000501C29044970143D094070D4050000004C710140B000000000505C070343B0140002C6D01C05) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert32466 : Covered 32466 32530 :=
  coverBatch (start := 32466) (n := 64) (code := 0x14C1300000014070440B43C050000001C170140007C4302C0504D8D000110148901C003C4050000D38C07014BF05C000000501C00000830140000007000050940B0EC29014000000D04C050000702C47) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert32530 : Covered 32530 32594 :=
  coverBatch (start := 32530) (n := 64) (code := 0x142F0000001C05034C51940B014070741307C050019101C0D014002B4250000500011000000140B01C3D0000500000000070141702C000440501C3B0BC000141300007304050AC00034000141129D0D) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert32594 : Covered 32594 32658 :=
  coverBatch (start := 32594) (n := 64) (code := 0x2C0500007000000140D31C3501C0507CB304400014070004F0340502C1701C1301400000000F4050000B2241D0140001C67000050EC1F02C070148B044000000501C000000B015991AC07000050D413) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert32658 : Covered 32658 32722 :=
  coverBatch (start := 32658) (n := 64) (code := 0x74110140000017094050340707CD30140B0AC0001C05044590000D0140702C2910C0505C1D01C00014490340B00005000000001F0142501D3D02C054DC0039407014000014B04C0501C000342F01400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert32722 : Covered 32722 32786 :=
  coverBatch (start := 32722) (n := 64) (code := 0x70A40502C1159C000140D05C133140519C07094000149711CDF01C050F55D02C000140704C000EC050000D01C0B014110D400124050BDA5000610141301C0007405000C1044070140B3BC0D00005) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert32786 : Covered 32786 32850 :=
  coverBatch (start := 32786) (n := 64) (code := 0x1C001C4000140002C07000050353314C00014170000B254050A4070000D014000442F01C050000010C00014070341F05C05001AF01C1101400074000000502C49000670146501C000AC050440B03407) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert32850 : Covered 32850 32914 :=
  coverBatch (start := 32850) (n := 64) (code := 0x15B70000007C0501C0002C000140D434074940504C000D40B0147F0EC0003405000070000001453000BF01C050940D0A4000140725C17000050001101C6D0147102C0004C050002F0017B014B501C0B) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert32914 : Covered 32914 32978 :=
  coverBatch (start := 32914) (n := 64) (code := 0x440505C0041C07014353EC1302C0501C0000029014110000700005000E54040D0140004C9D1640502C0704400014000349501C050000B000000140705C6114C0537C0001D51014000002B0D4053C41D) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert32978 : Covered 32978 33042 :=
  coverBatch (start := 32978) (n := 64) (code := 0x340B0140001C490000500000000070140D000000000501C251FC110140B00007034050740005C1F0142902C001C4050440704C43014EF56C0B01C0511C3500000014070001102C050001301C8901400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert33042 : Covered 33042 33106 :=
  coverBatch (start := 33042) (n := 64) (code := 0xD52C05000530BC3B0143D01C0005C0502C0022C07014A30011B0740501C0B0000D0141F000072FC050001702C0001400034000440510C070000B014D32D41D01C0557447000000140707C004CC05) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert33106 : Covered 33106 33170 :=
  coverBatch (start := 33106) (n := 64) (code := 0x1C000140B0F413000050006D044000140D01C173A40500071314070150D04C0B0340501C0000000014000BC0702C0505C0D19C00014130444300005000070000001400000C101C0502C3B11C11) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert33170 : Covered 33170 33234 :=
  coverBatch (start := 33170) (n := 64) (code := 0x14070000D000052240B01CE30150709400000050346B02C130140001D1525C050008B0000701400124114640501C0004C1D0145903407000050A4F1000250140B0000028C0507C07000000142B02C00) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert33234 : Covered 33234 33298 :=
  coverBatch (start := 33234) (n := 64) (code := 0x1C050BC1103435014070000B2B40504C0001C000140D1FC0002C050941F6BC000141701C00034050001D6C40701411000B50AC0501C0D000000158D0000704C050000B04400014000D4251AC0507407) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert33298 : Covered 33298 33362 :=
  coverBatch (start := 33298) (n := 64) (code := 0x2C000140034C0D01C05544170000B0140700089000050342B01C1F01400044B313C05000004DC0D0140B01C000000522D3D000070141302C000EC0501C0012591014610000707405044E90000001400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert33362 : Covered 33362 33426 :=
  coverBatch (start := 33362) (n := 64) (code := 0x2C05000070355B014000001101C0505C2F00013014070001D5FC0502CA301C590140000000034050000B04C170146B01C2B0940538C0D02C0701533074002740501C130000B0142905C0704405) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert33426 : Covered 33426 33490 :=
  coverBatch (start := 33426) (n := 64) (code := 0x20CA700000014000000D0000504C074E4000140B0001F01C0503465184000140702C002D4052FC6701C0D014000A40B000051C40005D990142F01C0002C0500000094070140013C000000501C0010C2B) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert33490 : Covered 33490 33554 :=
  coverBatch (start := 33490) (n := 64) (code := 0x1417044071240502C000341D014002CC290D4051FC071AC110140D04CD301C050000002C000140731447034050440001C0B014130AC000000507C0D0003D0140001C110A40500000194070140B0946D) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert33554 : Covered 33554 33618 :=
  coverBatch (start := 33554) (n := 64) (code := 0x501C1D43C000144F02C07000050001F000130149D0000B000050340700071014000001701C050748904C0D014070016104405000C701C0001400034000000502C13001A50141101C0022C050000B) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert33618 : Covered 33618 33682 :=
  coverBatch (start := 33618) (n := 64) (code := 0xAC070140010C003940501C0002C17014000000700005000000000B0140D185510740500007000650140005C0001C05164000002F014070442504C050000D01D0D0140002C1D000050000063411014B3) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert33682 : Covered 33682 33746 :=
  coverBatch (start := 33682) (n := 64) (code := 0x1C0B000050000020C070141F1C40D02C0501C0005CF1015B104C070AC05035070A50101453000110000502C074CC0D0141307C0001C050000B275B701407034000000511C2501C61015BB3052505C05) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert33746 : Covered 33746 33810 :=
  coverBatch (start := 33746) (n := 64) (code := 0x110000B0153901C1F0000510C3B03407014A7000AD0440501C17000350140B00007094050000004C000141102C3D03405124070001D014000000B01C0531C0D04400014070000002C050004701C00) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert33810 : Covered 33810 33874 :=
  coverBatch (start := 33810) (n := 64) (code := 0x1425000170000504C00074830140001C0D0000502C0000007014290442B1640501C0B2FC0001400000070F40507C1D02C0D01465000E504C050000737C0B014890340001C050440000067014070A413) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert33874 : Covered 33874 33938 :=
  coverBatch (start := 33874) (n := 64) (code := 0x50741F01C000140B05C11000050007F034000140001C000BC0500000000070140D0000B0000501D8507C000141346C0702C05314111C42B0140009459000053EC0705C00014001246101C0502C00) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert33938 : Covered 33938 34002 :=
  coverBatch (start := 33938) (n := 64) (code := 0x4341F0140700000000055840B01C13014111940D0A40513C4302C250140001C1D0000503400044070153D19C0005C0501CEF0000D014350000700005000130BC6D0140B0343B0000509407224000141F) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert34002 : Covered 34002 34066 :=
  coverBatch (start := 34002) (n := 64) (code := 0x2C0001C0504C0068C00014071640B1FC050000001C110141D0000002C050003D000BF0140D01C250D4050454B0000701400274170340501D190AC00014000EC07000053A40B0000001400000134E405) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert34066 : Covered 34066 34130 :=
  coverBatch (start := 34066) (n := 64) (code := 0x5C0702D6F014000000001C05000291240B0140704C0D000050001101C170142B0000007C05034001B4000140B01C000440500025074070143B02CC513C0501C000A40001411034070000514C613042F) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert34130 : Covered 34130 34194 :=
  coverBatch (start := 34130) (n := 64) (code := 0x14000000002C0500007044130147F0015D01C0534C000343D01407000001940502C0001C290140D11C0059C050740B6DC000140001C00034050BC1302C0701417000006EC0501C0D0000B0140000007) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert34194 : Covered 34194 34258 :=
  coverBatch (start := 34194) (n := 64) (code := 0x31C0504C007049D0140028C0005C0504407000530140B20C0D01C053BC0007C000140702C11074050341701C3B014000000B04C05000000000D0142901C0002C050D4000000701497034130000501C11) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert34258 : Covered 34258 34322 :=
  coverBatch (start := 34258) (n := 64) (code := 0x153729C070000502C001FC000143D04C17044050000703459014670740001C050019902CE901407094002540505C4901C0B0151500000034050AC000448B0141D01C0038C051B40D000070140B) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert34322 : Covered 34322 34375 :=
  coverBatch (start := 34322) (n := 53) (code := 0xA400014070011904C050000B01C000140000000000050001102C000140001C130AC0513C35000070140D34C000440501C00000290142504C070340543C0007C00) (by decide +kernel)
theorem group10 : Covered 31250 34375 :=
  (((((cert31250.join (cert31314.join cert31378)).join (cert31442.join (cert31506.join cert31570))).join ((cert31634.join (cert31698.join cert31762)).join (cert31826.join (cert31890.join cert31954)))).join (((cert32018.join (cert32082.join cert32146)).join (cert32210.join (cert32274.join cert32338))).join ((cert32402.join (cert32466.join cert32530)).join (cert32594.join (cert32658.join cert32722))))).join ((((cert32786.join (cert32850.join cert32914)).join (cert32978.join (cert33042.join cert33106))).join ((cert33170.join (cert33234.join cert33298)).join (cert33362.join (cert33426.join cert33490)))).join (((cert33554.join (cert33618.join cert33682)).join (cert33746.join (cert33810.join cert33874))).join ((cert33938.join (cert34002.join cert34066)).join ((cert34130.join cert34194).join (cert34258.join cert34322))))))

end CubicPacked320

end

section

namespace CubicPacked320
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert34375 : Covered 34375 34439 :=
  coverBatch (start := 34375) (n := 64) (code := 0x140B4E4000000500007000670141302C1701C050002B04400014072CC0B000050009701C1F0143B0000D02C0505C00000000140001C6100005034F10000701443044FB29C0501C000000D0156F00007) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert34439 : Covered 34439 34503 :=
  coverBatch (start := 34439) (n := 64) (code := 0x50000B04C11014290348B000056940702C3D0141D05C2F01C05044130000B0140700000000051AD8D01C830150D094110000504C001C4000140B01C00000050015D10C070150702C000340501C00) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert34503 : Covered 34503 34567 :=
  coverBatch (start := 34503) (n := 64) (code := 0x5C00014003140713C050D40D2741D0144911C0002C050AC0759C3B0141737C1F01C05000005FC6D014070000D0000502C0001C00014110000005C050340B25C000140001C6507C050000002C0701400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert34567 : Covered 34567 34631 :=
  coverBatch (start := 34567) (n := 64) (code := 0x6C4D30A40501C170000B014130340700005000000EC000140022C251240500007000000140B0440001C05074BF034000140702C00464050006101C110140D0D40B0000507D25000530157501CAD02C05) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert34631 : Covered 34631 34695 :=
  coverBatch (start := 34631) (n := 64) (code := 0x440004C07014000F4004CC0501C0D1B4000142F704071FC0502C1300151014000000007405000073C4170140013C0D01C0504C0002C0001407000003EC050341101C0B0140005C1D0000528C290AC0D) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert34695 : Covered 34695 34759 :=
  coverBatch (start := 34695) (n := 64) (code := 0x159901C3D044050EC00000070140B0340004C0501C000001F0141102C07000052D4000D4590148B0000B000050000703400014254040001C0525400000000140704C00000050006D01C000141756C00) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert34759 : Covered 34759 34823 :=
  coverBatch (start := 34759) (n := 64) (code := 0x340502C0029C000141301CE3394050000B094070141F0000005C0501C0002C11014000BC070000531C6B2FC0B014670000D00005044075BC130146107C4901C05034001640001407000110EC050002B) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert34823 : Covered 34823 34887 :=
  coverBatch (start := 34823) (n := 64) (code := 0x1C0D0140002C430D405000000742F0140001C0B000055741300007015A30941702C0501C11000A301429000070000504C1D034000140020C000440502C0714C000140D0003B01C050BC0B4DC2501407) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert34887 : Covered 34887 34951 :=
  coverBatch (start := 34887) (n := 64) (code := 0x34050740001C17014000A40004C053140D0440B0140001C2B000050000043C070157F05C130000501D3D000000140B000070000507C003BCB30140002C29000050340711C00015330000B01C05) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert34951 : Covered 34951 35015 :=
  coverBatch (start := 34951) (n := 64) (code := 0xAC006440D014072242502C050001F01C000140003400000050440037CAD0140001C1D0A40502DAF13C0701417000110000501C0B034130143B000075D4050006702C8B0140D0740005C050000704C0B) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert35015 : Covered 35015 35079 :=
  coverBatch (start := 35015) (n := 64) (code := 0x140028C0001C05000110001F014071240010C050000D01C000140B0AC00044050D4000011B015B701C710000504C0000007014110000B0000501C4F1943D014000000702C0503400045850140000017) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert35079 : Covered 35079 35143 :=
  coverBatch (start := 35079) (n := 64) (code := 0x1B405000072D40D0141F0000001C0502C003041D01407034C50000505C0B01D5B014250441300005001C902C3B0142F01C000000500053034070140004C0020C0501D15000000140D000070000504400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert35143 : Covered 35143 35207 :=
  coverBatch (start := 35143) (n := 64) (code := 0x94000140B05C1F0340500007000000144702C1101C051C40D0BC65014070000B16405464EF01C00014000000002C05074005EC130143D01C0D31C050001105C07014DF000000000501C0004C0001400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert35207 : Covered 35207 35271 :=
  coverBatch (start := 35207) (n := 64) (code := 0x7044050000B0000D0141709400000053A40702C00014110340001C052243B0000B014070000005C0504C0001C00014490F400000054042B034250140B01C590000500017000070140D02C1D00005) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert35271 : Covered 35271 35335 :=
  coverBatch (start := 35271) (n := 64) (code := 0x1C1F000710140004407034050008B4347F014C10005302C050940769411014000741301C050000007C2F014070A4170000502C0001C000153904C0D124050000B000000141D01C11000050340002C07) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert35335 : Covered 35335 35399 :=
  coverBatch (start := 35335) (n := 64) (code := 0x14132542B0000501C0028C0B0140016407000050BC000001701400035610D40552C07000430140B0008901C0514D75000130140702C4F044050AC0001C1D014F11C40B0A40520C4904C000140D01C2F) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert35399 : Covered 35399 35463 :=
  coverBatch (start := 35399) (n := 64) (code := 0x2C0500025000070146D000000340501C1304467014000000737C0502C0D05C2B0140007C000000504C076C46B014590000001C050001D02C00014070440D38C0556D1901C0B014E513C1F25C0503400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert35463 : Covered 35463 35527 :=
  coverBatch (start := 35463) (n := 64) (code := 0x614110140001C3B04C0507400000070140B000003040501C00000000149502C0707C050F4172B400014000000B000054940700000014A304D0101C0511C29035990140719C35000050008301C000140D) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert35527 : Covered 35527 35591 :=
  coverBatch (start := 35527) (n := 64) (code := 0xEC000740502C11000000144F01C17034051AC0B0000701400001070440501C0D02C000153D2FC070000505D7B0000B0141100065724050D40773400014000000D01C050001F04417014070740000005) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert35591 : Covered 35591 35655 :=
  coverBatch (start := 35591) (n := 64) (code := 0x340001C290142B02CA700005000130000D0140001C0B000051249D07C070141D0340002C0501C0034C25014B53C4074E405000430BC1101400000000AC0502C070341F014000006B01C050440B05C00) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert35655 : Covered 35655 35719 :=
  coverBatch (start := 35655) (n := 64) (code := 0x14070000004C050940001C00014AD0001103405000C10000B0141701C13184050000D3EC07015153A4003140501D4B0004F0140B04C0705C05000110743B0141F02C0D0000558407001A5014130A40B) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert35719 : Covered 35719 35783 :=
  coverBatch (start := 35719) (n := 64) (code := 0x1C050341719C47014070BC0002C050001D01C0D0141107C000000500000000000140001CBF0000502C000440701400124290000501C0B0EC000144300007274050002502C2F01461000002240500007) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert35783 : Covered 35783 35847 :=
  coverBatch (start := 35783) (n := 64) (code := 0xD40B0140D0440001C0505C1300125014070015B034050000001C110140B2D4000940504C0D000170153701C00074050443B00007014670000B2CC0501CA310CD30143505C0702C050006D001AF01425) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert35847 : Covered 35847 35911 :=
  coverBatch (start := 35847) (n := 64) (code := 0x1D04C05034070002B014000F40001C0502C6B0000D014074CC1314C051940B01C000140003400000050A40002C00014C501D5D044050001F46C07014000AC000000501C000356F014110000700005) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert35911 : Covered 35911 35975 :=
  coverBatch (start := 35911) (n := 64) (code := 0x97000E50140B0003D1FC0500007045B70149D02C0001C0513CA7254FB0140711C0B2FC055EC0D01C13014000000002C051B4170001F015BB01C0059C050002F04C070140010C0D1AC0501C6500011) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert35975 : Covered 35975 36039 :=
  coverBatch (start := 35975) (n := 64) (code := 0x144922C070F4050340B0AC0001400000B5000050440702C0D0140043C1701C0504D510000B01407034110BC05000AD01D190141F000000000505C1D52C000140B01C00000050946703407015CF02C00) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert36039 : Covered 36039 36103 :=
  coverBatch (start := 36039) (n := 64) (code := 0x4C0501C11000170140D07C071240507400224000142F0001302C050000725D610140005C2501C050000D195070140704C1F11C0502C9501C0001429494DF13C050000B044000141301C0D29C050D400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert36103 : Covered 36103 36167 :=
  coverBatch (start := 36103) (n := 64) (code := 0x2C0701400000000740501C2B05C0B0148B0EC0700005000490000D01400044EF0000500007000130140B0341D01C0500025394110140702C59000050000001C35015910000B05C050443D0346101400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert36167 : Covered 36167 36231 :=
  coverBatch (start := 36167) (n := 64) (code := 0x1C2902C0507C131FC070140D20C110940501C171ACC7014002CC070340502C00000000141D0BC2B0000514C0700000014000D40001C050001102C9701407000000000511C0001C0B014000000D04405) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert36231 : Covered 36231 36295 :=
  coverBatch (start := 36231) (n := 64) (code := 0x2540007C000140001C670000503400000070140B13C130000501C000940D014D302C0700005184000441F014A70340B000055BC0700017014000006D01C05000000742B0140700000000050A44701C3B) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert36295 : Covered 36295 36359 :=
  coverBatch (start := 36295) (n := 64) (code := 0x1400044006C40502C43000000140D01C830000537C0B0D40701400001670340501C0002C130141F09407000050440D0000B0140041C2F544050740704C00014000001101C05000000ED4B0140707C0D) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert36359 : Covered 36359 36423 :=
  coverBatch (start := 36359) (n := 64) (code := 0x434050001301C250141702C0010C05034E50A4000146501C0B0000504C1131C07014E91B41F02C0501C000008B01400034070440509400000710143D000000000502C070AC29014115840001C050000B) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert36423 : Covered 36423 36487 :=
  coverBatch (start := 36423) (n := 64) (code := 0x3400014071FC1D000050002F01C470140D0001320C05000007040B0140001D7F0340500000000070142B04C1746C0501C0D000890140B04407000050EC35000000141302C000BC0505C07724110141D) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert36487 : Covered 36487 36551 :=
  coverBatch (start := 36487) (n := 64) (code := 0x1240B01C055D55B00000014070000002C050340001C17014004F400000050001F0000D0149701C110000502DA3000070142F0343D2540501C0B04CDF015010A40743C050002B02C1D0140019C0009405) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert36551 : Covered 36551 36615 :=
  coverBatch (start := 36551) (n := 64) (code := 0x70340B015A56440001C050000013C0001407001390440504C0001C1F0140B0002903405000C7000E30141101C000EC053C40D16407014170000B0000501C1D04400014EF0000702C051AC0000000) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert36615 : Covered 36615 36679 :=
  coverBatch (start := 36615) (n := 64) (code := 0x14530000D05C050000709400014000001301C0502C0012400014070456F000050000B01C0D0140004C3B184050000002C110140001C000000500000000070141307C000000501C8B494C50155159C07) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert36679 : Covered 36679 36743 :=
  coverBatch (start := 36679) (n := 64) (code := 0x194051FC59034350140B3EC110740500007000000140D02C1F01C050A4002FC13014070EC0B0340505CB501C2B014000001D02C0513C0D04CB30140001C0007C05001B100007014000D4890440501C13) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert36743 : Covered 36743 36807 :=
  coverBatch (start := 36743) (n := 64) (code := 0x1C40001461074074DC050000B19C000141105C00000050340702C000143B29C0001C050943D0440B01407000001240531C5301C00014000353311C0507C00405150140B01C0004C05001B705C0701400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert36807 : Covered 36807 36871 :=
  coverBatch (start := 36807) (n := 64) (code := 0x2C250000501C00034000140000007000050001F1B4110140D2540002C055FC070F41D0140004C4301C05045BB0AC00014070000005C0502C0D01D8D0141346411000050000B075750140001C9D00005) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert36871 : Covered 36871 36935 :=
  coverBatch (start := 36871) (n := 64) (code := 0x3141702C07014002B40D13C0501C250000B0142B0000734C05034112D413014354340000005000072CC0D0140B0000001C050000004C000140702C17094050740001C00014110000B0AC0511C13000A7) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert36935 : Covered 36935 36999 :=
  coverBatch (start := 36935) (n := 64) (code := 0x140001CFB02C0505C00034070141F0A4530BC0501C00000000140D0000719C0502DCF20C170152500000034050000728C00014950440001C050000D02C000140705C2904C050000001C0B0142F00049) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert36999 : Covered 36999 37063 :=
  coverBatch (start := 36999) (n := 64) (code := 0x500035000000140001C0D0000504489544070140B000006140501C00304000140002C070A40514C0005C0D015670740B07C051B4070BC00014130340001C050000000000014070002B394050EC11) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert37063 : Covered 37063 37127 :=
  coverBatch (start := 37063) (n := 64) (code := 0x1C000141D094C50000502C00034B50140001D7B0440543C0B194070140D0000022C0501C0002C8301411000070340507C1704C0B0144300035000050A407044530144F0000001C05000135841D01407) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert37127 : Covered 37127 37191 :=
  coverBatch (start := 37127) (n := 64) (code := 0x16400000050001F01C61014A302C0D0000504C000002B0146B01C0B224050342907407014000000002C0501C0007C0D0150D000070000505C0010C00014000342504C0502C070002F0155B0AC0001C05) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert37191 : Covered 37191 37255 :=
  coverBatch (start := 37191) (n := 64) (code := 0xB0A4170140714C110F4050000001C00014000000000005074000000B0140D01C0000005000002B407014000008B0340501C11000290140B5D407000056DC0D000000140002C0004405634071AC00) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert37255 : Covered 37255 37319 :=
  coverBatch (start := 37255) (n := 64) (code := 0x141F0000B01C052CC0005C00014070D40D02C0525C0001C13014BF0002F00005034000455D0141701CE50940502C0004C07014000EC1D28C0501C0B00000014000340705C0534C1302CF1014290441F) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert37319 : Covered 37319 37383 :=
  coverBatch (start := 37319) (n := 64) (code := 0x50F4073BC0B014250746101C0504C17034110140700000274057040001C000140B52D1507C050450F13C000141D01C000340500000094070140022C0B04C0501C0D0D443014000000702C050003D) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert37383 : Covered 37383 37447 :=
  coverBatch (start := 37383) (n := 64) (code := 0x14650001341C050000700059014AD7240D01C0502C11000000140704D85304050340B01C1D0140073400044051C49702C0D0141301C47000050004F0000701411034000A40501C1F0740001453) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert37447 : Covered 37447 37500 :=
  coverBatch (start := 37447) (n := 53) (code := 0x1701C0001400000110000502D7B4F4000140001C0D04C050BC0B00007014000741F0940501C6D02C35014000000700005000110AC0B0140038C17000052740700047) (by decide +kernel)
theorem group11 : Covered 34375 37500 :=
  (((((cert34375.join (cert34439.join cert34503)).join (cert34567.join (cert34631.join cert34695))).join ((cert34759.join (cert34823.join cert34887)).join (cert34951.join (cert35015.join cert35079)))).join (((cert35143.join (cert35207.join cert35271)).join (cert35335.join (cert35399.join cert35463))).join ((cert35527.join (cert35591.join cert35655)).join (cert35719.join (cert35783.join cert35847))))).join ((((cert35911.join (cert35975.join cert36039)).join (cert36103.join (cert36167.join cert36231))).join ((cert36295.join (cert36359.join cert36423)).join (cert36487.join (cert36551.join cert36615)))).join (((cert36679.join (cert36743.join cert36807)).join (cert36871.join (cert36935.join cert36999))).join ((cert37063.join (cert37127.join cert37191)).join ((cert37255.join cert37319).join (cert37383.join cert37447))))))

end CubicPacked320

end

section

namespace CubicPacked320
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert37500 : Covered 37500 37564 :=
  coverBatch (start := 37500) (n := 64) (code := 0x141D0340001C0522D3910C49014070002F0000505CE501C000141102C000000500000034530142B01C0B1C40500000044070140D0000002C0501C0009400014E9494070340500000000130140005C00) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert37564 : Covered 37564 37628 :=
  coverBatch (start := 37564) (n := 64) (code := 0x4040502C076BCAD014000449701C050000B04C000140712400000051B40001C110151B0EC0D00005000136C40B0140001C29000050342F05C070140014C000000501C1D20C0D0140B09407000050F400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert37628 : Covered 37628 37692 :=
  coverBatch (start := 37628) (n := 64) (code := 0x7C000141702D5D00005000070D4000144710C0B01C0507471634DF0140741C9D02C050001101C1F014590000000005000000004F0140D01C130440502C1752C070146B4DC000340501C0B0006501411) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert37692 : Covered 37692 37756 :=
  coverBatch (start := 37692) (n := 64) (code := 0x4C07000050940D02C000142F0002B07405000070440B0141311C0001C0518400000E3014070000D25C050A40001C000140B0001D00005034000016F0140001C000D40505C000BC070140007C0B59C05) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert37756 : Covered 37756 37820 :=
  coverBatch (start := 37756) (n := 64) (code := 0x1C0000011014000340702C050002904C170140000000000050440714DA3014000001F01C0502C130342B0140705C11000053C40B01C000140D000001B40504C2502C3D0140001C61034050000000007) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert37820 : Covered 37820 37884 :=
  coverBatch (start := 37820) (n := 64) (code := 0x1501000001FC0501C0D0ED61014000AC07224055EC0005C590140B0BC4304405000070001D0140002C0D01C053140000000014070000B000050340001C000140037C7102C0507C000440D0142501C00) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert37884 : Covered 37884 37948 :=
  coverBatch (start := 37884) (n := 64) (code := 0x5C0519C3B73C07014650340043C0501C0000000014134540774C0513C0B00000014000446D000050000702C00014000008B01C05000001640B0140700000000050740001C13014003EC000340504449) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert37948 : Covered 37948 38012 :=
  coverBatch (start := 37948) (n := 64) (code := 0x140B01C17000050D40D04C070142B02C110000501C9D6641F014890A4070000505C13000B5015195740D02C051C40730467014000953701C050341100017014071AC000AC0502C6101C0D01483) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert38012 : Covered 38012 38076 :=
  coverBatch (start := 38012) (n := 64) (code := 0x29044054CC0B000950140001C1D5440525C5302C07014110000004C0501CF10000B014000000710C050002B0340001400074130A40500007000000140B07C0001C050944705C000140702C0003405) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert38076 : Covered 38076 38140 :=
  coverBatch (start := 38076) (n := 64) (code := 0x2F01C000141D0440B000050000D2B4000141301C1F02C05000000000701400000251840501C002246B014430000705C0502C00001B7014000003B07C0503407000130146D0001101C050A41702C0D) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert38140 : Covered 38140 38204 :=
  coverBatch (start := 38140) (n := 64) (code := 0x140720C4F000050000001C0B0140003400000052CD1B000000159101C000000512411074070140B000E331C0501C2503515014C102C070440504C00000000140D0000B194050000768C000141100000) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert38204 : Covered 38204 38268 :=
  coverBatch (start := 38204) (n := 64) (code := 0x1C0505C0000047014071C400094051AC0D01C2B0143513C0004C0502D5B00017014BF01C00000050F40B000070143B4340D0000501C0002C00014250440700005034000000B014AD04C000000500007) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert38268 : Covered 38268 38332 :=
  coverBatch (start := 38268) (n := 64) (code := 0xD014000008301C0514CA33C41F0140703400074050440001C000140002C00000050003D05C000144F01C0B4DC050000003407015C90BC1D02C0501C9537C130140D00007000050003525C000155D) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert38332 : Covered 38332 38396 :=
  coverBatch (start := 38332) (n := 64) (code := 0x1FC000340502C0704DCD0141F0740001C050000B0AC6D0140700000044055D41301C2F015510957F0000534C170000B0141101C0D3040504D9900007014000A4000000501C00044000140B0000700005) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert38396 : Covered 38396 38460 :=
  coverBatch (start := 38396) (n := 64) (code := 0x194000000D0146702C1F20C050BC070013D014000340B01C05000000EC3D014070442902C050000001C1D015250001307C0505CA7034110150701C003EC0502CC5000070140D04C2F0000501C0B07417) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert38460 : Covered 38460 38524 :=
  coverBatch (start := 38460) (n := 64) (code := 0x140016407034052540002C000141359C1100005000070000B0140005CE901C050D41D0000001407184470000507C6501C000140B0000D19C0500011000130150D01C432CC05034003BC07014002D40B) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert38524 : Covered 38524 38588 :=
  coverBatch (start := 38524) (n := 64) (code := 0x440501C1F04C0D014490000702C050EC6B13C350141103519000050A40700000014170000001C0502C0004400014076442B11C0504C0B01C000140031C0005C05000D302C000140D01C00094051FC29) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert38588 : Covered 38588 38652 :=
  coverBatch (start := 38588) (n := 64) (code := 0x701400044000340501C1719400014000F40704C050AC0D14C110140B000BF6EC050000722C000142502C1301C05044E30A400014070740B000050000001C000142F04C1102C05034430002B0141F) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert38652 : Covered 38652 38716 :=
  coverBatch (start := 38652) (n := 64) (code := 0x1C000EC052240009407014133943D1C40501C00000290154B03407000051B40B000000140007C00000051840702C17014530ACB301C0513C000340B01407000B541C0511D0F01C000140D05C1F10C05) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert38716 : Covered 38716 38780 :=
  coverBatch (start := 38716) (n := 64) (code := 0x3A40004C1D0140B01D1B034054F400044070140002D150000501C0D00000014000000707C055FC0007400014292740002C0504C0705D39014000440D01C0528C0072425014070EC0014C0502C1D01C11) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert38780 : Covered 38780 38844 :=
  coverBatch (start := 38780) (n := 64) (code := 0x14170BC61000056640B34C0D0140001C8904C050448302C07014000340005C0501C000000B014000000773C0500000164000142B0004946405000070342F0140B04C2901C050001F74D8D0140702C25) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert38844 : Covered 38844 38908 :=
  coverBatch (start := 38844) (n := 64) (code := 0x50F41101D01014130000B03405000351AC00015AF01C0002C050000D07C07014002CC170A40501C0077C0001411000072D40502C0058413014E50000D1B40505C070441F014650000001C050342B) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert38908 : Covered 38908 38972 :=
  coverBatch (start := 38908) (n := 64) (code := 0x2C9D01407000950000519C2501C0B0155B0742F000054DC1320CA30140001C4F000050013329C070140B05C000000501C00000110141D02C07094050A400034000141F0000B61405044070F4490140D) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert38972 : Covered 38972 39036 :=
  coverBatch (start := 38972) (n := 64) (code := 0x17B01C050006143C000140710C1103405000DF01C000142507C2B0000502C0D000D3014F101C130000546C0B0EC070141713C000000501C1102C670140004C0700005000000940B014000000004405) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert39036 : Covered 39036 39100 :=
  coverBatch (start := 39036) (n := 64) (code := 0x340707400014131253D01C05000000000D014070000007C050001701C830144702C000BC052741D044350140001C0B184050000000007014E36949702C0501C00034000144F28C071FC050740004C00) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert39100 : Covered 39100 39164 :=
  coverBatch (start := 39100) (n := 64) (code := 0x140D044170000502C07000000142F1B40001C0507C0B00011014070AC000000505C0D01D7F0140011C0000005045C10000B0140001C00000053041F000070143D0000D0740501C000BC000140B00007) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert39164 : Covered 39164 39228 :=
  coverBatch (start := 39164) (n := 64) (code := 0x503400000C70146102C0004C050940707C0D014003A40B01C052FC1112453014070341302C05000FB01C00014000A447044050016F0AC1F0149501C250000502C0003407014110009D0000501C0B) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert39228 : Covered 39228 39292 :=
  coverBatch (start := 39228) (n := 64) (code := 0xD4710140D0000725C056353702C00014173C429034052D4070000B0142B0BC0001C050000D00000014070005905C050000001C130140B0443D11C05001CF000000143501C0D0A4051AC1704C0701400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert39292 : Covered 39292 39356 :=
  coverBatch (start := 39292) (n := 64) (code := 0x6BC0B0AC0501C000001D0140007C0702C050441338C0D014000008B000050000743400014830341101C0502C000740001407000170D4050000B01CC1014891C400000050BC0002CE50140001D8500005) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert39356 : Covered 39356 39420 :=
  coverBatch (start := 39356) (n := 64) (code := 0x5C11000070140D0ED0104C0501C0031C00014005440703405000BF574170140B0001310C0507407000000141102C2F01C0500000094000140704C0B000051942901CB3014000000D02C0511C0028C00) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert39420 : Covered 39420 39484 :=
  coverBatch (start := 39420) (n := 64) (code := 0x141301C2B00005034B50000701467314DF0000501C0014C0D0145904407074050000B05C000144303400000050F40702C11014001840001C050AC000000B014070941D3BC050440001C0001400000F1) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert39484 : Covered 39484 39548 :=
  coverBatch (start := 39484) (n := 64) (code := 0x513C2F07C290140B01C1105C0500013000070140002DA50340501C6500025014005FC070000504C0D10C1F014530000002C0500007000000141D3040001C0525C9D0003B014070000D0440502C00) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert39548 : Covered 39548 39612 :=
  coverBatch (start := 39548) (n := 64) (code := 0x1D67015330AC4904C050340B11C610141101C1745405000C702C070142946C135BC0501C000440B0141F034070000505D0D2CC1D0148B04C0058405000070EC350140B1FD2501C0529C6B0341701407) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert39612 : Covered 39612 39676 :=
  coverBatch (start := 39612) (n := 64) (code := 0x2C00000050000001C590140D0000B00005124000BC110140001D8D02C05000670AC07014000001F13C0501C0D3A413014000D4070000502C2525400014000001152C050000704C00014000000D01C05) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert39676 : Covered 39676 39740 :=
  coverBatch (start := 39676) (n := 64) (code := 0x753D02C000140772400000050341301C0B014000000009405000114E40D0141701C000000504C00164070140B034EF0440501C00000430140002C0705C050015D0007F014110000B0740507C0703400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert39740 : Covered 39740 39804 :=
  coverBatch (start := 39740) (n := 64) (code := 0x14006140001C05000170440001407224610000541C0001CBF0143D38C130340502C1F0942F0144701CA7000050A40B0000701400044000000501C0002CB50150F074071C4050005907C0B0141313C0D) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert39804 : Covered 39804 39868 :=
  coverBatch (start := 39804) (n := 64) (code := 0x50000700000014350000001C05034292B400014070F400000053140001C0D0140002C110EC0577C0025C130151501C0B00005000005D4070149D79C2B02C0501C0004D370140005C070D40500011) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert39868 : Covered 39868 39932 :=
  coverBatch (start := 39868) (n := 64) (code := 0x348B014000000068C0502C070001D0140D0003D01C051640B00089014070003B0340504C0001C290141100000000050000D05C0B0146501C470000509435044070140007C006940501C001AC000140B) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert39932 : Covered 39932 39996 :=
  coverBatch (start := 39932) (n := 64) (code := 0x704C0514C1D0002B0156F02DBB0F4050340746400014000440B01C052542F0000D0140756C0002C050740001C1101400034000000520C17000000142901C7F07C0502C430000701413000004F405) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert39996 : Covered 39996 40060 :=
  coverBatch (start := 39996) (n := 64) (code := 0x1C0B0340001400000070BC050000002C000140D1959900005000070000B014000A41701C0522425000130140700000000053940D01C4F0140B000001840505C0004C670142F01C1D044050000000007) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert40060 : Covered 40060 40124 :=
  coverBatch (start := 40060) (n := 64) (code := 0x140043C0B0940501C130AC17014110000702C050341F0000001400074000000504C070440D0140005C6D01C0502C000BC0001407034000A4050000B01C000141D000653A4050000002C000144301C00) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert40124 : Covered 40124 40188 :=
  coverBatch (start := 40124) (n := 64) (code := 0x4C0511C3D0340701585000714040501C4905C110140D1AC07000050008B000000140B19C590340504407000000141702C8901C056440D0001D014070000B000050000001C00014130D5CD02C050A400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert40188 : Covered 40188 40252 :=
  coverBatch (start := 40188) (n := 64) (code := 0xED25014EF01C0D000056C42B074070141F1B5CF0000501C110000001400094071940538C0B0000D0157500000044050000702D1901400034A301C050007F04C0B0140716400000051C43B01C2501400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert40252 : Covered 40252 40316 :=
  coverBatch (start := 40252) (n := 64) (code := 0x172540507413034000140B01C1F00005001670A4070140D02C0029C0501C005FC000140041C0703405094000D40001497045A302C050000700017014000000001C050EC005BC11014070000004C05) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert40316 : Covered 40316 40380 :=
  coverBatch (start := 40316) (n := 64) (code := 0x2C0001C000140005C0D4E4050440B000000145901C1300005034AD02C0701435000110000501CE90000B0145304C070000507C0019C7101400034C71FC050000705C2B0140B0740001C050001100000) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert40380 : Covered 40380 40444 :=
  coverBatch (start := 40380) (n := 64) (code := 0x140702D51000056EC1F01C43014170000B0440528C25000000140D01C9502C050000000007014110AC000340501CC507C000151B664070EC0502C0D04449014000A400094050000700000014A725CE3) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert40444 : Covered 40444 40508 :=
  coverBatch (start := 40444) (n := 64) (code := 0x1C050001302C1F014073EC0D0000510C0001C0B014670446B0000503400000000142501C290BC0534C00000070140B494177040501C000757B0147F02C0739405044C10AC00014001240B04C0505C07) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert40508 : Covered 40508 40572 :=
  coverBatch (start := 40508) (n := 64) (code := 0x94590141F0001101C050001D034000140700013000050000001C170140D000000000502C00000000142B01C00034050740B37C070140005C350F40501C0D02CA30141331C0704405001910BC0B01400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert40572 : Covered 40572 40625 :=
  coverBatch (start := 40572) (n := 53) (code := 0x7C890140001C0000005044250340701400000000000501C4F25D750140D0000704C050EC0B0001D01435000A7034050000702CC5014000001301C0505C0D11C0B) (by decide +kernel)
theorem group12 : Covered 37500 40625 :=
  (((((cert37500.join (cert37564.join cert37628)).join (cert37692.join (cert37756.join cert37820))).join ((cert37884.join (cert37948.join cert38012)).join (cert38076.join (cert38140.join cert38204)))).join (((cert38268.join (cert38332.join cert38396)).join (cert38460.join (cert38524.join cert38588))).join ((cert38652.join (cert38716.join cert38780)).join (cert38844.join (cert38908.join cert38972))))).join ((((cert39036.join (cert39100.join cert39164)).join (cert39228.join (cert39292.join cert39356))).join ((cert39420.join (cert39484.join cert39548)).join (cert39612.join (cert39676.join cert39740)))).join (((cert39804.join (cert39868.join cert39932)).join (cert39996.join (cert40060.join cert40124))).join ((cert40188.join (cert40252.join cert40316)).join ((cert40380.join cert40444).join (cert40508.join cert40572))))))

end CubicPacked320

end

section

namespace CubicPacked320
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert40625 : Covered 40625 40689 :=
  coverBatch (start := 40625) (n := 64) (code := 0x14070AD3D6C40520C1101C000149D04C6D0000500000000170140B01C0D0440500000584070141302C000D40501C1D434000141105C073BC0513D150000D0143D1AC2902C05000070440001400034F1) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert40689 : Covered 40689 40753 :=
  coverBatch (start := 40689) (n := 64) (code := 0x1C0507400094130140707C710000502C0001D1B015D3000000BC052240B034BF0140001C000A405124A302C070140D0001F0000501C130000B014170F407034050000000097014001B4000740504407) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert40753 : Covered 40753 40817 :=
  coverBatch (start := 40753) (n := 64) (code := 0x6DC000140B0000001C0531C83000000140702C110000537C0001D5D014590000B4CC05000170006B0140001C0002C050353727407014000003D0AC0501C110BC0D01400074070000502C003A40001400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert40817 : Covered 40817 40881 :=
  coverBatch (start := 40817) (n := 64) (code := 0x34350440507C070018D015E704C1701C056640002DEB014070EC00000050942901C0B014130008914C0505C1F044000140D01C430F40500000000070140B1257B0340501C7F19C170140002C0700005) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert40881 : Covered 40881 40945 :=
  coverBatch (start := 40881) (n := 64) (code := 0xD07C13014000440B000051AC0720C1D0143B05CD301C050000004C110140711C0D614050000001C1F01400184000000502C13074290140001C2B3C4050000B7040701400000110000501CA702C2F) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert40945 : Covered 40945 41009 :=
  coverBatch (start := 40945) (n := 64) (code := 0x140003407454050001D0000B0140000000000050000700000014175D59101C050AC1103400014070D44704C050740001C000140D02D4B044050BC43000DF0140001C0B034050000056C070141107CC5) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert41009 : Covered 41009 41073 :=
  coverBatch (start := 41009) (n := 64) (code := 0x2C0501C0D1242B015AF04C0700005000650448301425000002B40502C0700000014131C40D01C050000B1657F014070A4A311C050340001C00014B50441710C05001B10940B0144F01C1D07C0541D19) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert41073 : Covered 41073 41137 :=
  coverBatch (start := 41073) (n := 64) (code := 0xEC07014C10340019C0501C000D4000140B00007000050440004C00014BF02C53000050000703417014002740B01C051841300000014070000002C050008901CE30141D05C000340504C2F0000001435) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert41137 : Covered 41137 41201 :=
  coverBatch (start := 41137) (n := 64) (code := 0x1C000000502C0D0AC070150F3BC950000501C0B000000140000007044050001F02C3D014000000D04C050000705C0B014110000001C05034671B41D01407694130D4050EDB701C0D0140B25C002CC05) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert41201 : Covered 41201 41265 :=
  coverBatch (start := 41201) (n := 64) (code := 0x434AD000000140001C61000050946B074070140037C0B05C0501C000001F014130440702C050004903400014002D4000000500007000110140D5EC2501C0502C291FC000140700000034050440B01C13) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert41265 : Covered 41265 41329 :=
  coverBatch (start := 41265) (n := 64) (code := 0x140000000304050740D02C00014A701C113A4050000004C070141F2FC170000501C6D0A4000140025407000050001313C000140B000000EC050340779C000140002C0001C0504C250000D0140710C0B) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert41329 : Covered 41329 41393 :=
  coverBatch (start := 41329) (n := 64) (code := 0x44050000001C17014000340002C0500000001670141101C1F0000538C00464070140005C1D04C0501C0003400014000BC07644050000B000A30140D0001307C050000702C00014EF0746701C0500000) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert41393 : Covered 41393 41457 :=
  coverBatch (start := 41393) (n := 64) (code := 0x4CC0B014070448B164050AC0D01C47014000003D5BC053C400000110140B01CB54040527400000070141702C0D0000501C00094000140000007000050340029C2B014956BC1102C05124070000D014FB) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert41457 : Covered 41457 41521 :=
  coverBatch (start := 41457) (n := 64) (code := 0xA40001C050BCC10000001407034000F40502C1701C1D01400000BF000050000B000000143B01C591C40519C1302C0701400000290440501C000740B0140D094070000504CE914C00014110001703405) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert41521 : Covered 41521 41585 :=
  coverBatch (start := 41521) (n := 64) (code := 0x7000490140B1944301C0534C0D0441F0140702C000A40505C0001C25014470000B04C050000046C000140001C0D02C050740000007015CD044130000501C000AC0001539164074F40502C000000D) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert41585 : Covered 41585 41649 :=
  coverBatch (start := 41585) (n := 64) (code := 0x140004C00000050F407000670141F0340001C050442F02C3B01407001A5000050000001C0B0142B11C11074050A400034000157B01C65000056DC0005C070140B000003940501C00000130140002C07) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert41649 : Covered 41649 41713 :=
  coverBatch (start := 41649) (n := 64) (code := 0x34050001100125014170000B0AC050000704C00014350000001C050000000000014070740005C050001301C00014116140D07C0502C25184000142F01C4F000050340B044070141D3EC000000501D61) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert41713 : Covered 41713 41777 :=
  coverBatch (start := 41713) (n := 64) (code := 0x2C0D01400000070D4052B43B0000B014000346D094055440700000014B30440001C05000D30BC29014071AC170000507DDF01C11014C702C1311C051FC530001D0140D01C0B0000504435000070156F) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert41777 : Covered 41777 41841 :=
  coverBatch (start := 41777) (n := 64) (code := 0x4C0002C0501C1F000000140000007000050000D0741701413000000000502C0709400014002240001C050000B07C000140705C0D000055741101C00014290007100005035F30000B0151B01C0004405) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert41841 : Covered 41841 41905 :=
  coverBatch (start := 41841) (n := 64) (code := 0x701400000C10000501C0004C6B0140B03407000050000005CEF0140002CE500005000070442B014000940B01C05000000342F014071847F02C0504C9D01CAD0140D000000EC0511C0019C00) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert41905 : Covered 41905 41969 :=
  coverBatch (start := 41905) (n := 64) (code := 0x141F01C290340502C0000007014000AC000000501C0B00011014000000704C050BC1702C000140007C1D00005044070000B0146D4940D01C050949734C8B014070F41143C050344901C000140B04C1F) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert41969 : Covered 41969 42033 :=
  coverBatch (start := 41969) (n := 64) (code := 0x68C05000470000D0140001C170000552C0000007014130340B0000501C11314000141D10C0702C0505C000AC00014674CD0D0440514C070344F014000EC3D01C0502C59000130140773400694050A40B) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert42033 : Covered 42033 42097 :=
  coverBatch (start := 42033) (n := 64) (code := 0x1C00015370D400034053049502D5B0142B01C00274052FC0D0000701400455990000501C1300043014002B4070000500029000000140B0440D0F40504C07074000157502C0001C050341F05C1101407) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert42097 : Covered 42097 42161 :=
  coverBatch (start := 42097) (n := 64) (code := 0x3940B094050000001C0D0140074C4902C050441D0A4470141701C0004C050000007C0701400000110000501C2B194F1014250000705C050740B034000140000000000050000702C1F0140D04DBB01C05) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert42161 : Covered 42161 42225 :=
  coverBatch (start := 42161) (n := 64) (code := 0x110000B014071C400034056444F01C000141314C61044051240D000000140B01C0028C05254005FC070141102C430740501D3920C000149D000073EC053A467044130141F0002B02C050340700000) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert42225 : Covered 42225 42289 :=
  coverBatch (start := 42225) (n := 64) (code := 0x14000001D01C0505C8B04C0D01407000000000502CBF01C0001400034000D40513C0B0EC170144701C0038C050AC3D02C0701400000001FC0501C000340B0140005C07000050446B000250140D79C00) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert42289 : Covered 42289 42353 :=
  coverBatch (start := 42289) (n := 64) (code := 0x1640500007000000140B0001101C05000350002B0140702C0004C050000D01D33014000000B000050940005C00014E501C1302C057CC1100007014000000D0000501CEF14C1D0141704C070440502CA3) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert42353 : Covered 42353 42417 :=
  coverBatch (start := 42353) (n := 64) (code := 0x31C2F01400000250A4056C4072740D014110000001C0507C6102C000140703459000050006D01C0B01507315A31AC0556C171C4000147F01C4710C050BC1D034070140B0003513C0501D8D2B4000140D) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert42417 : Covered 42417 42481 :=
  coverBatch (start := 42417) (n := 64) (code := 0x2C070000559C0004DC9014533040B034050740707C11014650001701C050A40D000E9014074042F00005044B301C0001400000005D40502C000001F0144301C0D094050000B124070142B4640000005) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert42481 : Covered 42481 42545 :=
  coverBatch (start := 42481) (n := 64) (code := 0x1C2902C17014E300007074051B4890000B0146B0000004C0543C07000B5014250340001C05000000003501407000130440519C0001C000141F02C000000500000034000141101C0B000050002F09407) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert42545 : Covered 42545 42609 :=
  coverBatch (start := 42545) (n := 64) (code := 0x140D0743B02C0501CC7044000141307C07034050002B00029014610D4000000502C07001D3014170000001C053BC0B000C5014070441F0BC050005301C13014830000D05C056EC001AC0B0140001C00) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert42609 : Covered 42609 42673 :=
  coverBatch (start := 42609) (n := 64) (code := 0x5034A704C07014F10940007C0501C170000D0140B00007224052CC130001D0142F02C11000050000752C00014290000B01C0504C0000025014070013702C050000001C000143B10C170000500011) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert42673 : Covered 42673 42737 :=
  coverBatch (start := 42673) (n := 64) (code := 0xD4000140D01CA30000502C470BC07014000A4000340501C0B000000140000007000050000D02D010141125C131B4053EC0738C0B014000000001C0507400044000140704C0D704050007101C2B0140B) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert42737 : Covered 42737 42801 :=
  coverBatch (start := 42737) (n := 64) (code := 0x5D5B194050355107C000141301C000000531C0011C07014000440B2B40501C005EC00014890340702C055850F00011014000ACDF074053140705C13014002548B01C0502C00035B10140734DEB00005) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert42801 : Covered 42801 42865 :=
  coverBatch (start := 42801) (n := 64) (code := 0x10C0B01C4F0140D68C11634050F40002C000140001C6D034050001316407015250013905C0501C0D0009D0141F074070940504C110EC000140B4F400000050A407001850140002C0D01C05000000AC00) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert42865 : Covered 42865 42929 :=
  coverBatch (start := 42865) (n := 64) (code := 0x140707C0B000050343D01C00014115BC0002C057240013C0D0140001D1500005000290440701400034130000501C3B2247F0142B00007000051240B094000140004C2F0000505C0702C1D0140004533) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert42929 : Covered 42929 42993 :=
  coverBatch (start := 42929) (n := 64) (code := 0x1C05000AD0A40B0140700035000051940001C11014A7001B70340500000074610140B01C715FC050440D000070144702D1B4DC0501C006441301400000070000573C1D00049014000940D02C0507C07) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert42993 : Covered 42993 43057 :=
  coverBatch (start := 42993) (n := 64) (code := 0x4C3D014000000001C0503443000A30140714CD325C0502C1101C0D0140000000000050000B000250140001C000440504C0002C070141711C004640501C6543C0B014112D40700005184000340001429) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert43057 : Covered 43057 43121 :=
  coverBatch (start := 43057) (n := 64) (code := 0x1240005C0509407044000140B0000001C051C400000000140702C2B034050001701C1F014000000B000050000D000000140001C1D02C0500000000070142F04C470000501C0029C110143D0000749405) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert43121 : Covered 43121 43185 :=
  coverBatch (start := 43121) (n := 64) (code := 0x2C00001610141307417000050340700000014430002901C054E57B02C0D014070001131C0505C0001C0B0141D0347F0000500000000130140001CB3000056BC2514C070140B07DC10A40501C1103471) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert43185 : Covered 43185 43249 :=
  coverBatch (start := 43185) (n := 64) (code := 0x140002C0777C0500000000000140D05C0B04405000070D4000158D0AC1F01C05000003EC1D014075750134C0504C0D01CDF015A36C4B50000502C00044950140001C3D07C050000B05C07014250BC0D) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert43249 : Covered 43249 43313 :=
  coverBatch (start := 43249) (n := 64) (code := 0x501C0002C6D014350000704C05034000000B014170445900005000070000D014490001301C050000009411014070340005C05001A501C2F0140002CEF0F40504429000000140001C0B0D40525C17) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert43313 : Covered 43313 43377 :=
  coverBatch (start := 43313) (n := 64) (code := 0x3407014130001102C0501C00000000140D000077CC050001F000000142B10DC90340502C070A48B014002CCC701C050000B434130140709417074050003501C00014000000004405000C504C0B014E9) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert43377 : Covered 43377 43441 :=
  coverBatch (start := 43377) (n := 64) (code := 0x1C0D0AC0505C8325407014116DC1D0000501C130001F0140B0000700005000000440D0140002C002D40504C0700000015510340B01C050F42B000000140705C0002C050955B01C000144F0450718405) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert43441 : Covered 43441 43505 :=
  coverBatch (start := 43441) (n := 64) (code := 0x115035CF0141D01C6704C0502C00000070140D000001AC0501C0B11CFB0142900007034050446D02C000140058400000054F40722C0B0140004C1101C050003B28C000140700167000050000001C1D) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert43505 : Covered 43505 43569 :=
  coverBatch (start := 43505) (n := 64) (code := 0x140B0A40D000050000020C000140001C1F05C05034111C407014B30000B0BC0501C950740D014613BC0702C05000170F413014000342907C050AC0700000014110000001C0502C1D04C000140700049) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert43569 : Covered 43569 43633 :=
  coverBatch (start := 43569) (n := 64) (code := 0x314050000B01C350142F00175094051B41302C000140D01C170A405074000000701400000000340501DAF6343D01400044073A40505C0D25CA70140B000002740538C070BC110140002C0001C0500185) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert43633 : Covered 43633 43697 :=
  coverBatch (start := 43633) (n := 64) (code := 0x18417014070AC0B04C050441F01C83014000006502C050340009467014A301C110000500000000070147F001DF0EC0501C4307C000144703407000052540B000000140000000000050000702D9901413) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert43697 : Covered 43697 43750 :=
  coverBatch (start := 43697) (n := 53) (code := 0x7015070000D02C0501C1D00011014000A407124050342F00115014000002B0000502C070EC0D014004043501C050740B0004301407034110000531C4701C17) (by decide +kernel)
theorem group13 : Covered 40625 43750 :=
  (((((cert40625.join (cert40689.join cert40753)).join (cert40817.join (cert40881.join cert40945))).join ((cert41009.join (cert41073.join cert41137)).join (cert41201.join (cert41265.join cert41329)))).join (((cert41393.join (cert41457.join cert41521)).join (cert41585.join (cert41649.join cert41713))).join ((cert41777.join (cert41841.join cert41905)).join (cert41969.join (cert42033.join cert42097))))).join ((((cert42161.join (cert42225.join cert42289)).join (cert42353.join (cert42417.join cert42481))).join ((cert42545.join (cert42609.join cert42673)).join (cert42737.join (cert42801.join cert42865)))).join (((cert42929.join (cert42993.join cert43057)).join (cert43121.join (cert43185.join cert43249))).join ((cert43313.join (cert43377.join cert43441)).join ((cert43505.join cert43569).join (cert43633.join cert43697))))))

end CubicPacked320

end

section

namespace CubicPacked320
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert43750 : Covered 43750 43814 :=
  coverBatch (start := 43750) (n := 64) (code := 0x140013C1314C05000670000B0148B01C000940507D3903407014B504C000000501C113055B0140B00007000050D43B000000141302C7F03405000074F46D014251640B01C0510C0D0002B0140700000) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert43814 : Covered 43814 43878 :=
  coverBatch (start := 43814) (n := 64) (code := 0x2C050011B01CA3014F10001D000056DC61044130144F01C0D0000502C5309407014173A4007DC0501C0B04D3301400074070000543D6702C0D014000440005C05000070000B015CD0344301C050A400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert43878 : Covered 43878 43942 :=
  coverBatch (start := 43878) (n := 64) (code := 0x1101407464002CC0504C1701C470140B0D4DF0000504400034000140001C000000520DCF1B4070140D0940B0000501C29000000141F0000702C0500000000E5014000001700005000070AC1D01400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert43942 : Covered 43942 44006 :=
  coverBatch (start := 43942) (n := 64) (code := 0x1301C0502C1129C250140707C000000505C0B01C00014BF04C0D044053ED4B02C00014C101C0000005034005BC070141128C1F0000501C000000D01400000071AC054541D044290140B0345300005) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert44006 : Covered 44006 44070 :=
  coverBatch (start := 44006) (n := 64) (code := 0x12407000000140002C0001C050006D00013014070000B0AC050740001C000143D045AF02C050008304C8B0140D01C00000050BC7F05C0701435194000340501C1300000014003C40768C050440B13C59) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert44070 : Covered 44070 44134 :=
  coverBatch (start := 44070) (n := 64) (code := 0x14170000010C0504C0702C49014290EC1101C0514C001C40B014070F40D05C050002501C000146B11D990D4050341F5FC000140B01C1D04C0537C11184070140002C000000501D0F254000140003407) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert44134 : Covered 44134 44198 :=
  coverBatch (start := 44134) (n := 64) (code := 0x44052240007C000143B074AD02C0500007000000141104C2B01C054CC350340001407000173040502C0001C1F0140D000471FC056440B22C000140001D610340505C2F02C0701400000000000501C0D) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert44198 : Covered 44198 44262 :=
  coverBatch (start := 44198) (n := 64) (code := 0xB01471044070A405000000941301400001370F40559C07000110140B0000D01C0513D0704C1D0140702C000BC050340001C2B014002CC0B11C05404130000D0140001C1102C05000000740701400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert44262 : Covered 44262 44326 :=
  coverBatch (start := 44262) (n := 64) (code := 0x34355740501C0000000015EB19C0734C0502C9505D7B0142F09400000050A40703400015250001F01C050000002C830140738CF1044050000001C0B0140018400034050748B0EC250141101C1305C05) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert44326 : Covered 44326 44390 :=
  coverBatch (start := 44326) (n := 64) (code := 0xD0BC070140B734000000501C00044DF0140002C071B4050001700000014000000B000050940700000014130000001C05035FD0A43501407045BB074050003B01C0D014000011B13C0502CE500011) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert44390 : Covered 44390 44454 :=
  coverBatch (start := 44390) (n := 64) (code := 0x140001C17000050000B43C07014000001D2740501C0002C290142B000070000505C1F0340B014B30BC1100005254071FD0D0140D0740001C050EC13000170140774C00034050000001CA70140002C6D) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert44454 : Covered 44454 44518 :=
  coverBatch (start := 44454) (n := 64) (code := 0xAC0504C0D0F4000141D01C0B6BC05000253EC07014A30015B02C0501C0019C1F01400000070000500000000AD01411000EF04C0502C0700000014530010101C051840B0440D0140766413164050BC49) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert44518 : Covered 44518 44582 :=
  coverBatch (start := 44518) (n := 64) (code := 0x1C1D01400034004DC056C4000D40B0141701C002FC0558400000070141F044433C40501C89034000140B0000705C0500065000110140D02C2F0000500007000000140007C0B01C05044170940001407) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert44582 : Covered 44582 44646 :=
  coverBatch (start := 44582) (n := 64) (code := 0x2B02C050000D01C1301400000110000500000000470140001C1F0000502C0004C07014000000D0A40501C0B000000144F00007000050341102D4B014000000007C051AC070000B0143D0000001C05) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert44646 : Covered 44646 44710 :=
  coverBatch (start := 44646) (n := 64) (code := 0x4C00000000140703471000050002F01C000140B2B4490740546C53000170146D01C00000052D44303407014001FC0B04C0501C35000250140D05C0702C0507D7543400014000F413034054E407001C9) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert44710 : Covered 44710 44774 :=
  coverBatch (start := 44710) (n := 64) (code := 0x14000440001C0502C0D274FB0140704C00254050940B01C110143B3BC0022C051242902C000141301C0D10C0504400000070141D001070000501C0007C65014177AC07544051C4000000D0140B00000) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert44774 : Covered 44774 44838 :=
  coverBatch (start := 44774) (n := 64) (code := 0x3A405000070A4130145902CA701C05000670001F014070000B634050001101D85014000000002C05000170341D0144301C00044056EC13000070140D000830F40501D150000001411000070340504C0B) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert44838 : Covered 44838 44902 :=
  coverBatch (start := 44838) (n := 64) (code := 0x74000142B00000000050D40702C3B0141F0001701C05000B513C0B0140700000000050001D01C00014000000D04C0505D2510C710140B01C470AC0503400000070140002C131840501C000000D01429) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert44902 : Covered 44902 44966 :=
  coverBatch (start := 44902) (n := 64) (code := 0x68C0700005000D30EDD3014250341F02C0504407000000159905C0001C050002B00000014070001159C0502C4F01C2F014000A40007C050F40B0951B0140D01C00074050006B02C07014655740003405) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert44966 : Covered 44966 45030 :=
  coverBatch (start := 44966) (n := 64) (code := 0x1C1105C0B014EF25C07704056940D64400014000001D044050BC0704C000140B1C46701C05000001B4530140702C0D0000507C1301C00014000740B05C0503501045390140001C0002C0504C0012407) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert45030 : Covered 45030 45094 :=
  coverBatch (start := 45030) (n := 64) (code := 0x14002742F0000501C172D4000141D034070000502C00164000140004400000050AC070D425014001947F01C054F40002C110140700000394050013301C0B0140D14C130000504400184000140001C00) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert45094 : Covered 45094 45158 :=
  coverBatch (start := 45094) (n := 64) (code := 0x340509400000070140B04C114540501C0D000000143502C0700005000A734C00014130000B000050000707417014000000D01C0500011000C7014070ADB70EC050342901C000148B05C000440502C1D) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert45158 : Covered 45158 45222 :=
  coverBatch (start := 45158) (n := 64) (code := 0xD0141F01C650D4057240B0000701411034000BC0501C0002C00014AD0000700005074000440B0158D07C00000050000703467014000003B01C0500025001E701407000430000504C3501CB501417) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert45222 : Covered 45222 45286 :=
  coverBatch (start := 45222) (n := 64) (code := 0x2C1F03405164000AC29014DF01C0B000054340D11C07014005840002C0501C4914C000143D0000704C050457F001BB014000EC0D1940502C070BC000142B0001101C050340B1AD07014071840029C05) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert45286 : Covered 45286 45350 :=
  coverBatch (start := 45286) (n := 64) (code := 0x28D1901C0D0154B04D670000573C002FC0B0140001CE5000050001100007014130F4170AC0501C7F094000140B30407044056BC00034D30141D02C000000505C0731C000140D3140B01C052741F00013) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert45350 : Covered 45350 45414 :=
  coverBatch (start := 45350) (n := 64) (code := 0x14070A5F702C050002B01C17014000BC00000050000D04C890140001C3D0000502C0007C070151505D3D4CC0501C0B0001D014000440700005001A502C00014000000016405034070000B0144F00209) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert45414 : Covered 45414 45478 :=
  coverBatch (start := 45414) (n := 64) (code := 0x1C055EC000740D01407001C1000050440001C250140B034000A405000E35443B0140001C1104C055BC1D00007014170000B37C0501D3703400014000000702C0509400000950140D3ECE905C0507407) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert45478 : Covered 45478 45542 :=
  coverBatch (start := 45478) (n := 64) (code := 0x20C000144304C0001C0502C00000BF014071AC59044050000B01C000141307C25000052240002C000141101C0056C050A400000070140011C0D0000501CAD0442B015013940707405034C7000130140B) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert45542 : Covered 45542 45606 :=
  coverBatch (start := 45542) (n := 64) (code := 0x41C17000050000710C0D0140002C0001C050F42904C00014070340B07C0505C6501C4F0147F0AC6102C0525C1300011014B501C0077C05000000340701400074470000501C2F0A46B0140D0000700005) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert45606 : Covered 45606 45670 :=
  coverBatch (start := 45606) (n := 64) (code := 0xB000830146705C11034050EC0702C000141D52DC901C0507C0D0000B014070000004C050000001C2901435000890BC050001113C000140B01C0D000050001F05C070140002C530440501C0019400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert45670 : Covered 45670 45734 :=
  coverBatch (start := 45670) (n := 64) (code := 0x145904C072CC05000DF0F40D0141110C0002C050000707C00014130340001C0579C0004400014076EC0005C0502C8B01C00014000000019C050000B0341F0142901CFB000050001702C070140D04400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert45734 : Covered 45734 45798 :=
  coverBatch (start := 45734) (n := 64) (code := 0xEC0501C1D0BC0B01400000070340514C3504C11014D30010F0000549407125CF0140B0940001C05044134DC650140702C17434050000001C000141F0000B0000504C2B404000140001C3B02C0503400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert45798 : Covered 45798 45862 :=
  coverBatch (start := 45798) (n := 64) (code := 0x46C0701400000290000501C000000D0140007C070000502C1169417014000340004C050000700053014490BC0001C050940002C000140705C130A40522C0001C0B014110EC1D000057DC00000000140D) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert45862 : Covered 45862 45926 :=
  coverBatch (start := 45862) (n := 64) (code := 0x1C001840500000044070140B704250340501C4725C2F0141302C07000050000D05C00014E30000B7F4051C40700000014C10440001C050D400000000140714C0D000050AC8901C11014000F40000005) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert45926 : Covered 45926 45990 :=
  coverBatch (start := 45926) (n := 64) (code := 0x2CEF000000140001CC505C050440B04C0701400000B50000501C2502C00014000340700005000134E40B0146134C0013C05614070001D014650002F01C0504C490346D014070003D094050001101C00) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert45990 : Covered 45990 46054 :=
  coverBatch (start := 45990) (n := 64) (code := 0x140D02C000000500000074000140001C0B03405000000A407015670D40002C0501C0D00047014110000743C0505C1D0001F014002CC130000502C0704400014000000D01C052B40B000170140704C00) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert46054 : Covered 46054 46118 :=
  coverBatch (start := 46054) (n := 64) (code := 0x224050340001C00014002FDDF000050002F41C0B0141301C00000050000014C070151B0340010C0501C000AC110140B00007304050000000000014A302C00000050440703413014005440B01C0516400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert46118 : Covered 46118 46182 :=
  coverBatch (start := 46118) (n := 64) (code := 0x5CA70140707C1102C0519C0001C0001429094830340500000000000141701C1D0000502C0D66407014430001F0000501C0B001A30142F0000705C0504C0002C25014350740D04405734070000B01591) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert46182 : Covered 46182 46246 :=
  coverBatch (start := 46182) (n := 64) (code := 0x1E701C05034176BD750140700000000051246D01C0D0140B0000004C050940004400014B301C29254050002B10C070140073C0B0D40501C3D00067014F111C0702C0500000035A50146B0442514C05) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert46246 : Covered 46246 46310 :=
  coverBatch (start := 46246) (n := 64) (code := 0x7C07000000140D184BF01C0502C006C411014070008B034050000B01C490153900000194050440D02C170140001C0052C0529CC10740701400000111640501C00000130156105C07000051B40007C00) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert46310 : Covered 46310 46374 :=
  coverBatch (start := 46310) (n := 64) (code := 0x140B43400000050340704C00015C102DF301C05000112240D0140719C0B4F4050A41301C1F014000340002C050740005C2F0140001C000940504C0057407014110009546C0501C00034000141700007) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert46374 : Covered 46374 46438 :=
  coverBatch (start := 46374) (n := 64) (code := 0x11C050000B044000140D6343534C050000702C2B014252B40001C050BC000000B0140722DFD074055FC0D01C00015190441300005000170A4430140B01C0000005000A3094070140002C0D0000501C00) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert46438 : Covered 46438 46502 :=
  coverBatch (start := 46438) (n := 64) (code := 0x13C00014000EC072FC05034003955101413000A702C05000070000D014710741101C05000000000001407034000000502C0001C000140025C000000505C0B124130141D01C5307C050001102C070143B) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert46502 : Covered 46502 46566 :=
  coverBatch (start := 46502) (n := 64) (code := 0x94000000501C0004C0B0140D254070440511C4F0AC0001400000000340520C07000000140B05C0001C050000D19C250140702C610000504D6F01C1D014000000B0000507D99001010142B01C0D02C05) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert46566 : Covered 46566 46630 :=
  coverBatch (start := 46566) (n := 64) (code := 0x43C00000070140038C001C40501C6505C000150D0440704C0502C1F6EC0D014000003D41C0513C0700011014170341301C050001D02C00014074CC25000050440001C0B0140004C2905C050000003400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert46630 : Covered 46630 46694 :=
  coverBatch (start := 46630) (n := 64) (code := 0x142F01C1112405075CD3A4070140B000003BC0501C170D41F0153D02C07034050008311C53014950000B0A405000070006B01400000C101C05000E50BC130140700000044050002501C00015B14640D) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert46694 : Covered 46694 46758 :=
  coverBatch (start := 46694) (n := 64) (code := 0x740502C0004C000141101C00000050340B000070141F000F11FC0501C1302C0D014C500007094057ACFB0000B014C70342B0000504C072B4170140007C0001C050A4002CC0001407044A30D40500000) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert46758 : Covered 46758 46822 :=
  coverBatch (start := 46758) (n := 64) (code := 0x1C9D0142502C000000545400000110140D01C0B04C050ADD3000070141D0000002C0501C2920D7F0140037C07000050EC0D094E3014000001107C0502C0705C000140004C0001C054040B0002B01407) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert46822 : Covered 46822 46875 :=
  coverBatch (start := 46822) (n := 53) (code := 0x1F303400014BF000070000504C0013C610140D0440002C051FC07000000140019CB501C051B400124110140741C000000502C0D01C000141F0001D04C050440B00000) (by decide +kernel)
theorem group14 : Covered 43750 46875 :=
  (((((cert43750.join (cert43814.join cert43878)).join (cert43942.join (cert44006.join cert44070))).join ((cert44134.join (cert44198.join cert44262)).join (cert44326.join (cert44390.join cert44454)))).join (((cert44518.join (cert44582.join cert44646)).join (cert44710.join (cert44774.join cert44838))).join ((cert44902.join (cert44966.join cert45030)).join (cert45094.join (cert45158.join cert45222))))).join ((((cert45286.join (cert45350.join cert45414)).join (cert45478.join (cert45542.join cert45606))).join ((cert45670.join (cert45734.join cert45798)).join (cert45862.join (cert45926.join cert45990)))).join (((cert46054.join (cert46118.join cert46182)).join (cert46246.join (cert46310.join cert46374))).join ((cert46438.join (cert46502.join cert46566)).join ((cert46630.join cert46694).join (cert46758.join cert46822))))))

end CubicPacked320

end

section

namespace CubicPacked320
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert46875 : Covered 46875 46939 :=
  coverBatch (start := 46875) (n := 64) (code := 0x148901C00000050000002C07014000000D0000501C000000B01400074076DC050355B00000014E504C53094052B4070BC0D0140B164C501C050001105C000140702C1F000051857B01C00014000000B) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert46939 : Covered 46939 47003 :=
  coverBatch (start := 46939) (n := 64) (code := 0x440500047000000141701C2B02C050A40003407014110008B07C0501C00000130140D0000705C0502C000440001609000FB034051940704C1D014000000001C050AC0D02DC90140768C001240500013) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert47003 : Covered 47003 47067 :=
  coverBatch (start := 47003) (n := 64) (code := 0x1C0B01459044000000500137074000140001C0D0D40504C43000070140B000612D40501C3B0A42B0140002C07000050441D4540D014000000B000050000719C2F0155D0341101C0505C000000001407) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert47067 : Covered 47067 47131 :=
  coverBatch (start := 47067) (n := 64) (code := 0x1B4050743501C29014000AC1328C0502C65034170149701D6710C050EC0B000070140D04DCD0000501C0002CE9014B305C0703405000000000B01413000004340529C07545B1014110000001C05) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert47131 : Covered 47131 47195 :=
  coverBatch (start := 47131) (n := 64) (code := 0x94006140001407000001C4050003D01C000140002C0D13C050000005C130142901C0B00005034000AC07014000002502C0501D7F04C0D01417044070000520C001945901400034000000502C0700011) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert47195 : Covered 47195 47259 :=
  coverBatch (start := 47195) (n := 64) (code := 0x14000A40001C050000B0F46B0140707CBF0EC050440001C000141D7AC49704054941710C0B0140D01C113EC050D400000070148B25C1F0340501C25001D30140B0000704C050000D38D190140002C00) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert47259 : Covered 47259 47323 :=
  coverBatch (start := 47259) (n := 64) (code := 0x19C05000070003D014000000B01C05000001641D0140752C0D02C055BC0001C350140004CA70BC050342B000000141101C000000502C00074070141313D750000501C0B044170142503407184057CC00) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert47323 : Covered 47323 47387 :=
  coverBatch (start := 47323) (n := 64) (code := 0x2C00014000ECC70000507C070000B0142F05DB701C05000000341301407044001FC050000001C000140B10C00000050741F04C110140001C47034050000000007014000000B43C0501C0D05D910143B) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert47387 : Covered 47387 47451 :=
  coverBatch (start := 47387) (n := 64) (code := 0x2740702C052D40007C000146D000112FC0504C0700000014170000D01C0502C0000000014070006B074050340B01C1F014000940005C050001102C0D014F101C0004C05000000A407014000341D04405) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert47451 : Covered 47451 47515 :=
  coverBatch (start := 47451) (n := 64) (code := 0x1C170000001400000070000537C00000250140B000000000500007035BB0147F02C7101C056BC0004429014070000B14C0510C0001C00014138241702C05095A50003B0141D01C3D314050000D18407) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert47515 : Covered 47515 47579 :=
  coverBatch (start := 47515) (n := 64) (code := 0x1400044000000501D854E42F0140031C07000050000B4CC11014000000D25C050000702C17014000001F01C050340004C0B014076C443734052240001C0D0142905C110F4050BC13634830140B01C00) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert47579 : Covered 47579 47643 :=
  coverBatch (start := 47579) (n := 64) (code := 0x7C0511C00124070140002C000000501C00074000155B45407000050001103400014000A54B02C0573C0705C6D0140D0002F01C050001D13C0001407000000340502C6B01D3701411000C10000507C0B) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert47643 : Covered 47643 47707 :=
  coverBatch (start := 47643) (n := 64) (code := 0x2CDE70150701C13094050744702C07014494340005C0501C000000B0140004C070000519C1F00000014003C4000AC0503407000DF0140B0446501C050F4430000D0140702C89000052744F01C11014C5) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert47707 : Covered 47707 47771 :=
  coverBatch (start := 47707) (n := 64) (code := 0x340B0740574C2F584000140001C5902C050442B09407014C7000171240501C000341F01400000071AC0502C0004C000140D000000000505C072D55D014000000001C050D41302C00014070740000005) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert47771 : Covered 47771 47835 :=
  coverBatch (start := 47771) (n := 64) (code := 0xA40D01C0B014AD6DC0046C0504C00001990140001C00044050008B000070140B05C0D0EC0501C493A4610141102C0700005034290F435015191C40B04C0514C070440D0144307C0001C053046D00025) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert47835 : Covered 47835 47899 :=
  coverBatch (start := 47835) (n := 64) (code := 0x1407034133BC0525C0001D010146B000000000502C000A41D0140001C1F0000534C0B03407014170D5F70000501C0002C110140D19C0700005000000740B0140000000034050440710C290145900000) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert47899 : Covered 47899 47963 :=
  coverBatch (start := 47899) (n := 64) (code := 0x1C051840D314530140737C1141C056141701C130140002CF14F40543C00694000150D01C0B0000522C0004C07014470AD7F02C0501C1156C00014000BC072B40507C131AC0D014A7000170440502C07) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert47963 : Covered 47963 48027 :=
  coverBatch (start := 47963) (n := 64) (code := 0x14000340001C0504C0B0D400014070000077C0505C1F01C7F0140014C0000005194970340B0143D01C61074052CC95000070140D11C0004C0501C0007C000140B0A40703405124000ACC101435) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert48027 : Covered 48027 48091 :=
  coverBatch (start := 48027) (n := 64) (code := 0x2C13000050000700000014E90000B01C050BC001C4110140704C0002C053940001D75014250740D000050451B000000141301C005EC0502CD305C0701400000110D40501C0B19C0D0141D0000700005) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert48091 : Covered 48091 48155 :=
  coverBatch (start := 48091) (n := 64) (code := 0x6502C3B01417034830A405404075740B0141F0000001C051FC1100000014077043D05C05000AD01CC70140B000000440579C35001510140D01C00000050001325C07014114CC0B0340501C2B0EC00) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert48155 : Covered 48155 48219 :=
  coverBatch (start := 48155) (n := 64) (code := 0x14710000702C0504C0D04400014000941F0000500007074000144F001D301C0502C2F00000014070000D000050000B01C00014000440004C050341D02C250140001C0022C0505C3B00007015B730413) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert48219 : Covered 48219 48283 :=
  coverBatch (start := 48219) (n := 64) (code := 0x501C290000001400034070BC05044003EC170140B04C2B0000509407000000148902C1101C0500059035A30140705C0B0000507C0001C000140D0006D02C050EC000006B0142F01C25034050AC11) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert48283 : Covered 48283 48347 :=
  coverBatch (start := 48283) (n := 64) (code := 0x34C0701400000000740501C0D00013014B531407044050F40B05C290140000000000050000702C00014113BC0D01C055FC0007C0B0140700000274050341301C4F014000000000005164006BC0D0140B) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert48347 : Covered 48347 48411 :=
  coverBatch (start := 48347) (n := 64) (code := 0x1C8B05C0504C2537C070140002D012CC0501C3D000000140004407000057DC17000000141D1B51902C051AC070341101429000E301C050006749400014070D4000000502C5301C00014000001303405) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert48411 : Covered 48411 48475 :=
  coverBatch (start := 48411) (n := 64) (code := 0xB13C000141F01C11584050000D02C070142504D1510C0501C0011C0B01400000077F40505C00000000141307C0D25405000070AD330140B29DDF01C0503539074170140702C29044055440001C0D) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert48475 : Covered 48475 48539 :=
  coverBatch (start := 48475) (n := 64) (code := 0x14002D40B0000573400184130141101C6B02C0520C1D000070142B000000000501CE904447014000EC0707C0502C000340001400000001640507407001670140D0000001C050004902C0001407044B3) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert48539 : Covered 48539 48603 :=
  coverBatch (start := 48539) (n := 64) (code := 0x340504C0001C0B014A3000000000582C0D4F4110141701C2F000050000010C070140B4DC530000501C0000025014DF02C0704C050002B00000014006440B000050340700000014971941301C0552C17) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert48603 : Covered 48603 48667 :=
  coverBatch (start := 48603) (n := 64) (code := 0x3040D014070001D0D4050940001C0001400035E71FC0502C11000A70148B01D1B000050000B07C0701413074000440501C0002C0001447000070000514C2F0000B0140D224B546405000070001F0141D) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert48667 : Covered 48667 48731 :=
  coverBatch (start := 48667) (n := 64) (code := 0xF42B01C0505C00044130140718449000050000D01C3B0152502C00614053140004C170140001C0B0BC0519C6B00007014000440D02C0501C13000290140005C070000503425000110141F0003D13C05) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert48731 : Covered 48731 48795 :=
  coverBatch (start := 48731) (n := 64) (code := 0x2C074340D014BF000E501C050440B0EC0001407034005BC051240001C2B0140007C11094054CC0005C0B0140001C3504C05001610340701400000000000501C1D000000140B000070F40529C110BC89) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert48795 : Covered 48795 48859 :=
  coverBatch (start := 48795) (n := 64) (code := 0x142502C0003405574076EC670140004C0B01C050740D1B4AD0140714DF302C050D5C901C49014115EC000000510C17094710140001C0D2D40502CE30440701400000000000501C0B00000015B100007) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert48859 : Covered 48859 48923 :=
  coverBatch (start := 48859) (n := 64) (code := 0x11C050EC0002C0D014000000007405184071FC0B014000341701C0507CF104C83014070BCC5000050000001C110140B1241D0000505C130348B0140001C00000050441F000070140D0000B0A40501C6D) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert48923 : Covered 48923 48987 :=
  coverBatch (start := 48923) (n := 64) (code := 0x170142B0740702C052254B0002F0140077C00000050000707C250140005DFD01C0502C000000001407274A704C0541C0B01C590144F3940D0AC050003D02C1F0140001C13044050351514C07014FB) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert48987 : Covered 48987 49051 :=
  coverBatch (start := 48987) (n := 64) (code := 0x2B5913040501C0005C0D0141104C07000050A50D000000140B0340000005664070441D0141302C2501C05000DF1AC00014070000B000051B44301CEF0141F0003B02C0500029074000140D01C0025C05) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert49051 : Covered 49051 49115 :=
  coverBatch (start := 49051) (n := 64) (code := 0x1640701400000000340501C17000110145307C0738C050000B04E0B0140000185000050440702C00014355FD3901C05000130000B014070EC0D10C050746501C00014000001700005035D319C9D) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert49115 : Covered 49115 49179 :=
  coverBatch (start := 49115) (n := 64) (code := 0x140B01CBF31C050002F3C4070140002C0007C0501C110000001400034070D4050AC5911C00014830000002C0500007000170143B0000001C05634610340001407000130BC0502C0001C000140D05C00) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert49179 : Covered 49179 49243 :=
  coverBatch (start := 49179) (n := 64) (code := 0x57AC0B0442B015A501C1D0340507C3502C07014E5000A30000501C0D0940B01413000070000500000000470142F04400000054640705D070140B0AC0D01C051645310C110140702C000000503567) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert49243 : Covered 49243 49307 :=
  coverBatch (start := 49243) (n := 64) (code := 0x1C13014170A40B1B4050440007C0D0140001C0002C050004904C07014000341105C0501D253BC3B0150F094077240502C130001F01471000296C4050000703400014E30003501C0504C1102C1D01407) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert49307 : Covered 49307 49371 :=
  coverBatch (start := 49307) (n := 64) (code := 0x2FC050000001C0B014007CCC70340522C00000000140001C000A40556C0D074070140B0001704C0501C892546B0141F02C070000509400044000142B0BC0B0000505C07000F10140010C0001C05) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert49371 : Covered 49371 49435 :=
  coverBatch (start := 49371) (n := 64) (code := 0x3400000000140704C00000051FCB501C0D01501044256440502C3B000000141301C530AC054E40B734070140005C1F1640501C0002C00015DF0000700005044670340B0140011C9D00005000072CC13) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert49435 : Covered 49435 49499 :=
  coverBatch (start := 49435) (n := 64) (code := 0x140D0001101C050002B000000140700000034050BC2901C000140002C0029C050000D73DC10140001C0B0000500011000070141746C1D02C0501D515BC000140041C070440504C950A400014000002F) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert49499 : Covered 49499 49563 :=
  coverBatch (start := 49499) (n := 64) (code := 0x5C0502C070013D014110747F01C0568C0B0000D0140731C0013C050F41701CA3014000342B04C050001F6DC0B0141D01C0020C0500000000070157543C1334C0501C00034490140B044070000500000) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert49563 : Covered 49563 49627 :=
  coverBatch (start := 49563) (n := 64) (code := 0x7C530140D02C170EC050AC07094110146D0000B01C058243D00000014071640002C050440D01C1D0140082C4F22C0559C00000000140001C110000502CB300007014290000D0000501C0B07413014A7) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert49627 : Covered 49627 49691 :=
  coverBatch (start := 49627) (n := 64) (code := 0x12407000050340002C00015AF05C000BC052540704C0B014000940001C050001D25CE50140703400044050001301C000140B3A4000D405001EB000000141101D5B2B40504D33034070142F07C0B6EC05) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert49691 : Covered 49691 49755 :=
  coverBatch (start := 49691) (n := 64) (code := 0x1C00044000140D0000702C05000430003D01417000650340511C0700139014C70001F01C0502C0D00000014070440005C0519C0B01C00015C900013074050009D02C110143B01C0D07C053BC1722407) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert49755 : Covered 49755 49819 :=
  coverBatch (start := 49755) (n := 64) (code := 0x144F04C250000501C7F00000014000000710C050006B1240D0140B000110000500007464000142B02C0001C052CC0029C6D014070740B0000520C0001C97014000000002C0507C1103413015F301D0F) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert49819 : Covered 49819 49883 :=
  coverBatch (start := 49819) (n := 64) (code := 0x5440505C00000070140D0BC350440501C2504C670144300007034051840B00017014110015D000051C40702C59015850012501C05000290440B0140705C000940504C2B01C2F0140022C0D1AC050D4BF) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert49883 : Covered 49883 49947 :=
  coverBatch (start := 49883) (n := 64) (code := 0x3941D0140B01C001FC0503400000070145302C002740501C000A40D014250000704C050000005C11014000340002C050BC070EC47015CF0001301C0504483000350140719C612540502C1D01C2901400) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
private theorem cert49947 : Covered 49947 50000 :=
  coverBatch (start := 49947) (n := 53) (code := 0x13044000140002C0030405034070AC17014000000B01C0504C000BC0D014076DC0002C05000E301C530140003400000051AC35001330140001C4F0000502C1F00007) (by decide +kernel)
theorem group15 : Covered 46875 50000 :=
  (((((cert46875.join (cert46939.join cert47003)).join (cert47067.join (cert47131.join cert47195))).join ((cert47259.join (cert47323.join cert47387)).join (cert47451.join (cert47515.join cert47579)))).join (((cert47643.join (cert47707.join cert47771)).join (cert47835.join (cert47899.join cert47963))).join ((cert48027.join (cert48091.join cert48155)).join (cert48219.join (cert48283.join cert48347))))).join ((((cert48411.join (cert48475.join cert48539)).join (cert48603.join (cert48667.join cert48731))).join ((cert48795.join (cert48859.join cert48923)).join (cert48987.join (cert49051.join cert49115)))).join (((cert49179.join (cert49243.join cert49307)).join (cert49371.join (cert49435.join cert49499))).join ((cert49563.join (cert49627.join cert49691)).join ((cert49755.join cert49819).join (cert49883.join cert49947))))))

end CubicPacked320

end

section

namespace CubicPacked320

theorem covered_300000 : Covered 0 50000 :=
  ((((group0.join group1).join (group2.join group3)).join ((group4.join group5).join (group6.join group7))).join (((group8.join group9).join (group10.join group11)).join ((group12.join group13).join (group14.join group15))))

theorem packed_bound_300000 (p : ℕ) (hp : p.Prime) (hm : p%6=5) (hb : p<300000) :
    (p+1)/6 ≤ packedCount p := by
  have h := covered_300000 (p/6) (by omega) (by omega) (show (6*(p/6)+5).Prime by rwa [show 6*(p/6)+5 = p by omega])
  rwa [show 6*(p/6)+5 = p by omega, show p/6 + 1 = (p+1)/6 by omega] at h

end CubicPacked320

end

section

namespace CubicPacked320

theorem cubic_lower_300000 (p : ℕ) (hp : p.Prime) (hm : p%6=5) (hb : p < 300000) :
    (p+1)/6 ≤ OMA.S_oeis_a320044.cnt 3 p := by
  have ho (m : ℕ) : ones m = CubicLanes320.pack m (fun _ => 1) := by
    simpa [CubicLanes320.pack] using ones_spec m
  have hc (m : ℕ) : cubes m = CubicLanes320.pack m (fun i => (i+1)^3) := cubes_spec m
  rw [← CubicLanes320.packedCount_sound hp.pos (by omega) (by omega) (hc _) (ho _)]
  exact packed_bound_300000 p hp hm hb

end CubicPacked320

end

theorem OMA.solution : type_of% @OMA.S_oeis_a320044.main := by
  refine ⟨fun p hp h => ⟨?_, Partial320.cubeParity p hp h⟩, Partial320.fifth, PowerSix320.sixth_conjunct⟩
  by_cases hsmall : p < 300000
  · exact CubicPacked320.cubic_lower_300000 p hp h hsmall
  · letI : Fact p.Prime := ⟨hp⟩
    have hlarge : 300000 ≤ p := by omega
    have hodd : Odd p := Nat.odd_iff.mpr (by omega)
    exact PowerBridge320.from_projection h hlarge (PowerJackson320.realProj p)
      (PowerJackson320.realProj_abs (by omega))
      (PowerJackson320.projection_energy hodd hlarge)
      (PowerJackson320.projection_harmonic hodd hlarge PowerJackson320.proj_isReal)
