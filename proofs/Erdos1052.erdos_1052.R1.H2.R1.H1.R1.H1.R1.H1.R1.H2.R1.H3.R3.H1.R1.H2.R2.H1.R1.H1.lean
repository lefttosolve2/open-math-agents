import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H2_R2_H1_R1
import Mathlib.Tactic

-- Credit: @ozanbilal
-- A finite certificate for the branch containing 17.


namespace OzanCapacity

theorem capacity {P : Finset ℕ} {a : ℕ} (hp : ∀ p ∈ P, p.Prime ∧ 3<p)
    (hd : (∏ p ∈ P, (p+1)) ∣ 2^a * 3^7 * ∏ p ∈ P.erase 547, p)
    (r : ℕ) (h2 : r ≠ 2) :
    ∑ p ∈ P, (p+1).factorization r ≤
       (if r=3 then 7 else 0) + (if r ∈ P.erase 547 then 1 else 0) := by
  have nz : ∀ t ∈ P.erase 547, t ≠ 0 := fun t ht =>
    (hp t (Finset.mem_of_mem_erase ht)).1.ne_zero
  have hL : (∏ p ∈ P, (p+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (by simp)
  have hR : (2^a * 3^7 * ∏ p ∈ P.erase 547, p) ≠ 0 :=
    mul_ne_zero (by positivity) (Finset.prod_ne_zero_iff.mpr nz)
  have e := (Nat.factorization_le_iff_dvd hL hR).mpr hd r
  rw [Nat.factorization_prod_apply (by simp), Nat.factorization_mul (by positivity)
      (Finset.prod_ne_zero_iff.mpr nz), Nat.factorization_mul (by positivity) (by positivity),
      Finsupp.add_apply,Finsupp.add_apply,Nat.factorization_prod_apply nz] at e
  have ps : ∀ t ∈ P.erase 547, t.factorization r = if t=r then 1 else 0 := by
    intro t ht
    rw [(hp t (Finset.mem_of_mem_erase ht)).1.factorization]
    simp [Finsupp.single_apply]
  simp_rw [Finset.sum_congr rfl ps] at e
  rw [show (3^7 : ℕ).factorization = 7 • (3:ℕ).factorization from Nat.factorization_pow _ _] at e
  by_cases h3 : r=3 <;>
  simpa [Nat.factorization_pow, Nat.prime_two.factorization, Nat.prime_three.factorization,
    Finsupp.single_apply, Ne.symm h2, h3, eq_comm] using e

end OzanCapacity

namespace OzanCapacity
theorem unshared {P : Finset ℕ} {a r x y : ℕ} (hp : ∀ p ∈ P, p.Prime ∧ 3<p)
    (hd : (∏ p ∈ P, (p+1)) ∣ 2^a * 3^7 * ∏ p ∈ P.erase 547, p)
    (hr : r.Prime) (h2 : r ≠ 2) (h3 : r ≠ 3)
    (hx : x ∈ P) (hy : y ∈ P) (hdx : r ∣ x+1) (hdy : r ∣ y+1) : x=y := by
  by_contra hne
  have H := capacity hp hd r h2
  rw [if_neg h3, zero_add] at H
  have hsmall : ({x,y} : Finset ℕ) ⊆ P := Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)
  let f := fun p : ℕ => (p+1).factorization r
  have hsum : (∑ p ∈ ({x,y} : Finset ℕ), f p) ≤ ∑ p ∈ P, f p :=
    Finset.sum_le_sum_of_subset_of_nonneg hsmall (by simp)
  simp [f,hne] at hsum
  have h1 := hr.factorization_pos_of_dvd (Nat.succ_ne_zero x) hdx
  have h2' := hr.factorization_pos_of_dvd (Nat.succ_ne_zero y) hdy
  change 0 < (x+1).factorization r at h1
  change 0 < (y+1).factorization r at h2'
  split at H <;> omega
end OzanCapacity

namespace OzanForest
open Finset
theorem telescope (V A : Finset ℕ) (hA : A ⊆ V)
    (next : ℕ → ℕ) (hi : Set.InjOn next A) (hs : A.image next ⊆ V)
    (gain price : ℕ → ℚ) (hg : ∀ p ∈ V, 0 ≤ gain p)
    (hp : ∀ p ∈ V, 0 < price p)
    (hedge : ∀ p ∈ A, gain p * price (next p) ≤ price p)
    (hend : ∀ p ∈ V, p ∉ A → gain p ≤ price p) :
    ∏ p ∈ V, gain p ≤ ∏ p ∈ V \ A.image next, price p := by
  classical
  let w := fun p => if p ∈ A then price (next p) else 1
  have hn (p) (h : p ∈ V) : 0 ≤ gain p * w p := by
    apply mul_nonneg (hg p h)
    by_cases ha : p ∈ A
    · simpa [w,ha] using (hp _ (hs (mem_image_of_mem next ha))).le
    · simp [w,ha]
  have hbound (p) (h : p ∈ V) : gain p * w p ≤ price p := by
    by_cases ha : p ∈ A
    · simpa [w,ha] using hedge p ha
    · simpa [w,ha] using hend p h ha
  have hw : ∏ p ∈ V, w p = ∏ p ∈ A.image next, price p := by
    rw [Finset.prod_image hi]
    rw [← Finset.prod_sdiff hA]
    simp [w]
  have hh := Finset.prod_le_prod hn hbound
  rw [Finset.prod_mul_distrib, hw, ← Finset.prod_sdiff (f := price) hs] at hh
  exact le_of_mul_le_mul_right hh (Finset.prod_pos fun p h => hp _ (hs h))

end OzanForest

namespace OzanForest
open Finset
theorem selected_predecessors (V D : Finset ℕ) (hD : D ⊆ V)
    (pred : ℕ → ℕ) (hi : Set.InjOn pred D) (hin : ∀ p ∈ D, pred p ∈ V)
    (gain price : ℕ → ℚ) (hg : ∀ p ∈ V, 0 ≤ gain p)
    (hp : ∀ p ∈ V, 0 < price p)
    (hedge : ∀ p ∈ D, gain (pred p) * price p ≤ price (pred p))
    (hend : ∀ p ∈ V, gain p ≤ price p) :
    ∏ p ∈ V, gain p ≤ ∏ p ∈ V \ D, price p := by
  classical
  let next := Function.invFunOn pred (D : Set ℕ)
  have hl {p} (h : p ∈ D) : next (pred p) = p := hi.leftInvOn_invFunOn h
  have hh : (D.image pred).image next = D := by
    ext p
    simp only [mem_image]
    constructor
    · rintro ⟨x,⟨z,hz,rfl⟩,rfl⟩
      rwa [hl hz]
    · intro hz
      exact ⟨pred p, ⟨p,hz,rfl⟩, hl hz⟩
  rw [← hh]
  apply telescope V (D.image pred) _ next _ _ gain price hg hp
  · intro p h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    rw [hl hx]
    exact hedge _ hx
  · exact fun p hv _ => hend p hv
  · intro p h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact hin x hx
  · intro x hx y hy h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    rw [hl ha,hl hb] at h
    rw [h]
  · rwa [hh]

end OzanForest



theorem chain_step {p r : ℚ} (hp : 1 < p) (hr : 2*p-1 ≤ r) :
    (1+1/p)*((r+1)/(r-1)) ≤ (p+1)/(p-1) := by
  have h1 : 0 < r-1 := by linarith
  have h2 : 0 < p-1 := by linarith
  have h3 : 0 < p := by linarith
  field_simp
  nlinarith [mul_nonneg (show 0 ≤ r-(2*p-1) by linarith) (show 0 ≤ p+1 by linarith)]


namespace OzanSibling

def G (x : ℕ) : ℚ := (x+1 : ℚ)/(x-1 : ℚ)
def gain (p : ℕ) : ℚ := (p+1 : ℚ)/p
def weight (p : ℕ) : ℚ :=
  if p=47 then 36/35 else if p=71 then 48/47 else if p=103 then 78/77 else G p

theorem weight_le (p : ℕ) : weight p ≤ G p := by
  unfold weight
  split_ifs with h h h <;> first | (subst p; norm_num [G]) | rfl

theorem enriched_edge {p r : ℕ} (hr : r.Prime) (hp : 3 < p) (hlt : p < r) (hd : p ∣ r+1) :
    gain p * weight r ≤ weight p := by
  have hrOdd := hr.odd_of_ne_two (by omega)
  have hgr : (0:ℚ) ≤ gain p := by unfold gain; positivity
  apply le_trans (mul_le_mul_of_nonneg_left (weight_le r) hgr)
  obtain ⟨k,hk⟩ := hd
  have lower (n : ℕ) (h : n ≤ r) (hn : 1 < n) : G r ≤ G n := by
    have hn' : (1:ℚ) < n := by exact_mod_cast hn
    have hr' : (n:ℚ) ≤ r := by exact_mod_cast h
    unfold G
    apply (div_le_div_iff₀ (by linarith) (by linarith)).2
    nlinarith
  unfold weight
  split_ifs with h h h
  · subst p
    have hh : 281 ≤ r := by
      by_contra! hs
      have : r=93 ∨ r=140 ∨ r=187 ∨ r=234 := by omega
      rcases this with h|h|h|h <;> subst r <;> norm_num at hr
    exact (mul_le_mul_of_nonneg_left (lower 281 hh (by decide)) hgr).trans (by norm_num [gain,G])
  · subst p
    have hh : 283 ≤ r := by
      by_contra! hs
      have : r=141 ∨ r=212 := by omega
      rcases this with h|h <;> subst r <;> norm_num at hr
    exact (mul_le_mul_of_nonneg_left (lower 283 hh (by decide)) hgr).trans (by norm_num [gain,G])
  · subst p
    have hh : 617 ≤ r := by
      by_contra! hs
      have : r=205 ∨ r=308 ∨ r=411 ∨ r=514 := by omega
      rcases this with h|h|h|h <;> subst r <;> norm_num at hr
    exact (mul_le_mul_of_nonneg_left (lower 617 hh (by decide)) hgr).trans (by norm_num [gain,G])
  · have hk2 : 2 ≤ k := by by_contra! hs; interval_cases k <;> simp_all <;> omega
    have hle : p*2 ≤ r+1 := hk ▸ Nat.mul_le_mul_left p hk2
    have hcast : (p:ℚ)*2 ≤ r+1 := by exact_mod_cast hle
    have hh : (2:ℚ)*p-1 ≤ r := by linarith
    have pp : (1:ℚ)<p := by exact_mod_cast (show 1<p by omega)
    have hx : gain p = 1+1/(p:ℚ) := by
      unfold gain
      field_simp [show (p:ℚ) ≠ 0 by linarith]
    rw [hx]
    exact chain_step pp hh

theorem numerical_gap :
    (221184/135109 : ℚ) * (32/30 * (128/126) * (8192/8190) / (1-8/2^17)) *
      (1014/1000) * (19/18) * (1052/1000) * ((2^21+2)/2^21)
      < 4374*2^256/(2188*(2^256+1)) := by norm_num

end OzanSibling

namespace OzanSibling
theorem starts_bound {P V : Finset ℕ} {a q : ℕ} (hp : ∀ p ∈ P, p.Prime ∧ 3<p)
    (hd : (∏ p ∈ P, (p+1)) ∣ 2^a * 3^7 * ∏ p ∈ P.erase 547, p) (hv : V ⊆ P) :
    ∏ p ∈ V, gain p ≤ ∏ p ∈ V.filter (fun t => t=q ∨ ∀ r ∈ V, ¬ r ∣ t+1), weight p := by
  classical
  let D := V.filter (fun t => t≠q ∧ ∃ r ∈ V, r ∣ t+1)
  have existsP (t) (h : t ∈ D) : ∃ r ∈ V, r ∣ t+1 := (Finset.mem_filter.mp h).2.2
  let pred := fun t => if h : t ∈ D then (existsP t h).choose else 0
  have spec {t} (h : t ∈ D) : pred t ∈ V ∧ pred t ∣ t+1 := by simpa [pred,h] using (existsP t h).choose_spec
  have ds : D ⊆ V := Finset.filter_subset _ _
  have inj : Set.InjOn pred D := by
    intro x hx y hy h
    obtain ⟨mem,div⟩ := spec hx
    obtain ⟨_,div'⟩ := spec hy
    rw [← h] at div'
    have h' := hp _ (hv mem)
    exact OzanCapacity.unshared hp hd h'.1 (by omega) (by omega) (hv (ds hx)) (hv (ds hy)) div div'
  have hroot : V.filter (fun t => t=q ∨ ∀ r ∈ V, ¬ r ∣ t+1) = V \ D := by
    ext x; simp [D]; tauto
  rw [hroot]
  apply OzanForest.selected_predecessors V D ds pred inj (fun p h => (spec h).1)
  · intro p h; unfold gain; positivity
  · intro p h; unfold weight G; have := (hp p (hv h)).2
    have hq : (3:ℚ)<p := by exact_mod_cast (hp p (hv h)).2
    split_ifs <;> first | (solve | norm_num) | exact div_pos (by linarith) (by linarith)
  · intro t ht
    obtain ⟨hr,hdv⟩ := spec ht
    have ht' := hp _ (hv (ds ht))
    have hr' := hp _ (hv hr)
    have hh := Nat.le_of_dvd (Nat.succ_pos t) hdv
    have ho := ht'.1.odd_of_ne_two (by omega)
    have ho' := hr'.1.odd_of_ne_two (by omega)
    obtain ⟨u,hu⟩ := ho; obtain ⟨v,hv'⟩ := ho'
    apply enriched_edge ht'.1 hr'.2 _ hdv
    by_contra! h
    have he : pred t=t := by omega
    rw [he] at hdv
    have hone : t ∣ 1 := (Nat.dvd_add_right (dvd_refl t)).mp hdv
    have := Nat.le_of_dvd (by decide : 0<1) hone
    omega
  · intro p h
    have h' := (hp p (hv h)).2
    unfold gain weight G
    split_ifs with h h h
    · subst p; norm_num
    · subst p; norm_num
    · subst p; norm_num
    · have hq : (3:ℚ)<p := by exact_mod_cast h'
      exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)

end OzanSibling

namespace OzanSibling
def fixed : Finset ℕ := {5,7,13,19,23,137,547}

theorem root_donors {P : Finset ℕ} {a t r : ℕ} (hp : ∀ p ∈ P, p.Prime ∧ 3<p)
    (hd : (∏ p ∈ P, (p+1)) ∣ 2^a * 3^7 * ∏ p ∈ P.erase 547, p)
    (hf : fixed ⊆ P) (ht : t ∈ P \ fixed)
    (hstart : ∀ w ∈ P \ fixed, ¬ w ∣ t+1)
    (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3) (hrt : r ∣ t+1) :
    r=13 ∨ r=19 := by
  obtain ⟨htP,htF⟩ := Finset.mem_sdiff.mp ht
  have hc := OzanCapacity.capacity hp hd r hr2
  have hpos := hr.factorization_pos_of_dvd (by omega : t+1≠0) hrt
  have hsum := Finset.single_le_sum (f:=fun w : ℕ => (w+1).factorization r)
    (fun w (_ : w ∈ P) => Nat.zero_le _) htP
  have he : r ∈ P.erase 547 := by by_contra hn; simp only [if_neg hr3,if_neg hn,Nat.zero_add] at hc; omega
  obtain ⟨hr547,hrP⟩ := Finset.mem_erase.mp he
  have hrF : r ∈ fixed := by
    by_contra hn
    exact hstart r (Finset.mem_sdiff.mpr ⟨hrP,hn⟩) hrt
  have avoid (v : ℕ) (h : v ∈ fixed) (hdv : r ∣ v+1) : False := by
    have e := OzanCapacity.unshared hp hd hr hr2 hr3 htP (hf h) hrt hdv
    exact htF (e ▸ h)
  simp [fixed] at hrF
  rcases hrF with h|h|h|h|h|h|h
  · subst r; exact (avoid 19 (by decide) (by decide)).elim
  · subst r; exact (avoid 13 (by decide) (by decide)).elim
  · exact Or.inl h
  · exact Or.inr h
  · subst r; exact (avoid 137 (by decide) (by decide)).elim
  · subst r; exact (avoid 547 (by decide) (by decide)).elim
  · contradiction

end OzanSibling

namespace OzanSibling
theorem root_cases {p k i : ℕ} (hp : p.Prime) (hk : 0<k) (hF : p ∉ fixed)
    (h11 : p≠11) (h17 : p≠17) (hgt : 3<p) (h : p+1=2^k*3^i) :
    (i=0 → k<17 → p=31 ∨ p=127 ∨ p=8191) ∧
    (i=1 → p=47 ∨ 191≤p) ∧ (i=2 → p=71 ∨ 143≤p) ∧ (i=3 → 53≤p) := by
  have h5 : p≠5 := fun e => hF (e ▸ (by decide : 5 ∈ fixed))
  have h23 : p≠23 := fun e => hF (e ▸ (by decide : 23 ∈ fixed))
  have h7 : p≠7 := fun e => hF (e ▸ (by decide : 7 ∈ fixed))
  have decide_small (m : ℕ) (e : p+1=m+1) : p=m := by omega
  refine ⟨?_,?_,?_,?_⟩
  · rintro rfl hh
    interval_cases k <;> norm_num at h <;> first | omega | (have he : p = _ := Nat.succ.inj h; subst p; norm_num at hp)
  · rintro rfl
    by_cases hlarge : 6≤k
    · have hpow := Nat.pow_le_pow_right (by decide : 0<2) hlarge
      norm_num at hpow h
      omega
    · interval_cases k <;> norm_num at h <;> first | omega | (have he : p = _ := Nat.succ.inj h; subst p; norm_num at hp)
  · rintro rfl
    by_cases hlarge : 4≤k
    · have hpow := Nat.pow_le_pow_right (by decide : 0<2) hlarge
      norm_num at hpow h
      omega
    · interval_cases k <;> norm_num at h <;> first | omega | (have he : p = _ := Nat.succ.inj h; subst p; norm_num at hp)
  · rintro rfl
    have hpow := Nat.pow_le_pow_right (by decide : 0<2) hk
    norm_num at hpow h
    omega
end OzanSibling

namespace OzanSibling
theorem spare_threes {P : Finset ℕ} {a q : ℕ} (hp : ∀ p ∈ P, p.Prime ∧ 3<p)
    (hd : (∏ p ∈ P, (p+1)) ∣ 2^a * 3^7 * ∏ p ∈ P.erase 547, p)
    (hf : fixed ⊆ P) (hq : q∈P) (hqF : q∉fixed) (hq3 : q%3=2) :
    ∑ p ∈ P \ insert q fixed, (p+1).factorization 3 ≤ 3 := by
  have hc := OzanCapacity.capacity hp hd 3 (by decide)
  have h3 : 3∉P.erase 547 := fun h => (Nat.lt_irrefl 3) (hp 3 (Finset.mem_of_mem_erase h)).2
  simp only [if_pos rfl,if_neg h3,Nat.add_zero] at hc
  let f := fun p : ℕ => (p+1).factorization 3
  let J : Finset ℕ := {5,23,137}
  have hj : J ⊆ fixed := by decide
  have hdiv (t) (ht : t ∈ J) : 3 ∣ t+1 := by
    simp [J] at ht
    rcases ht with h|h|h <;> subst t <;> decide
  have hfix : 3 ≤ fixed.sum f := calc
    3 = ∑ _t ∈ J, 1 := by decide
    _ ≤ ∑ t ∈ J, f t := Finset.sum_le_sum fun t ht =>
      Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero t) (hdiv t ht)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hj (by simp)
  have hqpos := Nat.prime_three.factorization_pos_of_dvd (show q+1≠0 by omega) (show 3∣q+1 by omega)
  have hh := Finset.sum_sdiff (f:=f) (Finset.insert_subset hq hf)
  rw [Finset.sum_insert hqF] at hh
  change (P \ insert q fixed).sum f + (f q + fixed.sum f) = P.sum f at hh
  change P.sum f ≤ 7 at hc
  change 0 < f q at hqpos
  change (P \ insert q fixed).sum f ≤ 3
  omega
end OzanSibling

namespace OzanDyadic
def price (x : ℚ) := x / (x-4)
def factor (x : ℚ) := x / (x-2)
theorem step {x : ℚ} (hx : 4<x) : factor x * price (2*x) ≤ price x := by
  unfold factor price
  have h2 : 0 < x-2 := by linarith
  have h4 : 0 < x-4 := by linarith
  have h8 : 0 < 2*x-4 := by linarith
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos h2 h8) h4]
  nlinarith

theorem tail (x : ℚ) (hx : 4<x) (n : ℕ) :
    (∏ i ∈ Finset.range n, factor (x*2^i)) * price (x*2^n) ≤ price x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : (1:ℚ) ≤ 2^n := one_le_pow₀ (by norm_num)
    have h4 : 4<x*2^n := by nlinarith
    have hp : 0 ≤ ∏ i ∈ Finset.range n, factor (x*2^i) := by
      apply Finset.prod_nonneg
      intro i _
      have hi : (1:ℚ) ≤ 2^i := one_le_pow₀ (by norm_num)
      unfold factor
      exact div_nonneg (by nlinarith) (by nlinarith)
    rw [Finset.prod_range_succ, mul_assoc, pow_succ, show x*(2^n*2)=2*(x*2^n) by ring]
    exact (mul_le_mul_of_nonneg_left (step h4) hp).trans ih

end OzanDyadic

namespace OzanWindow
open Finset

def seeds : Finset ℕ := {5,17,23,47,137}

theorem exhaust_three {P : Finset ℕ} {a q : ℕ} (hp : ∀ p ∈ P, p.Prime ∧ 3<p)
    (hd : (∏ p ∈ P,(p+1)) ∣ 2^a*3^7*∏ p ∈ P.erase 547,p)
    (hs : seeds ⊆ P) (hq : q∈P) (hqs : q∉seeds) (hq3 : q%3=2) :
    (q+1).factorization 3=1 ∧ ∀ t ∈ P, t∉insert q seeds → t%3=1 := by
  have hc := OzanCapacity.capacity hp hd 3 (by decide)
  have h3P : 3∉P.erase 547 := fun h => (Nat.lt_irrefl 3) (hp _ (mem_of_mem_erase h)).2
  simp only [if_pos rfl,if_neg h3P,Nat.add_zero] at hc
  let f := fun t : ℕ => (t+1).factorization 3
  have val {n k : ℕ} (hn : n≠0) (ha : 3^k ∣ n) (hb : ¬3^(k+1) ∣ n) :
      n.factorization 3 = k := by
    rw [Nat.prime_three.pow_dvd_iff_le_factorization hn] at ha hb
    omega
  have h6 : seeds.sum f = 6 := by
    norm_num [seeds,f,sum_insert,
      val (n:=6) (k:=1) (by decide) (by decide) (by decide),
      val (n:=18) (k:=2) (by decide) (by decide) (by decide),
      val (n:=24) (k:=1) (by decide) (by decide) (by decide),
      val (n:=48) (k:=1) (by decide) (by decide) (by decide),
      val (n:=138) (k:=1) (by decide) (by decide) (by decide)]
  have hh := sum_sdiff (f:=f) (insert_subset hq hs)
  rw [sum_insert hqs,h6] at hh
  change (P \ insert q seeds).sum f + (f q + 6) = P.sum f at hh
  have hfq := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero q) (by omega : 3∣q+1)
  change 0 < f q at hfq
  change P.sum f ≤ 7 at hc
  change f q=1 ∧ _
  refine ⟨by omega,?_⟩
  intro t ht hout
  have ht0 := single_le_sum (f:=f) (fun w (_ : w∈P \ insert q seeds) => Nat.zero_le _)
    (mem_sdiff.mpr ⟨ht,hout⟩)
  change f t ≤ (P \ insert q seeds).sum f at ht0
  have hg := hp t ht
  have hn : ¬3∣t := by
    intro h
    have := (Nat.dvd_prime hg.1).mp h
    omega
  by_contra hmod
  have hz : 3∣t+1 := by omega
  have hpos := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero t) hz
  change 0 < f t at hpos
  omega

end OzanWindow


namespace OzanExceptional
open Finset

def donors (t : ℕ) := ((t+1).primeFactors.erase 2).erase 3

theorem exceptional_factors {P : Finset ℕ} {a B t : ℕ} (hp : ∀ p ∈ P, p.Prime ∧ 3<p)
    (hd : (∏ p ∈ P,(p+1)) ∣ 2^a*3^7*∏ p ∈ P.erase 547,p)
    (ht : t∈P) (hlo : B<t) (hhi : t≤2*B) (htwoMod : t%2097152=1) (hthree : (t+1).factorization 3=1) :
    (t+1 = 6 * ∏ r ∈ donors t,r) ∧
    (∀ r ∈ donors t, r∈P.erase 547 ∧ r≤B ∧
      ∀ s ∈ P, s≤B → ¬r∣s+1) := by
  have htwo : 2 ∣ t+1 := by
    have hodd := (hp t ht).1.odd_of_ne_two (by have := (hp t ht).2; omega)
    obtain ⟨j,hj⟩ := hodd
    omega
  have fact {r} (hr : r∈donors t) : r∈P.erase 547 ∧ (t+1).factorization r=1 := by
    obtain ⟨h3,hodd⟩ := mem_erase.mp hr
    obtain ⟨hn,hm⟩ := mem_erase.mp hodd
    obtain ⟨hprime, hdiv, _⟩ := Nat.mem_primeFactors.mp hm
    have hpos := hprime.factorization_pos_of_dvd (Nat.succ_ne_zero t) hdiv
    change 0 < (t+1).factorization r at hpos
    have hc := OzanCapacity.capacity hp hd r hn
    have he := single_le_sum (f:=fun w : ℕ => (w+1).factorization r)
      (fun w (_ : w∈P) => Nat.zero_le _) ht
    simp only [if_neg h3,zero_add] at hc
    split at hc <;> rename_i h <;> first | exact ⟨h,by omega⟩ | omega
  constructor
  · have h2mem := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, htwo, Nat.succ_ne_zero t⟩
    have e := Nat.prod_factorization_pow_eq_self (Nat.succ_ne_zero t)
    change (∏ p ∈ (t+1).primeFactors, p^(t+1).factorization p) = t+1 at e
    rw [← mul_prod_erase _ _ h2mem] at e
    have h2one : (t+1).factorization 2=1 := by
      have hu : ¬2^2 ∣ t+1 := by clear * - htwoMod; omega
      have hl : 2^1 ∣ t+1 := by simpa using htwo
      rw [Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero t)] at hu hl
      change ¬ 2 ≤ (t+1).factorization 2 at hu
      change 1 ≤ (t+1).factorization 2 at hl
      omega
    have h3div : 3∣t+1 := by
      have hh : 3^1∣t+1 := (Nat.prime_three.pow_dvd_iff_le_factorization (Nat.succ_ne_zero t)).mpr (by change 1 ≤ (t+1).factorization 3; rw [hthree])
      simpa using hh
    have h3mem : 3∈(t+1).primeFactors.erase 2 :=
      mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3div,Nat.succ_ne_zero t⟩⟩
    rw [← mul_prod_erase _ _ h3mem, hthree,h2one] at e
    change 2^1*(3^1*(∏ p ∈ donors t, p^(t+1).factorization p))=t+1 at e
    refine e.symm.trans ?_
    rw [← mul_assoc]
    change 6 * _ = 6 * _
    apply congrArg (fun z : ℕ => 6*z)
    exact prod_congr rfl (fun p h => by rw [(fact h).2,pow_one])
  · intro r hr
    obtain ⟨h3,hodd⟩ := mem_erase.mp hr
    obtain ⟨hn,hm⟩ := mem_erase.mp hodd
    obtain ⟨hprime,hdiv,_⟩ := Nat.mem_primeFactors.mp hm
    have hcop := Nat.coprime_two_left.mpr (hprime.odd_of_ne_two hn)
    have hl := Nat.le_of_dvd (Nat.succ_pos t) (hcop.mul_dvd_of_dvd_of_dvd htwo hdiv)
    refine ⟨(fact hr).1,by omega,?_⟩
    intro s hs hsB hds
    have he := OzanCapacity.unshared hp hd hprime hn h3 ht hs hdiv hds
    omega

end OzanExceptional


namespace OzanWindow
open Finset

def donors (t : ℕ) := (t+1).primeFactors.erase 2

theorem window_factors {P : Finset ℕ} {a B t : ℕ} (hp : ∀ p ∈ P, p.Prime ∧ 3<p)
    (hd : (∏ p ∈ P,(p+1)) ∣ 2^a*3^7*∏ p ∈ P.erase 547,p)
    (ht : t∈P) (hlo : B<t) (hhi : t≤2*B) (hreg : t%3=1) :
    (t+1 = 2^(t+1).factorization 2 * ∏ r ∈ donors t,r) ∧
    (∀ r ∈ donors t, r∈P.erase 547 ∧ r≤B ∧
      ∀ s ∈ P, s≤B → ¬r∣s+1) := by
  have htwo : 2 ∣ t+1 := by
    have hodd := (hp t ht).1.odd_of_ne_two (by have := (hp t ht).2; omega)
    obtain ⟨j,hj⟩ := hodd
    omega
  have fact {r} (hr : r∈donors t) : r∈P.erase 547 ∧ (t+1).factorization r=1 := by
    obtain ⟨hn,hm⟩ := mem_erase.mp hr
    obtain ⟨hprime, hdiv, _⟩ := Nat.mem_primeFactors.mp hm
    have h3 : r≠3 := by rintro rfl; omega
    have hpos := hprime.factorization_pos_of_dvd (Nat.succ_ne_zero t) hdiv
    change 0 < (t+1).factorization r at hpos
    have hc := OzanCapacity.capacity hp hd r hn
    have he := single_le_sum (f:=fun w : ℕ => (w+1).factorization r)
      (fun w (_ : w∈P) => Nat.zero_le _) ht
    simp only [if_neg h3,zero_add] at hc
    split at hc <;> rename_i h <;> first | exact ⟨h,by omega⟩ | omega
  constructor
  · have h2mem := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, htwo, Nat.succ_ne_zero t⟩
    have e := Nat.prod_factorization_pow_eq_self (Nat.succ_ne_zero t)
    change (∏ p ∈ (t+1).primeFactors, p^(t+1).factorization p) = t+1 at e
    rw [← mul_prod_erase _ _ h2mem] at e
    change 2^(t+1).factorization 2 * (∏ p ∈ donors t, p^(t+1).factorization p) = t+1 at e
    refine e.symm.trans ?_
    apply congrArg (fun z => 2^(t+1).factorization 2 * z)
    exact prod_congr rfl (fun p h => by rw [(fact h).2,pow_one])
  · intro r hr
    obtain ⟨hn,hm⟩ := mem_erase.mp hr
    obtain ⟨hprime,hdiv,_⟩ := Nat.mem_primeFactors.mp hm
    have h3 : r≠3 := by rintro rfl; omega
    have hcop := Nat.coprime_two_left.mpr (hprime.odd_of_ne_two hn)
    have hl := Nat.le_of_dvd (Nat.succ_pos t) (hcop.mul_dvd_of_dvd_of_dvd htwo hdiv)
    refine ⟨(fact hr).1,by omega,?_⟩
    intro s hs hsB hds
    have he := OzanCapacity.unshared hp hd hprime hn h3 ht hs hdiv hds
    omega

theorem disjoint_donors {P : Finset ℕ} {a t u : ℕ} (hp : ∀ p ∈ P, p.Prime ∧ 3<p)
    (hd : (∏ p ∈ P,(p+1)) ∣ 2^a*3^7*∏ p ∈ P.erase 547,p)
    (ht : t∈P) (hu : u∈P) (hne : t≠u) (hreg : t%3=1) :
    Disjoint (donors t) (donors u) := by
  apply Finset.disjoint_left.mpr
  intro r hr hs
  obtain ⟨h2,hm⟩ := mem_erase.mp hr
  obtain ⟨hprime,hdiv,_⟩ := Nat.mem_primeFactors.mp hm
  have h3 : r≠3 := by rintro rfl; omega
  exact hne (OzanCapacity.unshared hp hd hprime h2 h3 ht hu hdiv
    (Nat.dvd_of_mem_primeFactors (mem_erase.mp hs).2))

end OzanWindow

namespace OzanSearch
open Finset

def valid (D : ℕ → Finset ℕ) (U S : Finset ℕ) : Prop :=
  (∀ t ∈ S, D t ⊆ U) ∧
  ∀ t ∈ S, ∀ s ∈ S, t ≠ s → Disjoint (D t) (D s)

theorem insert_valid {D : ℕ → Finset ℕ} {U S : Finset ℕ} {t : ℕ} (ht : t∉S) :
    valid D U (insert t S) ↔ D t ⊆ U ∧ valid D (U \ D t) S := by
  constructor
  · rintro ⟨hp,hd⟩
    refine ⟨hp t (mem_insert_self ..),⟨?_,?_⟩⟩
    · intro s hs r hr
      exact mem_sdiff.mpr ⟨hp s (mem_insert_of_mem hs) hr, fun h =>
        (disjoint_left.mp (hd s (mem_insert_of_mem hs) t (mem_insert_self ..)
          (fun e => ht (e ▸ hs)))) hr h⟩
    · intro i hi j hj; exact hd i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)
  · rintro ⟨hU,hp,hd⟩
    have ds {s} (hs : s∈S) : Disjoint (D s) (D t) :=
      disjoint_left.mpr (fun _ h => (mem_sdiff.mp (hp s hs h)).2)
    constructor
    · intro i hi; rcases mem_insert.mp hi with rfl|hi
      · exact hU
      · exact (hp i hi).trans sdiff_subset
    · intro i hi j hj hn
      by_cases ei : i=t
      · subst i
        exact (ds ((mem_insert.mp hj).resolve_left (Ne.symm hn))).symm
      · have hiS := (mem_insert.mp hi).resolve_left ei
        by_cases ej : j=t
        · subst j; exact ds hiS
        · exact hd i hiS j ((mem_insert.mp hj).resolve_left ej) hn

def search (D : ℕ → Finset ℕ) : List ℕ → Finset ℕ → Finset (Finset ℕ)
  | [], _ => {∅}
  | t :: ts, U => search D ts U ∪
      (if D t ⊆ U then (search D ts (U \ D t)).image (insert t) else ∅)

theorem search_exact (D : ℕ → Finset ℕ) (L : List ℕ) (hn : L.Nodup) (U S : Finset ℕ) :
    S∈search D L U ↔ S⊆L.toFinset ∧ valid D U S := by
  induction L generalizing U S with
  | nil => by_cases e : S=∅ <;> simp [search,valid,e]
  | cons t L ih =>
    obtain ⟨ht,hl⟩ := List.nodup_cons.mp hn
    have ht' : t∉L.toFinset := by simpa using ht
    simp only [search,mem_union,List.toFinset_cons]
    constructor
    · rintro (h|h)
      · obtain ⟨hs,hv⟩ := (ih hl U S).mp h
        exact ⟨hs.trans (subset_insert ..),hv⟩
      · split at h
        next hu =>
          obtain ⟨T,hT,rfl⟩ := mem_image.mp h
          obtain ⟨hs,hv⟩ := (ih hl _ _).mp hT
          exact ⟨insert_subset_insert _ hs,(insert_valid (fun h => ht' (hs h))).mpr ⟨hu,hv⟩⟩
        next => simp at h
    · rintro ⟨hs,hv⟩
      by_cases h : t∈S
      · have hsub : S.erase t ⊆ L.toFinset := by
          intro r hr
          exact (mem_insert.mp (hs (mem_of_mem_erase hr))).resolve_left (ne_of_mem_erase hr)
        have hv' : valid D U (insert t (S.erase t)) := by simpa [h] using hv
        obtain ⟨hu,hv''⟩ := (insert_valid (by simp : t∉S.erase t)).mp hv'
        right; rw [if_pos hu]
        exact mem_image.mpr ⟨S.erase t,(ih hl _ _).mpr ⟨hsub,hv''⟩,insert_erase h⟩
      · left; apply (ih hl _ _).mpr
        exact ⟨fun r hr => (mem_insert.mp (hs hr)).resolve_left (fun e => h (e ▸ hr)),hv⟩
end OzanSearch

namespace OzanSearch
open Finset

def candidates (B : ℕ) (U : Finset ℕ) : Finset ℕ :=
  (U.powerset.biUnion fun D =>
    let d := ∏ r ∈ D, r
    insert (6*d-1) ((range ((2*B+1).log2+1)).image fun k => 2^k*d-1)).filter
      (fun t => B<t ∧ t≤2*B ∧ t.Prime ∧ (t%3=1 ∨ (t%3=2 ∧ t%2097152=1)))

theorem candidate_covered {B t : ℕ} {U D : Finset ℕ} (hDU : D⊆U)
    (hb : B<t) (hc : t≤2*B) (hp : t.Prime)
    (h : (t%3=1 ∧ ∃ k : ℕ, t+1=2^k*(∏ r ∈ D,r)) ∨
         (t%3=2 ∧ t%2097152=1 ∧ t+1=6*(∏ r ∈ D,r))) :
    t∈candidates B U := by
  apply mem_filter.mpr
  constructor
  · apply mem_biUnion.mpr
    refine ⟨D,mem_powerset.mpr hDU,?_⟩
    rcases h with ⟨_,k,hk⟩|⟨_,_,hq⟩
    · apply mem_insert_of_mem
      apply mem_image.mpr
      have hd : 0 < ∏ r ∈ D,r := by
        by_contra! hz
        have : (∏ r ∈ D,r)=0 := by omega
        simp [this] at hk
      have hx := Nat.le_mul_of_pos_right (2^k) hd
      have hy : k ≤ (2*B+1).log2 := (Nat.le_log2 (by omega)).mpr (by omega)
      exact ⟨k,mem_range.mpr (Nat.lt_succ_of_le hy), by change 2^k*(∏ r ∈ D,r)-1=t; rw [← hk]; simp⟩
    · apply mem_insert.mpr; left; change t=6*(∏ r ∈ D,r)-1; rw [← hq]; simp
  · exact ⟨hb,hc,hp,h.elim (fun v => Or.inl v.1) (fun v => Or.inr ⟨v.1,v.2.1⟩)⟩
end OzanSearch

namespace OzanSearch
open Finset
def primePrefix (P : Finset ℕ) (B : ℕ) := P.filter (· ≤ B)
def pool (T : Finset ℕ) := (T.erase 547).filter (fun r => ∀ s ∈ T, ¬r∣s+1)
def window (P : Finset ℕ) (B : ℕ) := P.filter (fun t => B<t ∧ t≤2*B)

theorem true_window {P : Finset ℕ} {a B q : ℕ} (hp : ∀ p ∈ P, p.Prime ∧ 3<p)
    (hd : (∏ p ∈ P,(p+1)) ∣ 2^a*3^7*∏ p ∈ P.erase 547,p)
    (hs : OzanWindow.seeds ⊆ primePrefix P B) (hq : q∈P) (hqs : q∉OzanWindow.seeds)
    (hq3 : q%3=2) (hq2 : q%2097152=1) :
    window P B ∈ search OzanExceptional.donors ((candidates B (pool (primePrefix P B))).sort (· ≤ ·))
      (pool (primePrefix P B)) := by
  let U := pool (primePrefix P B)
  have hh := OzanWindow.exhaust_three hp hd (hs.trans (filter_subset _ _)) hq hqs hq3
  have spec {t} (ht : t∈window P B) :
      OzanExceptional.donors t ⊆ U ∧ t∈candidates B U := by
    obtain ⟨htP,lo,hi⟩ := mem_filter.mp ht
    have avail {r} (hr : r∈P.erase 547 ∧ r≤B ∧ ∀ s∈P,s≤B → ¬r∣s+1) : r∈U :=
      mem_filter.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hr.1).1,mem_filter.mpr
        ⟨mem_of_mem_erase hr.1,hr.2.1⟩⟩,fun s h => hr.2.2 s (mem_filter.mp h).1 (mem_filter.mp h).2⟩
    by_cases he : t=q
    · subst t
      obtain ⟨eqn,prop⟩ := OzanExceptional.exceptional_factors hp hd htP lo hi hq2 hh.1
      have sub := fun r h => avail (prop r h)
      exact ⟨sub,candidate_covered sub lo hi (hp _ htP).1 (Or.inr ⟨hq3,hq2,eqn⟩)⟩
    · have hn : t∉OzanWindow.seeds := fun h => (Nat.not_le_of_gt lo) (mem_filter.mp (hs h)).2
      have reg := hh.2 t htP (by simpa using And.intro he hn)
      obtain ⟨eqn,prop⟩ := OzanWindow.window_factors hp hd htP lo hi reg
      have sub : OzanWindow.donors t ⊆ U := fun r h => avail (prop r h)
      exact ⟨(erase_subset 3 (OzanWindow.donors t)).trans sub,
        candidate_covered sub lo hi (hp _ htP).1 (Or.inl ⟨reg,_,eqn⟩)⟩
  apply (search_exact _ _ (Finset.sort_nodup _ _) _ _).mpr
  constructor
  · rw [Finset.sort_toFinset]; intro t ht; exact (spec ht).2
  · refine ⟨fun t ht => (spec ht).1,?_⟩
    intro t ht s hs' hn
    apply disjoint_left.mpr
    intro r hr hr'
    obtain ⟨h3,hm⟩ := mem_erase.mp hr
    obtain ⟨h2,hm'⟩ := mem_erase.mp hm
    exact hn (OzanCapacity.unshared hp hd (Nat.prime_of_mem_primeFactors hm') h2 h3
      (mem_filter.mp ht).1 (mem_filter.mp hs').1 (Nat.dvd_of_mem_primeFactors hm')
      (Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (mem_of_mem_erase hr'))))
end OzanSearch

namespace OzanSibling

theorem wpos {p : ℕ} (h : 3<p) : 0<weight p := by
  have : (3:ℚ)<p := by exact_mod_cast h
  unfold weight G
  split_ifs <;> first | (solve | norm_num) | exact div_pos (by linarith) (by linarith)

theorem Ganti {n p : ℕ} (hn : 1<n) (h : n≤p) : G p ≤ G n := by
  have hn' : (1:ℚ)<n := by exact_mod_cast hn
  have hp' : (n:ℚ)≤p := by exact_mod_cast h
  unfold G
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith

theorem two_three {m : ℕ} (hm : m≠0)
    (hs : ∀ r, r.Prime → r ∣ m → r=2 ∨ r=3) :
    m = 2^m.factorization 2 * 3^m.factorization 3 := by
  apply Nat.eq_of_factorization_eq hm (by positivity)
  intro r
  rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
    Nat.factorization_pow, Nat.factorization_pow, Nat.prime_two.factorization,
    Nat.prime_three.factorization]
  by_cases ha : r=2
  · subst r; simp
  by_cases hb : r=3
  · subst r; simp
  have hzero : m.factorization r=0 := by
    by_contra! h
    have hmem : r ∈ m.primeFactors := by
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    exact (hs r (Nat.prime_of_mem_primeFactors hmem) (Nat.dvd_of_mem_primeFactors hmem)).elim ha hb
  simp [Finsupp.single_apply,Ne.symm ha,Ne.symm hb,hzero]

theorem with_threes (X : Finset ℕ) (i : ℕ → ℕ)
    (hgt : ∀ p ∈ X, 3<p) (hpos : ∀ p ∈ X, 0 < i p)
    (hc : ∀ p ∈ X, (i p=1 → p=47 ∨ 191≤p) ∧
      (i p=2 → p=71 ∨ 143≤p) ∧ (i p=3 → 53≤p))
    (hb : ∑ p ∈ X, i p ≤ 3) :
    ∏ p ∈ X, weight p ≤ (1052/1000:ℚ) := by
  have point {p} (hp : p ∈ X) (hn : p≠47) :
      (i p=1 → weight p ≤ 1011/1000) ∧
      (i p=2 → weight p ≤ (1011/1000)^2) ∧
      (i p=3 → weight p ≤ (1014/1000)^3) := by
    obtain ⟨a,b,c⟩ := hc p hp
    refine ⟨fun h => (weight_le p).trans ((Ganti (by decide) ((a h).resolve_left hn)).trans (by norm_num [G])),?_,?_⟩
    · intro h
      obtain rfl | h := b h
      · norm_num [weight]
      · exact (weight_le p).trans ((Ganti (by decide) h).trans (by norm_num [G]))
    · intro h
      exact (weight_le p).trans ((Ganti (by decide) (c h)).trans (by norm_num [G]))
  have prodB {Y : Finset ℕ} {b : ℚ} (hY : Y ⊆ X)
      (h : ∀ p ∈ Y, weight p ≤ b^i p) : ∏ p ∈ Y, weight p ≤ b^(∑ p ∈ Y,i p) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod (fun p hp => (wpos (hgt p (hY hp))).le) h
  by_cases he : 47 ∈ X
  · let Y := X.erase 47
    have hs := Finset.sum_erase_add X i he
    have hh : ∑ p ∈ Y, i p ≤ 2 := by
      have := hpos 47 he
      dsimp [Y]; omega
    have hle := prodB (Y:=Y) (b:=1011/1000) (Finset.erase_subset _ _) (by
      intro p hp
      obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hp
      obtain ⟨a,b,c⟩ := point hm hne
      have := (Finset.single_le_sum (f:=i) (fun _ _ => Nat.zero_le _) hp).trans hh
      have := hpos p hm
      rcases (show i p=1 ∨ i p=2 by omega) with H|H
      · rw [H,pow_one]; exact a H
      · rw [H]; exact b H)
    rw [← Finset.prod_erase_mul X weight he]
    have heq : weight 47 = 36/35 := by norm_num [weight]
    rw [heq]
    change (∏ p ∈ Y, weight p) * _ ≤ _
    exact (mul_le_mul_of_nonneg_right
      (hle.trans (pow_le_pow_right₀ (by norm_num : (1:ℚ)≤1011/1000) hh)) (by norm_num)).trans (by norm_num)
  · have hle := prodB (Y:=X) (b:=1014/1000) (fun _ h => h) (by
      intro p hp
      have hn : p≠47 := fun e => he (e ▸ hp)
      obtain ⟨a,b,c⟩ := point hp hn
      have := (Finset.single_le_sum (f:=i) (fun _ _ => Nat.zero_le _) hp).trans hb
      have := hpos p hp
      rcases (show i p=1 ∨ i p=2 ∨ i p=3 by omega) with H|H|H
      · rw [H,pow_one]; exact (a H).trans (by norm_num)
      · rw [H]; exact (b H).trans (by norm_num)
      · rw [H]; exact c H)
    exact (hle.trans (pow_le_pow_right₀ (by norm_num : (1:ℚ)≤1014/1000) hb)).trans (by norm_num)
end OzanSibling

namespace OzanSibling
open Finset

theorem charged_roots {P V U : Finset ℕ} {a B q : ℕ} (hp : ∀ p ∈ P, p.Prime ∧ 3<p)
    (hd : (∏ p ∈ P,(p+1)) ∣ 2^a*3^7*∏ p ∈ P.erase 547,p)
    (hB : 1<B) (hV : V⊆P) (hlo : ∀ t∈V, B≤t)
    (hU : ∀ r∈U, r∈P)
    (hw : ∀ t∈V, t≠q → ∃ r∈U, r∣t+1) :
    ∏ t∈V, weight t ≤ (G B)^(U.card+1) := by
  classical
  have wit (t) (h : t ∈ V.erase q) : ∃ r∈U, r∣t+1 := hw t (mem_of_mem_erase h) (ne_of_mem_erase h)
  let f := fun t => if h : t∈V.erase q then (wit t h).choose else 0
  have spec {t} (ht : t∈V.erase q) : f t∈U ∧ f t∣t+1 := by
    simpa only [f,dif_pos ht] using (wit t ht).choose_spec
  have hc : (V.erase q).card ≤ U.card := card_le_card_of_injOn f (fun t ht => (spec ht).1) (by
    intro t ht s hs eqn
    have h := hp (f t) (hU _ (spec ht).1)
    have hs' := (spec hs).2
    rw [← eqn] at hs'
    exact OzanCapacity.unshared hp hd h.1 (by omega) (by omega)
      (hV (mem_of_mem_erase ht)) (hV (mem_of_mem_erase hs)) (spec ht).2 hs')
  have hn : V.card≤U.card+1 := by
    by_cases h : q∈V
    · have := card_erase_add_one h; omega
    · rw [erase_eq_of_notMem h] at hc; omega
  have hM : 1≤G B := by
    have h : (1:ℚ)<B := by exact_mod_cast hB
    unfold G
    apply (one_le_div (by linarith)).mpr
    linarith
  calc
    _ ≤ ∏ _t ∈ V,G B := prod_le_prod (fun t ht => (wpos (hp _ (hV ht)).2).le)
      (fun t ht => (weight_le t).trans (Ganti hB (hlo t ht)))
    _ = _ := prod_const _
    _ ≤ _ := pow_le_pow_right₀ hM hn
end OzanSibling

namespace OzanSearch
open Finset OzanSibling
theorem pure_start {P : Finset ℕ} {a t B : ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ 3<p)
    (hd : (∏ p ∈ P,(p+1)) ∣ 2^a*3^7*∏ p ∈ P.erase 547,p)
    (ht : t ∈ P \ primePrefix P B) (hreg : t%3=1)
    (hstart : ∀ r∈P \ primePrefix P B, ¬r∣t+1)
    (hfree : ∀ r∈pool (primePrefix P B), ¬r∣t+1) :
    t+1 = 2^(t+1).factorization 2 := by
  obtain ⟨htP,htF⟩ := mem_sdiff.mp ht
  have fac := two_three (m:=t+1) (by omega) (by
    intro r hr hrt
    by_contra! bad
    have h2 := bad.1
    have h3 := bad.2
    have hc := OzanCapacity.capacity hp hd r h2
    have hpos := hr.factorization_pos_of_dvd (by omega : t+1≠0) hrt
    have hsum := single_le_sum (f:=fun w : ℕ => (w+1).factorization r)
      (fun w (_ : w∈P) => Nat.zero_le _) htP
    have he : r∈P.erase 547 := by
      by_contra hn
      simp only [if_neg h3,if_neg hn,Nat.zero_add] at hc
      omega
    obtain ⟨hn547,hrP⟩ := mem_erase.mp he
    have hpre : r∈primePrefix P B := by
      by_contra hn; exact hstart r (mem_sdiff.mpr ⟨hrP,hn⟩) hrt
    apply hfree r _ hrt
    apply mem_filter.mpr
    refine ⟨mem_erase.mpr ⟨hn547,hpre⟩,?_⟩
    intro s hs hds
    have e := OzanCapacity.unshared hp hd hr h2 h3 htP (mem_filter.mp hs).1 hrt hds
    exact htF (e ▸ hs))
  simpa [Nat.factorization_eq_zero_of_not_dvd (by omega : ¬3∣t+1)] using fac
end OzanSearch

namespace OzanSibling
open Finset
theorem variable_tail (m : ℕ) (hpow : 8 < (2:ℚ)^m) (Y : Finset ℕ) (k : ℕ → ℕ)
    (hk : ∀ p ∈ Y, m ≤ k p ∧ p+1=2^(k p)) :
    ∏ p ∈ Y, G p ≤ 1/(1-8/(2:ℚ)^m) := by
  let off := fun p => k p-m
  let f := fun j : ℕ => OzanDyadic.factor ((2:ℚ)^m*2^j)
  have formula {p} (hp : p ∈ Y) : G p = f (off p) := by
    obtain ⟨h1,h2⟩ := hk p hp
    have he : m+off p=k p := by dsimp [off];omega
    have h : (2:ℚ)^m*2^(off p)=(p:ℚ)+1 := by rw [← pow_add,he]; exact_mod_cast h2.symm
    simp only [f,OzanDyadic.factor,h,G]
    ring_nf
  have inj : Set.InjOn off Y := by
    intro p hp r hr he
    obtain ⟨h1,h2⟩ := hk p hp
    obtain ⟨h3,h4⟩ := hk r hr
    change k p-m=k r-m at he
    rw [show k p=k r by omega] at h2
    omega
  let n := (Y.image off).sup id + 1
  have hs : Y.image off ⊆ range n := by
    intro j hj
    have h := le_sup (s:=Y.image off) (f:=id) hj
    exact mem_range.mpr (Nat.lt_succ_of_le h)
  have large (j : ℕ) : 8 < (2:ℚ)^m*2^j := hpow.trans_le (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
  have one (j) : 1 ≤ f j := by
    have hj : (1:ℚ)≤2^j := one_le_pow₀ (by norm_num)
    unfold f OzanDyadic.factor
    apply (one_le_div (by linarith [large j])).mpr
    linarith
  have hprod := prod_le_prod_of_subset_of_one_le hs
    (fun j _ => (show (0:ℚ)≤1 by decide).trans (one j)) (fun j _ _ => one j)
  have htail := OzanDyadic.tail (2^m) (by linarith) n
  have hj : (1:ℚ)≤2^n := one_le_pow₀ (by norm_num)
  have hprice : 1≤OzanDyadic.price ((2:ℚ)^m*2^n) := by
    unfold OzanDyadic.price; apply (one_le_div (by linarith [large n])).mpr; linarith
  have hn : 0≤∏ j ∈ range n,f j := prod_nonneg fun j _ => (by decide : (0:ℚ)≤1).trans (one j)
  have hb : OzanDyadic.price ((2:ℚ)^m) ≤ 1/(1-8/(2:ℚ)^m) := by
    let x : ℚ := 2^m
    change 8 < x at hpow
    change x/(x-4) ≤ 1/(1-8/x)
    have hx : 0 < x := by linarith
    have hpos : 0 < 1-8/x := sub_pos.mpr ((div_lt_one hx).mpr hpow)
    apply (div_le_div_iff₀ (by linarith) hpos).mpr
    field_simp
    nlinarith
  calc
    _ = ∏ p ∈ Y, f (off p) := prod_congr rfl fun _ h => formula h
    _ = ∏ j ∈ Y.image off, f j := (prod_image inj).symm
    _ ≤ ∏ j ∈ range n, f j := hprod
    _ ≤ _ := (le_mul_of_one_le_right hn hprice).trans (htail.trans hb)
end OzanSibling

namespace OzanSearch
open Finset OzanSibling

def ceilingFactor (B : ℕ) (T : Finset ℕ) : ℚ :=
  (G B)^((pool T).card+1) * (1/(1-8/(2:ℚ)^((B+1).log2+1)))

theorem exterior_bound {P : Finset ℕ} {a B q : ℕ}
    (hp : ∀ p∈P, p.Prime ∧ 3<p)
    (hd : (∏ p∈P,(p+1)) ∣ 2^a*3^7*∏ p∈P.erase 547,p)
    (hs : OzanWindow.seeds ⊆ primePrefix P B)
    (hq : q∈P) (hqs : q∉OzanWindow.seeds) (hq3 : q%3=2)
    (hb : 8≤B) :
    (∏ t∈P \ primePrefix P B, gain t) ≤ ceilingFactor B (primePrefix P B) := by
  let T := primePrefix P B
  let V := P \ T
  let U := pool T
  let R := V.filter (fun t => t=q ∨ ∀ r∈V, ¬r∣t+1)
  let C := R.filter (fun t => t=q ∨ ∃ r∈U,r∣t+1)
  let Y := R \ C
  let m := (B+1).log2+1
  have vP {t} (h : t∈V) : t∈P := (mem_sdiff.mp h).1
  have lo {t} (h : t∈V) : B<t := by
    by_contra! hh; exact (mem_sdiff.mp h).2 (mem_filter.mpr ⟨vP h,hh⟩)
  have cV {t} (h : t∈C) : t∈V := (mem_filter.mp (mem_filter.mp h).1).1
  have charge : (∏ t∈C,weight t) ≤ (G B)^(U.card+1) :=
    charged_roots (q:=q) hp hd (by omega) (fun _ h => vP (cV h))
      (fun t h => (lo (cV h)).le) (fun r hr => (mem_filter.mp (mem_of_mem_erase (mem_filter.mp hr).1)).1)
      (fun t ht hn => (mem_filter.mp ht).2.resolve_left hn)
  have eh := OzanWindow.exhaust_three hp hd (hs.trans (filter_subset _ _)) hq hqs hq3
  have yV {t} (h : t∈Y) : t∈V := (mem_filter.mp (mem_sdiff.mp h).1).1
  have dy {t} (ht : t∈Y) : m≤(t+1).factorization 2 ∧ t+1=2^(t+1).factorization 2 := by
    obtain ⟨hr,hc⟩ := mem_sdiff.mp ht
    have notC : ¬(t=q ∨ ∃ r∈U,r∣t+1) := fun h => hc (mem_filter.mpr ⟨hr,h⟩)
    have hn : t≠q := fun h => notC (.inl h)
    have hout : t∉OzanWindow.seeds := fun h => (mem_sdiff.mp (yV ht)).2 (hs h)
    have reg := eh.2 t (vP (yV ht)) (by simpa using And.intro hn hout)
    have eqn := pure_start hp hd (yV ht) reg ((mem_filter.mp hr).2.resolve_left hn)
      (fun r h hdv => notC (.inr ⟨r,h,hdv⟩))
    refine ⟨(Nat.log2_lt (Nat.succ_ne_zero B)).mpr ?_,eqn⟩
    rw [← eqn]; exact Nat.succ_lt_succ (lo (yV ht))
  have hm : 8<(2:ℚ)^m := by
    have h := Nat.lt_log2_self (n:=B+1)
    have hn : 8<(2:ℕ)^m := by exact lt_trans (by omega : 8<B+1) h
    exact_mod_cast hn
  have pure := variable_tail m hm Y (fun t => (t+1).factorization 2) (fun t h => dy h)
  have hpos (t) (h : t∈Y) := (wpos (hp t (vP (yV h))).2).le
  have hY := (prod_le_prod hpos (fun t (_ : t∈Y) => weight_le t)).trans pure
  have hC : C⊆R := filter_subset _ _
  apply (starts_bound (q:=q) hp hd (sdiff_subset (t:=T))).trans
  change (∏ t∈R,weight t) ≤ _
  rw [← prod_sdiff (f:=weight) hC,mul_comm]
  exact mul_le_mul charge hY (prod_nonneg hpos)
    ((prod_nonneg (fun t h => (wpos (hp t (vP (cV h))).2).le)).trans charge)
end OzanSearch

namespace OzanSearch
open Finset OzanSibling
def threes (t : ℕ) := (t+1).factorization 3
def spare (T : Finset ℕ) := 7-T.sum threes

theorem mixed_card {P T C U : Finset ℕ} {a : ℕ} (hp : ∀ p∈P, p.Prime ∧ 3<p)
    (hd : (∏ p∈P,(p+1)) ∣ 2^a*3^7*∏ p∈P.erase 547,p)
    (hT : T⊆P) (hC : C⊆P \ T) (hU : U⊆P)
    (hc : ∀ t∈C, 3∣t+1 ∨ ∃ r∈U,r∣t+1) :
    C.card ≤ U.card + spare T := by
  classical
  let A := C.filter (fun t => 3∣t+1)
  let D := C \ A
  have vP {t} (h : t∈C) := (mem_sdiff.mp (hC h)).1
  have bound := OzanCapacity.capacity hp hd 3 (by decide)
  have not3 : 3∉P.erase 547 := fun h => (Nat.lt_irrefl 3) (hp _ (mem_of_mem_erase h)).2
  change P.sum threes ≤ _ at bound
  simp [not3] at bound
  have tot := sum_sdiff (f:=threes) hT
  change (P \ T).sum threes + T.sum threes = P.sum threes at tot
  have cardA : A.card ≤ spare T := by
    have e : (∑ t∈A,(1:ℕ)) ≤ ∑ t∈A,threes t := sum_le_sum fun t ht =>
      Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero t) (mem_filter.mp ht).2
    have sub : A ⊆ P \ T := (filter_subset _ _).trans hC
    have es := sum_le_sum_of_subset_of_nonneg (f:=threes) sub (by simp)
    simp only [sum_const,nsmul_eq_mul,mul_one] at e
    change A.card ≤ A.sum threes at e
    change A.sum threes ≤ (P \ T).sum threes at es
    unfold spare; omega
  have donor (t) (h : t∈D) : ∃ r∈U,r∣t+1 := by
    obtain ⟨hC',hna⟩ := mem_sdiff.mp h
    exact (hc t hC').resolve_left (fun hdv => hna (mem_filter.mpr ⟨hC',hdv⟩))
  let f := fun t => if h : t∈D then (donor t h).choose else 0
  have sp {t} (h : t∈D) : f t∈U ∧ f t∣t+1 := by
    simpa only [f,dif_pos h] using (donor t h).choose_spec
  have cardD : D.card ≤ U.card := card_le_card_of_injOn f (fun t h => (sp h).1) (by
    intro t ht s hs eqn
    have h := hp (f t) (hU (sp ht).1)
    have hdv := (sp hs).2; rw [← eqn] at hdv
    exact OzanCapacity.unshared hp hd h.1 (by omega) (by omega) (vP (mem_sdiff.mp ht).1)
      (vP (mem_sdiff.mp hs).1) (sp ht).2 hdv)
  have e := card_sdiff_add_card_eq_card (show A⊆C from filter_subset _ _)
  change D.card+A.card=C.card at e
  omega
end OzanSearch

namespace OzanSearch
open Finset OzanSibling

def generalFactor (B : ℕ) (T : Finset ℕ) : ℚ :=
  (G B)^((pool T).card+spare T) * (1/(1-8/(2:ℚ)^((B+1).log2+1)))

theorem all_prefix_bound {P : Finset ℕ} {a B : ℕ}
    (hp : ∀ p∈P, p.Prime ∧ 3<p)
    (hd : (∏ p∈P,(p+1)) ∣ 2^a*3^7*∏ p∈P.erase 547,p)
    (hb : 8≤B) :
    (∏ t∈P \ primePrefix P B, gain t) ≤ generalFactor B (primePrefix P B) := by
  let T := primePrefix P B
  let V := P \ T
  let U := pool T
  let R := V.filter (fun t => t=0 ∨ ∀ r∈V, ¬r∣t+1)
  let C := R.filter (fun t => 3∣t+1 ∨ ∃ r∈U,r∣t+1)
  let Y := R \ C
  let m := (B+1).log2+1
  have vP {t} (h : t∈V) : t∈P := (mem_sdiff.mp h).1
  have lo {t} (h : t∈V) : B<t := by
    by_contra! hh; exact (mem_sdiff.mp h).2 (mem_filter.mpr ⟨vP h,hh⟩)
  have cV {t} (h : t∈C) : t∈V := (mem_filter.mp (mem_filter.mp h).1).1
  have count : C.card≤U.card+spare T :=
    mixed_card hp hd (filter_subset _ _) (fun _ h => cV h)
      (fun _ h => (mem_filter.mp (mem_of_mem_erase (mem_filter.mp h).1)).1)
      (fun _ h => (mem_filter.mp h).2)
  have hB1 : 1≤G B := by
    have b : (1:ℚ)<B := by exact_mod_cast (by omega : 1<B)
    unfold G; exact (one_le_div (by linarith)).mpr (by linarith)
  have charge : (∏ t∈C,weight t) ≤ (G B)^(U.card+spare T) := calc
    _ ≤ ∏ _t∈C,G B := prod_le_prod (fun t ht => (wpos (hp t (vP (cV ht))).2).le)
      (fun t ht => (weight_le t).trans (Ganti (by omega) (lo (cV ht)).le))
    _ = _ := prod_const _
    _ ≤ _ := pow_le_pow_right₀ hB1 count
  have yV {t} (h : t∈Y) : t∈V := (mem_filter.mp (mem_sdiff.mp h).1).1
  have dy {t} (ht : t∈Y) : m≤(t+1).factorization 2 ∧ t+1=2^(t+1).factorization 2 := by
    obtain ⟨hr,hc⟩ := mem_sdiff.mp ht
    have notC : ¬(3∣t+1 ∨ ∃ r∈U,r∣t+1) := fun h => hc (mem_filter.mpr ⟨hr,h⟩)
    have gt := (hp t (vP (yV ht))).2
    have hn : t≠0 := by omega
    have hd3 : ¬3∣t+1 := fun h => notC (.inl h)
    have hnt : ¬3∣t := by
      intro h; rcases (Nat.dvd_prime (hp t (vP (yV ht))).1).mp h with e|e <;> omega
    have reg : t%3=1 := by omega
    have eqn := pure_start hp hd (yV ht) reg ((mem_filter.mp hr).2.resolve_left hn)
      (fun r h hdv => notC (.inr ⟨r,h,hdv⟩))
    refine ⟨(Nat.log2_lt (Nat.succ_ne_zero B)).mpr ?_,eqn⟩
    rw [← eqn]; exact Nat.succ_lt_succ (lo (yV ht))
  have hm : 8<(2:ℚ)^m := by
    have h := Nat.lt_log2_self (n:=B+1)
    have hn : 8<(2:ℕ)^m := by exact lt_trans (by omega : 8<B+1) h
    exact_mod_cast hn
  have pure := variable_tail m hm Y (fun t => (t+1).factorization 2) (fun t h => dy h)
  have hpos (t) (h : t∈Y) := (wpos (hp t (vP (yV h))).2).le
  have hY := (prod_le_prod hpos (fun t (_ : t∈Y) => weight_le t)).trans pure
  have hC : C⊆R := filter_subset _ _
  apply (starts_bound (q:=0) hp hd (sdiff_subset (t:=T))).trans
  change (∏ t∈R,weight t) ≤ _
  rw [← prod_sdiff (f:=weight) hC,mul_comm]
  exact mul_le_mul charge hY (prod_nonneg hpos)
    ((prod_nonneg (fun t h => (wpos (hp t (vP (cV h))).2).le)).trans charge)
end OzanSearch

namespace OzanSearch
open Finset

theorem strict_prefix {P T : Finset ℕ} (hs : T ⊆ P)
    (h : 2188*(∏ p ∈ P,(p+1)) < 4374*∏ p ∈ P,p) :
    2188*(∏ p ∈ T,(p+1)) < 4374*∏ p ∈ T,p := by
  by_contra! hf
  have le : (∏ p ∈ P \ T,p) ≤ ∏ p ∈ P \ T,(p+1) :=
    prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.le_succ _)
  have b := Nat.mul_le_mul hf le
  rw [← prod_sdiff (f:=fun p : ℕ => p+1) hs,← prod_sdiff (f:=fun p : ℕ => p) hs] at h
  exact (not_le_of_gt h) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using b)

def forbidden : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,67,73,103,127,137,547,1951,2143}
theorem incompatible {P : Finset ℕ} (h : 2188*(∏ p ∈ P,(p+1)) < 4374*∏ p ∈ P,p) :
    ¬ forbidden ⊆ P := by
  intro hs
  have hc := strict_prefix hs h
  exact (by decide +kernel : ¬ 2188*(∏ p ∈ forbidden,(p+1)) < 4374*∏ p ∈ forbidden,p) hc
end OzanSearch

namespace OzanSearch
open Finset

def advance (B : ℕ) (T : Finset ℕ) : Finset (Finset ℕ) :=
  (search OzanExceptional.donors ((candidates B (pool T)).sort (· ≤ ·)) (pool T)).image (T ∪ ·)

def states (B : ℕ) (initial : Finset (Finset ℕ)) (keep : ℕ → Finset ℕ → Bool) :
    ℕ → Finset (Finset ℕ)
  | 0 => initial
  | n+1 => ((states B initial keep n).biUnion (advance (B*2^n))).filter (keep (B*2^(n+1)) ·)

theorem path_survives {P : Finset ℕ} {a B q : ℕ} {I : Finset (Finset ℕ)}
    {keep : ℕ → Finset ℕ → Bool} (hp : ∀ p ∈ P, p.Prime ∧ 3<p)
    (hd : (∏ p ∈ P,(p+1)) ∣ 2^a*3^7*∏ p ∈ P.erase 547,p)
    (hs : OzanWindow.seeds ⊆ primePrefix P B) (hq : q∈P) (hqs : q∉OzanWindow.seeds)
    (hq3 : q%3=2) (hq2 : q%2097152=1) (hi : primePrefix P B ∈ I)
    (hk : ∀ n, keep (B*2^(n+1)) (primePrefix P (B*2^(n+1))) = true) (n : ℕ) :
    primePrefix P (B*2^n) ∈ states B I keep n := by
  induction n with
  | zero => simpa [states] using hi
  | succ n ih =>
    refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨_,ih,?_⟩,hk n⟩
    have hB : B ≤ B*2^n := Nat.le_mul_of_pos_right _ (by positivity)
    have hs' : OzanWindow.seeds ⊆ primePrefix P (B*2^n) := by
      intro r hr; obtain ⟨hP,hle⟩ := mem_filter.mp (hs hr)
      exact mem_filter.mpr ⟨hP,hle.trans hB⟩
    apply mem_image.mpr
    refine ⟨_,true_window hp hd hs' hq hqs hq3 hq2,?_⟩
    change primePrefix P (B*2^n) ∪ window P (B*2^n) = primePrefix P (B*2^(n+1))
    ext t
    have he : B*2^(n+1) = 2*(B*2^n) := by ring
    clear * - he
    by_cases ht : t∈P <;> simp [primePrefix,window,ht,he] <;> omega
end OzanSearch

namespace OzanSearch
open Finset OzanSibling

def keepWindow (B : ℕ) (T : Finset ℕ) : Bool :=
  decide (2188*(∏ p∈T,(p+1)) < 4374*∏ p∈T,p ∧
    (4374*(2:ℚ)^256)/(2188*(2^256+1)) ≤ (∏ p∈T,gain p)*ceilingFactor B T)

theorem keep_true {P : Finset ℕ} {a q B : ℕ}
    (hp : ∀ p∈P, p.Prime ∧ 3<p)
    (hd : (∏ p∈P,(p+1)) ∣ 2^a*3^7*∏ p∈P.erase 547,p)
    (hs : OzanWindow.seeds ⊆ primePrefix P B)
    (hq : q∈P) (hqs : q∉OzanWindow.seeds) (hq3 : q%3=2) (hb : 8≤B)
    (hi : 2188*(∏ p∈P,(p+1)) < 4374*∏ p∈P,p)
    (hf : 2^256*4374*(∏ p∈P,p) ≤ (2^256+1)*2188*(∏ p∈P,(p+1))) :
    keepWindow B (primePrefix P B) = true := by
  have sub : primePrefix P B ⊆ P := filter_subset _ _
  apply decide_eq_true
  refine ⟨strict_prefix sub hi,?_⟩
  have lg : (4374*(2:ℚ)^256)/(2188*(2^256+1)) ≤ ∏ p∈P,gain p := by
    simp only [gain,prod_div_distrib]
    have hn : 0 < ∏ p∈P,(p:ℚ) := prod_pos fun p h => by exact_mod_cast (hp p h).1.pos
    apply (div_le_div_iff₀ (by norm_num) hn).mpr
    have hc := (Nat.cast_le (α:=ℚ)).mpr hf
    push_cast at hc
    norm_num at hc ⊢
    linarith only [hc]
  apply lg.trans
  rw [← prod_sdiff (f:=gain) sub,mul_comm]
  exact mul_le_mul_of_nonneg_left (exterior_bound hp hd hs hq hqs hq3 hb)
    (prod_nonneg fun p h => by unfold gain; positivity)

end OzanSearch

namespace OzanSearch
open Finset OzanSibling
theorem enough_threes {P T X : Finset ℕ} {a : ℕ} (hp : ∀ p∈P,p.Prime ∧ 3<p)
    (hd : (∏ p∈P,(p+1)) ∣ 2^a*3^7*∏ p∈P.erase 547,p)
    (hT : T⊆P) (hX : X⊆P \ T) : X.sum threes ≤ spare T := by
  have hc := OzanCapacity.capacity hp hd 3 (by decide)
  have hn : 3∉P.erase 547 := fun h => (Nat.lt_irrefl 3) (hp _ (mem_of_mem_erase h)).2
  change P.sum threes ≤ _ at hc
  simp [hn] at hc
  have h := sum_sdiff (f:=threes) hT
  change (P \ T).sum threes + T.sum threes = P.sum threes at h
  have hle := sum_le_sum_of_subset_of_nonneg (f:=threes) hX (by simp)
  change X.sum threes ≤ (P \ T).sum threes at hle
  unfold spare; omega

def generalKeep (B : ℕ) (T : Finset ℕ) : Bool :=
  decide ((0<spare T ∨ ∃ t∈T, t%2097152=1 ∧ t%3=2) ∧
    2188*(∏ p∈T,(p+1)) < 4374*∏ p∈T,p ∧
    (4374*(2:ℚ)^256)/(2188*(2^256+1)) ≤ (∏ p∈T,gain p)*generalFactor B T)
theorem general_keep_true {P : Finset ℕ} {a q B : ℕ}
    (hp : ∀ p∈P, p.Prime ∧ 3<p)
    (hd : (∏ p∈P,(p+1)) ∣ 2^a*3^7*∏ p∈P.erase 547,p)
    (hq : q∈P) (hq2 : q%2097152=1) (hq3 : q%3=2) (hb : 8≤B)
    (hi : 2188*(∏ p∈P,(p+1)) < 4374*∏ p∈P,p)
    (hf : 2^256*4374*(∏ p∈P,p) ≤ (2^256+1)*2188*(∏ p∈P,(p+1))) :
    generalKeep B (primePrefix P B) = true := by
  have sub : primePrefix P B ⊆ P := filter_subset _ _
  apply decide_eq_true
  refine ⟨?_,strict_prefix sub hi,?_⟩
  · by_cases H : q∈primePrefix P B
    · exact Or.inr ⟨q,H,hq2,hq3⟩
    · have hX : ({q}:Finset ℕ) ⊆ P \ primePrefix P B :=
        singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hq,H⟩)
      have e := enough_threes hp hd sub hX
      rw [sum_singleton] at e
      exact Or.inl ((Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero q)
        (by clear * - hq3; omega : 3∣q+1)).trans_le e)
  have lg : (4374*(2:ℚ)^256)/(2188*(2^256+1)) ≤ ∏ p∈P,gain p := by
    simp only [gain,prod_div_distrib]
    have hn : 0 < ∏ p∈P,(p:ℚ) := prod_pos fun p h => by exact_mod_cast (hp p h).1.pos
    apply (div_le_div_iff₀ (by norm_num) hn).mpr
    have hc := (Nat.cast_le (α:=ℚ)).mpr hf
    push_cast at hc
    norm_num at hc ⊢
    linarith only [hc]
  apply lg.trans
  rw [← prod_sdiff (f:=gain) sub,mul_comm]
  exact mul_le_mul_of_nonneg_left (all_prefix_bound hp hd hb)
    (prod_nonneg fun p h => by unfold gain; positivity)

end OzanSearch

namespace OzanSearch
def valThree (n : ℕ) : ℕ :=
  if h : 0<n ∧ n%3=0 then valThree (n/3)+1 else 0
termination_by n
decreasing_by exact Nat.div_lt_self h.1 (by decide)

theorem valThree_eq (n : ℕ) : valThree n = n.factorization 3 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [valThree]
    split
    next h =>
      have hd := Nat.dvd_of_mod_eq_zero h.2
      have e := Nat.div_mul_cancel hd
      have qpos : 0<n/3 := Nat.div_pos (Nat.le_of_dvd h.1 hd) (by decide)
      rw [ih _ (Nat.div_lt_self h.1 (by decide))]
      conv_rhs => rw [← e,Nat.factorization_mul qpos.ne' (by decide)]
      simp [Nat.prime_three.factorization_self]
    next h =>
      by_cases hn : n=0
      · simp [hn]
      · exact (Nat.factorization_eq_zero_of_not_dvd (fun d => h ⟨Nat.pos_of_ne_zero hn,Nat.mod_eq_zero_of_dvd d⟩)).symm

def fastSpare (T : Finset ℕ) := 7-T.sum (fun t => valThree (t+1))
theorem fastSpare_eq (T : Finset ℕ) : fastSpare T = spare T := by unfold fastSpare spare; simp_rw [valThree_eq]; rfl
end OzanSearch

namespace OzanSearch
open Finset OzanSibling

def runKeep (B : ℕ) (T : Finset ℕ) : Bool :=
  let s := ∏ t∈T,(t+1)
  let n := ∏ t∈T,t
  let v := T.sum (fun t => valThree (t+1))
  let c := (pool T).card+(7-v)
  let m := 2^((B+1).log2+1)
  decide (v≤7 ∧ (v<7 ∨ ∃ t∈T,t%2097152=1 ∧ t%3=2) ∧ 2188*s<4374*n ∧
    4374*2^256*n*(B-1)^c*(m-8) ≤ 2188*(2^256+1)*s*(B+1)^c*m)

theorem clear_bound {s n b d m : ℚ} {c : ℕ} (hn : 0<n) (hd : 0<d) (hm : 8<m)
    (h : (4374*(2:ℚ)^256)/(2188*(2^256+1)) ≤ (s/n)*((b/d)^c*(1/(1-8/m)))) :
    4374*2^256*n*d^c*(m-8) ≤ 2188*(2^256+1)*s*b^c*m := by
  have hM : 0<m := by linarith
  have hsub : 0<m-8 := by linarith
  have e : 1/(1-8/m)=m/(m-8) := by field_simp
  rw [e,div_pow] at h
  have hd' : 0<d^c := pow_pos hd _
  rw [div_mul_div_comm,div_mul_div_comm] at h
  have hh := (div_le_div_iff₀ (by norm_num) (mul_pos hn (mul_pos hd' hsub))).mp h
  simpa only [mul_comm,mul_assoc,mul_left_comm] using hh

theorem runKeep_true {P : Finset ℕ} {a q B : ℕ}
    (hp : ∀ p∈P,p.Prime ∧ 3<p) (hd : (∏ p∈P,(p+1)) ∣ 2^a*3^7*∏ p∈P.erase 547,p)
    (hq : q∈P) (hq2 : q%2097152=1) (hq3 : q%3=2) (hb : 8≤B)
    (hi : 2188*(∏ p∈P,(p+1)) < 4374*∏ p∈P,p)
    (hf : 2^256*4374*(∏ p∈P,p) ≤ (2^256+1)*2188*(∏ p∈P,(p+1))) :
    runKeep B (primePrefix P B) = true := by
  let T := primePrefix P B
  have h := general_keep_true hp hd hq hq2 hq3 hb hi hf
  simp only [generalKeep,decide_eq_true_eq] at h
  obtain ⟨hr,hlt,hbnd⟩ := h
  have sub : T ⊆ P := filter_subset _ _
  have ht := enough_threes (T:=∅) (X:=T) hp hd (empty_subset _) (by simpa using sub)
  have hv : T.sum (fun t => valThree (t+1)) = T.sum threes := by simp_rw [valThree_eq]; rfl
  have hv7 : T.sum threes ≤ 7 := by simpa [spare] using ht
  unfold runKeep
  apply decide_eq_true
  change T.sum _ ≤ _ ∧ _
  rw [hv]
  refine ⟨hv7,hr.imp_left (fun h => Nat.lt_of_sub_pos (show 0<7-T.sum threes from h)),hlt,?_⟩
  let c := (pool T).card+spare T
  let m : ℕ := 2^((B+1).log2+1)
  have hm : 8<m := lt_trans (by omega : 8<B+1) Nat.lt_log2_self
  have hn : 0<∏ t∈T,(t:ℚ) := prod_pos fun t ht => by exact_mod_cast (hp _ (sub ht)).1.pos
  have hd' : 0<(B:ℚ)-1 := sub_pos.mpr (by exact_mod_cast (by omega : (1:ℕ)<B))
  simp only [gain,prod_div_distrib,generalFactor,G] at hbnd
  have key := clear_bound (c:=c) hn hd' (by exact_mod_cast hm : (8:ℚ)<(m:ℚ)) (by simpa [m,c,T] using hbnd)
  change 4374*2^256*(∏ t∈T,t)*(B-1)^c*(m-8) ≤ 2188*(2^256+1)*(∏ t∈T,(t+1))*(B+1)^c*m
  apply (Nat.cast_le (α:=ℚ)).mp
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_sub (by omega : 1≤B),
    Nat.cast_sub hm.le,Nat.cast_prod,Nat.cast_ofNat,Nat.cast_one]
  exact key
end OzanSearch


namespace OzanExceptional
open Finset



theorem all_shift_factors {P : Finset ℕ} {a B t : ℕ} (hp : ∀ p ∈ P, p.Prime ∧ 3<p)
    (hd : (∏ p ∈ P,(p+1)) ∣ 2^a*3^7*∏ p ∈ P.erase 547,p)
    (ht : t∈P) (hlo : B<t) (hhi : t≤2*B) :
    (t+1 = 2^(t+1).factorization 2 * 3^(t+1).factorization 3 * ∏ r ∈ donors t,r) ∧
    (∀ r ∈ donors t, r∈P.erase 547 ∧ r≤B ∧
      ∀ s ∈ P, s≤B → ¬r∣s+1) := by
  have htwo : 2 ∣ t+1 := by
    have hodd := (hp t ht).1.odd_of_ne_two (by have := (hp t ht).2; omega)
    obtain ⟨j,hj⟩ := hodd
    omega
  have fact {r} (hr : r∈donors t) : r∈P.erase 547 ∧ (t+1).factorization r=1 := by
    obtain ⟨h3,hodd⟩ := mem_erase.mp hr
    obtain ⟨hn,hm⟩ := mem_erase.mp hodd
    obtain ⟨hprime, hdiv, _⟩ := Nat.mem_primeFactors.mp hm
    have hpos := hprime.factorization_pos_of_dvd (Nat.succ_ne_zero t) hdiv
    change 0 < (t+1).factorization r at hpos
    have hc := OzanCapacity.capacity hp hd r hn
    have he := single_le_sum (f:=fun w : ℕ => (w+1).factorization r)
      (fun w (_ : w∈P) => Nat.zero_le _) ht
    simp only [if_neg h3,zero_add] at hc
    split at hc <;> rename_i h <;> first | exact ⟨h,by omega⟩ | omega
  constructor
  · have h2mem := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, htwo, Nat.succ_ne_zero t⟩
    have e := Nat.prod_factorization_pow_eq_self (Nat.succ_ne_zero t)
    change (∏ p ∈ (t+1).primeFactors, p^(t+1).factorization p) = t+1 at e
    rw [← mul_prod_erase _ _ h2mem] at e
    have strip : (∏ r∈donors t,r^(t+1).factorization r) = ∏ r∈donors t,r :=
      prod_congr rfl (fun r h => by rw [(fact h).2,pow_one])
    by_cases h3mem : 3∈(t+1).primeFactors.erase 2
    · rw [← mul_prod_erase _ _ h3mem] at e
      change _ * (_ * (∏ r∈donors t,r^(t+1).factorization r))=t+1 at e
      rw [strip,← mul_assoc] at e
      exact e.symm
    · have hn : ¬3∣t+1 := fun h => h3mem (mem_erase.mpr ⟨by decide,
          Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h,Nat.succ_ne_zero t⟩⟩)
      have eqD : donors t = (t+1).primeFactors.erase 2 := erase_eq_of_notMem h3mem
      rw [← eqD,strip] at e
      simpa [Nat.factorization_eq_zero_of_not_dvd hn] using e.symm
  · intro r hr
    obtain ⟨h3,hodd⟩ := mem_erase.mp hr
    obtain ⟨hn,hm⟩ := mem_erase.mp hodd
    obtain ⟨hprime,hdiv,_⟩ := Nat.mem_primeFactors.mp hm
    have hcop := Nat.coprime_two_left.mpr (hprime.odd_of_ne_two hn)
    have hl := Nat.le_of_dvd (Nat.succ_pos t) (hcop.mul_dvd_of_dvd_of_dvd htwo hdiv)
    refine ⟨(fact hr).1,by omega,?_⟩
    intro s hs hsB hds
    have he := OzanCapacity.unshared hp hd hprime hn h3 ht hs hdiv hds
    omega

end OzanExceptional

namespace OzanSearch
open Finset

theorem unique_power {B d k : ℕ} (hd : 0<d)
    (lo : B<2^k*d-1) (hi : 2^k*d-1≤2*B) :
    k=((2*B+1)/d).log2 := by
  have h1 : 2^k≤(2*B+1)/d := (Nat.le_div_iff_mul_le hd).mpr (by omega)
  have h2 : (2*B+1)/d<2^(k+1) := by
    apply (Nat.div_lt_iff_lt_mul hd).mpr
    rw [pow_succ,mul_right_comm]
    omega
  have hn : (2*B+1)/d≠0 := Nat.ne_of_gt (lt_of_lt_of_le (by positivity : 0<2^k) h1)
  exact Nat.le_antisymm ((Nat.le_log2 hn).mpr h1)
    (Nat.le_of_lt_succ ((Nat.log2_lt hn).mpr h2))

def screened (B : ℕ) (U : Finset ℕ) (w : ℕ → ℕ) : Finset ℕ :=
  U.powerset.biUnion fun D =>
    let d := ∏ r∈D,r
    let k := ((2*B+1)/d).log2
    if 0<d ∧ d≤2*B+1 then
      ({2^k*d-1,6*d-1} : Finset ℕ).filter (fun t =>
        B<t ∧ t≤2*B ∧ (t%3=1 ∨ (t%3=2 ∧ t%2097152=1)) ∧
        ¬(1<w t ∧ w t<t ∧ t%w t=0))
    else ∅

theorem within_screen (B : ℕ) (U : Finset ℕ) (w : ℕ → ℕ) :
    candidates B U ⊆ screened B U w := by
  intro t ht
  obtain ⟨hm,lo,hi,hp,mod⟩ := mem_filter.mp ht
  obtain ⟨D,hD,hh⟩ := mem_biUnion.mp hm
  apply mem_biUnion.mpr; refine ⟨D,hD,?_⟩
  let d := ∏ r∈D,r
  have valid : 0<d ∧ d≤2*B+1 := by
    rcases mem_insert.mp hh with h|h
    · change t=6*d-1 at h; omega
    · obtain ⟨k,_,e⟩ := mem_image.mp h
      change 2^k*d-1=t at e
      have := Nat.le_mul_of_pos_left d (by positivity : 0<2^k)
      constructor
      · by_contra! hn
        have hz : d=0 := by omega
        simp [hz] at e
        omega
      · omega
  rw [if_pos valid]
  apply mem_filter.mpr
  constructor
  · rcases mem_insert.mp hh with h|h
    · exact mem_insert.mpr (.inr (mem_singleton.mpr h))
    · obtain ⟨k,_,e⟩ := mem_image.mp h
      change 2^k*d-1=t at e
      have hk := unique_power valid.1 (e.symm ▸ lo) (e.symm ▸ hi)
      exact mem_insert.mpr (.inl (by rw [← hk]; exact e.symm))
  · refine ⟨lo,hi,mod,?_⟩
    rintro ⟨ha,hb,hc⟩
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hc) with he|he <;> omega
end OzanSearch

namespace OzanSearch
open Finset

def trialWindow (B j : ℕ) (U : Finset ℕ) (w : ℕ → ℕ) : Finset ℕ :=
  U.powerset.biUnion fun D => (range (j+1)).biUnion fun i =>
    let n := 3^i*(∏ r∈D,r)
    let k := ((2*B+1)/n).log2
    let t := 2^k*n-1
    if B<t ∧ t≤2*B ∧ ¬(1<w t ∧ w t<t ∧ t%w t=0) then {t} else ∅

theorem covers_window {P : Finset ℕ} {a B : ℕ} (hp : ∀ p∈P,p.Prime ∧ 3<p)
    (hd : (∏ p∈P,(p+1)) ∣ 2^a*3^7*∏ p∈P.erase 547,p) (w : ℕ → ℕ) :
    window P B ⊆ trialWindow B (spare (primePrefix P B)) (pool (primePrefix P B)) w := by
  let T := primePrefix P B
  intro t ht
  obtain ⟨hP,lo,hi⟩ := mem_filter.mp ht
  obtain ⟨he,ha⟩ := OzanExceptional.all_shift_factors hp hd hP lo hi
  let D := OzanExceptional.donors t
  have hD : D ⊆ pool T := by
    intro r hr; obtain ⟨hrP,hB,free⟩ := ha r hr
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨ne_of_mem_erase hrP,
      mem_filter.mpr ⟨mem_of_mem_erase hrP,hB⟩⟩,fun s h => free s (mem_filter.mp h).1 (mem_filter.mp h).2⟩
  have sub : ({t}:Finset ℕ) ⊆ P \ T := singleton_subset_iff.mpr
    (mem_sdiff.mpr ⟨hP,fun h => (Nat.not_le_of_gt lo) (mem_filter.mp h).2⟩)
  have hbudget := enough_threes hp hd (filter_subset _ _) sub
  rw [sum_singleton] at hbudget
  let j := threes t
  let v := 3^j*(∏ r∈D,r)
  let k := (t+1).factorization 2
  have eqn : t+1=2^k*v := he.trans (mul_assoc ..)
  have hv : 0<v := by
    by_contra! hn; have hz := Nat.eq_zero_of_le_zero hn
    rw [hz,mul_zero] at eqn; omega
  have eq' : 2^k*v-1=t := by rw [← eqn]; simp
  have hk := unique_power hv (eq'.symm ▸ lo) (eq'.symm ▸ hi)
  apply mem_biUnion.mpr; refine ⟨D,mem_powerset.mpr hD,mem_biUnion.mpr ⟨j,mem_range.mpr (Nat.lt_succ_of_le hbudget),?_⟩⟩
  change t∈(if B<2^(((2*B+1)/v).log2)*v-1 ∧ _ then {_} else ∅)
  rw [← hk,eq']
  have good : ¬(1<w t ∧ w t<t ∧ t%w t=0) := by
    rintro ⟨h1,h2,h3⟩; rcases (Nat.dvd_prime (hp t hP).1).mp (Nat.dvd_of_mod_eq_zero h3) with e|e <;> omega
  simp [lo,hi,good]

def windowLabel (U : Finset ℕ) (t : ℕ) := U.filter (fun r => (t+1)%r=0)
theorem covers_selection {P : Finset ℕ} {a B : ℕ} (hp : ∀ p∈P,p.Prime ∧ 3<p)
    (hd : (∏ p∈P,(p+1)) ∣ 2^a*3^7*∏ p∈P.erase 547,p) (w : ℕ → ℕ) :
    let T := primePrefix P B
    let U := pool T
    window P B ∈ search (windowLabel U) ((trialWindow B (spare T) U w).sort (· ≤ ·)) U := by
  dsimp only
  apply (search_exact _ _ (sort_nodup _ _) _ _).mpr
  rw [sort_toFinset]
  refine ⟨covers_window hp hd w,fun _ _ => filter_subset _ _,?_⟩
  intro t ht s hs hn
  apply disjoint_left.mpr
  intro r hr hr'
  have hU := (mem_filter.mp hr).1
  have hP := (mem_filter.mp (mem_of_mem_erase (mem_filter.mp hU).1)).1
  have hh := hp r hP
  exact hn (OzanCapacity.unshared hp hd hh.1 (by omega) (by omega)
    (mem_filter.mp ht).1 (mem_filter.mp hs).1
    (Nat.dvd_of_mod_eq_zero (mem_filter.mp hr).2) (Nat.dvd_of_mod_eq_zero (mem_filter.mp hr').2))
end OzanSearch

namespace OzanSearch
open Finset
def runStep (w : ℕ → ℕ) (B : ℕ) (T : Finset ℕ) : Finset (Finset ℕ) :=
  let U := pool T
  let opts := trialWindow B (fastSpare T) U w
  ((search (windowLabel U) (opts.sort (·≤·)) U).image (T ∪ ·)).filter (runKeep (2*B) ·)

theorem runStep_true {P : Finset ℕ} {a q B : ℕ}
    (hp : ∀ p∈P,p.Prime ∧ 3<p) (hd : (∏ p∈P,(p+1)) ∣ 2^a*3^7*∏ p∈P.erase 547,p)
    (hq : q∈P) (hq2 : q%2097152=1) (hq3 : q%3=2) (hb : 8≤B)
    (hi : 2188*(∏ p∈P,(p+1)) < 4374*∏ p∈P,p)
    (hf : 2^256*4374*(∏ p∈P,p) ≤ (2^256+1)*2188*(∏ p∈P,(p+1))) (w : ℕ → ℕ) :
    primePrefix P (2*B) ∈ runStep w B (primePrefix P B) := by
  unfold runStep
  rw [fastSpare_eq]
  apply mem_filter.mpr
  refine ⟨mem_image.mpr ⟨window P B,covers_selection hp hd w,?_⟩,runKeep_true hp hd hq hq2 hq3 (by omega) hi hf⟩
  ext t
  change t ∈ primePrefix P B ∪ window P B ↔ t ∈ primePrefix P (2*B)
  clear * - t B P
  by_cases ht : t∈P <;> simp [primePrefix,window,ht] <;> omega
end OzanSearch

namespace OzanSearch
open Finset
def feasible (B : ℕ) (T : Finset ℕ) : Prop :=
  ∃ (P : Finset ℕ) (a q : ℕ), (∀ p∈P,p.Prime ∧ 3<p) ∧
    ((∏ p∈P,(p+1)) ∣ 2^a*3^7*∏ p∈P.erase 547,p) ∧
    q∈P ∧ q%2097152=1 ∧ q%3=2 ∧
    2188*(∏ p∈P,(p+1)) < 4374*∏ p∈P,p ∧
    2^256*4374*(∏ p∈P,p) ≤ (2^256+1)*2188*(∏ p∈P,(p+1)) ∧ primePrefix P B=T
theorem backStep (w : ℕ → ℕ) {B : ℕ} {T : Finset ℕ} (hb : 8≤B)
    (hd : ∀ S∈runStep w B T, ¬feasible (2*B) S) : ¬feasible B T := by
  rintro ⟨P,a,q,hp,hdiv,hq,h2,h3,hi,hf,rfl⟩
  exact hd _ (runStep_true hp hdiv hq h2 h3 hb hi hf w) ⟨P,a,q,hp,hdiv,hq,h2,h3,hi,hf,rfl⟩
end OzanSearch

namespace OzanSearch
open Finset
def coreFixed : Finset ℕ := {5,7,13,17,19,23,137,547}
def fiveSeeds : Finset ℕ := {5,17,23,137}
theorem fixed_spend : fiveSeeds.sum threes = 5 := by
  have val {n k : ℕ} (hn : n≠0) (ha : 3^k∣n) (hb : ¬3^(k+1)∣n) : n.factorization 3 = k := by
    rw [Nat.prime_three.pow_dvd_iff_le_factorization hn] at ha hb; omega
  norm_num [fiveSeeds,threes,sum_insert,
    val (n:=6) (k:=1) (by decide) (by decide) (by decide),
    val (n:=18) (k:=2) (by decide) (by decide) (by decide),
    val (n:=24) (k:=1) (by decide) (by decide) (by decide),
    val (n:=138) (k:=1) (by decide) (by decide) (by decide)]

set_option maxHeartbeats 900000 in
theorem small_no_nine {P : Finset ℕ} {a q t : ℕ} (hp : ∀ p∈P,p.Prime ∧ 3<p)
    (hd : (∏ p∈P,(p+1)) ∣ 2^a*3^7*∏ p∈P.erase 547,p)
    (hF : coreFixed⊆P) (hq : q∈P) (hq3 : q%3=2) (hq2 : q%2097152=1)
    (ht : t∈P) (hle : t≤547) (hout : t∉coreFixed) : ¬9∣t+1 := by
  intro hn
  have gt := (hp q hq).2
  have big : 547<q := by clear * - gt hq2; omega
  have hqS : q∉fiveSeeds := by clear * - big; simp [fiveSeeds]; omega
  have hs : fiveSeeds⊆coreFixed := by decide
  have hts : t∉insert q fiveSeeds := by
    intro h; rcases mem_insert.mp h with e|h
    · clear * - e big hle; omega
    · exact hout (hs h)
  have sub := insert_subset ht (insert_subset hq (hs.trans hF))
  have total := sum_le_sum_of_subset_of_nonneg (f:=threes) sub (by simp)
  rw [sum_insert hts,sum_insert hqS,fixed_spend] at total
  have cap := OzanCapacity.capacity hp hd 3 (by decide)
  have h3 : 3∉P.erase 547 := fun h => (Nat.lt_irrefl 3) (hp _ (mem_of_mem_erase h)).2
  change P.sum threes ≤ _ at cap
  simp [h3] at cap
  have qdvd : 3∣q+1 := by clear * - hq3; omega
  have tq : 1≤threes q := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero q) qdvd
  have tt : 2≤threes t := (Nat.prime_three.pow_dvd_iff_le_factorization (Nat.succ_ne_zero t)).mp hn
  change threes t + (threes q + 5) ≤ P.sum threes at total
  omega
end OzanSearch

namespace OzanSearch
open Finset
def possible547 : Finset ℕ := {5,7,13,17,19,23,137,547,31,37,47,61,67,73,101,103,113,127,151,191,227,271,281,311,383,401,443,487,541}
def usedDonor : Finset ℕ := {5,7,23,137}
def checks547 : Finset ℕ := {5,7,11,23,29,41,43,53,59,71,79,83,97,131,139,157,199,211,229}
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem screen547 : ∀ t∈range 548, t.Prime → 3<t → t∉possible547 → t≠11 → t≠337 →
    ¬9∣t+1 → ∃ r∈checks547, r.Prime ∧ 3<r ∧ r<t ∧ r∣t+1 ∧ (r∈usedDonor ∨ r∉possible547) := by
  decide +kernel
end OzanSearch

namespace OzanSearch
open Finset
theorem small_complete {P : Finset ℕ} {a q : ℕ} (hp : ∀ p∈P,p.Prime ∧ 3<p)
    (hd : (∏ p∈P,(p+1)) ∣ 2^a*3^7*∏ p∈P.erase 547,p)
    (hF : coreFixed⊆P) (hq : q∈P) (hq3 : q%3=2) (hq2 : q%2097152=1)
    (h11 : 11∉P) : primePrefix P 547 ⊆ possible547 := by
  have fixedOK : coreFixed⊆possible547 := by decide +kernel
  have spent : ∀ r∈usedDonor, ∃ s∈coreFixed, r∣s+1 := by decide +kernel
  have recu (t : ℕ) : t∈P → t≤547 → t∈possible547 := by
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro ht hle
      by_contra hout
      have hnF : t∉coreFixed := fun h => hout (fixedOK h)
      have h337 : t≠337 := by
        rintro rfl
        have hc := OzanCapacity.capacity hp hd 13 (by decide)
        have sl := single_le_sum (f:=fun s : ℕ => (s+1).factorization 13)
          (fun s (_ : s∈P) => Nat.zero_le _) ht
        have two : 2≤(337+1 : ℕ).factorization 13 :=
          ((by decide : Nat.Prime 13).pow_dvd_iff_le_factorization (by decide : 337+1≠0)).mp (by decide)
        rw [if_neg (by decide : 13≠3),zero_add] at hc
        split at hc <;> omega
      obtain ⟨r,_,hr,hrgt,hrt,hdv,hbad⟩ := screen547 t (mem_range.mpr (by omega))
        (hp t ht).1 (hp t ht).2 hout (fun e => h11 (e ▸ ht)) h337
        (small_no_nine hp hd hF hq hq3 hq2 ht hle hnF)
      have hn2 : r≠2 := by omega
      have hn3 : r≠3 := by omega
      rcases hbad with used|excluded
      · obtain ⟨s,hs,hrdiv⟩ := spent r used
        exact hnF (OzanCapacity.unshared hp hd hr hn2 hn3 ht (hF hs) hdv hrdiv ▸ hs)
      · have hc := OzanCapacity.capacity hp hd r hn2
        have pos := hr.factorization_pos_of_dvd (by omega : t+1≠0) hdv
        have sl := single_le_sum (f:=fun s : ℕ => (s+1).factorization r)
          (fun s (_ : s∈P) => Nat.zero_le _) ht
        have he : r∈P.erase 547 := by
          by_contra hn; simp only [if_neg hn3,if_neg hn,zero_add] at hc; omega
        exact excluded (ih r hrt (mem_of_mem_erase he) (by omega))
  intro t ht; exact recu t (mem_filter.mp ht).1 (mem_filter.mp ht).2
end OzanSearch

namespace OzanSearch
open Finset
def options547 : List ℕ := [31,37,47,61,67,73,101,103,113,127,151,191,227,271,281,311,383,401,443,487,541]
def smallDonors (t : ℕ) := possible547.filter (fun r => (t+1)%r=0)
def mayInsert (A : Finset ℕ) (L : List ℕ) (t : ℕ) : Bool :=
  decide (0<fastSpare (insert t A) ∧ ∀ r∈smallDonors t,
    r∈A∪L.toFinset ∧ ∀ s∈A, ¬r∣s+1)
theorem allowed_true {P A : Finset ℕ} {L : List ℕ} {a t q : ℕ}
    (hp : ∀ p∈P,p.Prime ∧ 3<p) (hd : (∏ p∈P,(p+1)) ∣ 2^a*3^7*∏ p∈P.erase 547,p)
    (hq : q∈P) (h2 : q%2097152=1) (h3 : q%3=2)
    (hA : A ⊆ primePrefix P 547) (hT : primePrefix P 547 ⊆ A ∪ (t::L).toFinset)
    (ht : t∈primePrefix P 547) (hne : t∉A) : mayInsert A L t = true := by
  obtain ⟨htP,hle⟩ := mem_filter.mp ht
  have hts := (hp t htP).2
  have sub := insert_subset ht hA
  have ps : primePrefix P 547 ⊆ P := filter_subset _ _
  have qbig : 547<q := by have g := (hp q hq).2; clear * - h2 g; omega
  have hqn : q∉insert t A := fun h => (Nat.not_le_of_gt qbig) (mem_filter.mp (sub h)).2
  have v := enough_threes (T:=insert t A) (X:={q}) hp hd (sub.trans ps)
    (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hq,hqn⟩))
  rw [sum_singleton] at v
  have pos : 0<threes q := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero q)
    (by clear * - h3; omega : 3∣q+1)
  apply decide_eq_true
  refine ⟨by rw [fastSpare_eq]; exact pos.trans_le v,?_⟩
  intro r hr
  obtain ⟨hr0,hm⟩ := mem_filter.mp hr
  have all : ∀ r∈possible547,r.Prime ∧ 3<r := by decide +kernel
  obtain ⟨hrp,hr3⟩ := all r hr0
  have d := Nat.dvd_of_mod_eq_zero hm
  have hdon : r∈OzanExceptional.donors t := mem_erase.mpr ⟨by omega,mem_erase.mpr
    ⟨by omega,Nat.mem_primeFactors.mpr ⟨hrp,d,Nat.succ_ne_zero t⟩⟩⟩
  obtain ⟨he,hrle,_⟩ := (OzanExceptional.all_shift_factors (B:=t-1) hp hd htP (by omega) (by omega)).2 r hdon
  have hrr := hT (mem_filter.mpr ⟨mem_of_mem_erase he,by omega⟩)
  refine ⟨?_,?_⟩
  · rw [List.toFinset_cons] at hrr
    rcases mem_union.mp hrr with h|h
    · exact mem_union_left _ h
    · exact mem_union_right _ ((mem_insert.mp h).resolve_left (by omega))
  · intro s hs hds
    exact hne ((OzanCapacity.unshared hp hd hrp (by omega) (by omega) htP (ps (hA hs)) d hds).symm ▸ hs)
end OzanSearch

namespace OzanSearch
open Finset
def visit547 (A : Finset ℕ) : List ℕ → Finset (Finset ℕ)
  | [] => if runKeep 547 A then {A} else ∅
  | t::L => visit547 A L ∪ (if mayInsert A L t then visit547 (insert t A) L else ∅)
theorem visit_complete {P : Finset ℕ} {a q : ℕ}
    (hp : ∀ p∈P,p.Prime ∧ 3<p) (hd : (∏ p∈P,(p+1)) ∣ 2^a*3^7*∏ p∈P.erase 547,p)
    (hq : q∈P) (h2 : q%2097152=1) (h3 : q%3=2)
    (hi : 2188*(∏ p∈P,(p+1)) < 4374*∏ p∈P,p)
    (hf : 2^256*4374*(∏ p∈P,p) ≤ (2^256+1)*2188*(∏ p∈P,(p+1)))
    (L : List ℕ) (A : Finset ℕ) (hA : A ⊆ primePrefix P 547)
    (hT : primePrefix P 547 ⊆ A ∪ L.toFinset) : primePrefix P 547 ∈ visit547 A L := by
  induction L generalizing A with
  | nil =>
    have e : A = primePrefix P 547 := Subset.antisymm hA (by simpa using hT)
    rw [e,visit547,if_pos (runKeep_true hp hd hq h2 h3 (by decide) hi hf)]
    exact mem_singleton_self _
  | cons t L ih =>
    rw [visit547,mem_union]
    by_cases h : t∈primePrefix P 547 ∧ t∉A
    · right
      rw [if_pos (allowed_true hp hd hq h2 h3 hA hT h.1 h.2)]
      apply ih _ (insert_subset h.1 hA)
      simpa [List.toFinset_cons,union_insert,insert_union] using hT
    · left
      apply ih _ hA
      intro r hr
      rcases mem_union.mp (hT hr) with h'|h'
      · exact mem_union_left _ h'
      · rw [List.toFinset_cons] at h'
        rcases mem_insert.mp h' with rfl|h'
        · exact mem_union_left _ (by by_contra hn; exact h ⟨hr,hn⟩)
        · exact mem_union_right _ h'
theorem initial_cover {P : Finset ℕ} {a q : ℕ}
    (hp : ∀ p∈P,p.Prime ∧ 3<p) (hd : (∏ p∈P,(p+1)) ∣ 2^a*3^7*∏ p∈P.erase 547,p)
    (hF : coreFixed⊆P) (h11 : 11∉P) (hq : q∈P) (h2 : q%2097152=1) (h3 : q%3=2)
    (hi : 2188*(∏ p∈P,(p+1)) < 4374*∏ p∈P,p)
    (hf : 2^256*4374*(∏ p∈P,p) ≤ (2^256+1)*2188*(∏ p∈P,(p+1))) :
    primePrefix P 547 ∈ visit547 coreFixed options547 := by
  apply visit_complete hp hd hq h2 h3 hi hf
  · have small : ∀ r∈coreFixed,r≤547 := by decide +kernel
    exact fun r hr => mem_filter.mpr ⟨hF hr,small r hr⟩
  · exact (small_complete hp hd hF hq h3 h2 h11).trans (by decide +kernel)
end OzanSearch

namespace OzanSearch.InitTable
open Finset
def I0 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,67,73,103,127,137,547}
def I1 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,67,73,103,137,487,547}
def I2 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,67,73,103,137,547}
def I3 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,67,73,127,137,487,547}
def I4 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,67,73,127,137,547}
def I5 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,67,73,137,487,547}
def I6 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,67,73,137,547}
def I7 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,67,103,127,137,487,547}
def I8 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,67,103,127,137,547}
def I9 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,67,103,137,487,547}
def I10 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,67,103,137,547}
def I11 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,67,127,137,487,547}
def I12 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,67,127,137,547}
def I13 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,73,103,127,137,271,487,541,547}
def I14 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,73,103,127,137,271,487,547}
def I15 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,73,103,127,137,271,541,547}
def I16 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,73,103,127,137,271,547}
def I17 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,73,103,127,137,487,547}
def I18 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,73,103,127,137,547}
def I19 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,73,103,137,271,487,541,547}
def I20 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,73,103,137,271,487,547}
def I21 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,73,103,137,271,541,547}
def I22 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,73,103,137,271,547}
def I23 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,73,103,137,487,547}
def I24 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,73,103,137,547}
def I25 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,73,127,137,271,487,541,547}
def I26 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,73,127,137,271,487,547}
def I27 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,73,127,137,271,541,547}
def I28 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,73,127,137,271,547}
def I29 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,73,127,137,487,547}
def I30 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,73,127,137,547}
def I31 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,73,137,271,487,541,547}
def I32 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,73,137,271,487,547}
def I33 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,73,137,271,541,547}
def I34 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,73,137,271,547}
def I35 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,103,127,137,271,487,541,547}
def I36 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,103,127,137,271,487,547}
def I37 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,103,127,137,271,541,547}
def I38 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,103,127,137,271,547}
def I39 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,103,127,137,487,547}
def I40 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,103,127,137,547}
def I41 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,103,137,271,487,541,547}
def I42 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,127,137,271,487,541,547}
def I43 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,127,137,271,487,547}
def I44 : Finset ℕ := {5,7,13,17,19,23,31,37,47,67,73,103,127,137,547}
def I45 : Finset ℕ := {5,7,13,17,19,23,31,37,47,67,73,103,137,547}
def I46 : Finset ℕ := {5,7,13,17,19,23,31,37,47,67,73,127,137,547}
def I47 : Finset ℕ := {5,7,13,17,19,23,31,37,47,67,103,127,137,547}
def I48 : Finset ℕ := {5,7,13,17,19,23,31,37,47,73,103,127,137,271,541,547}
def I49 : Finset ℕ := {5,7,13,17,19,23,31,37,47,73,103,127,137,271,547}
def I50 : Finset ℕ := {5,7,13,17,19,23,31,37,47,73,103,127,137,547}
def I51 : Finset ℕ := {5,7,13,17,19,23,31,37,61,67,73,103,127,137,191,487,547}
def I52 : Finset ℕ := {5,7,13,17,19,23,31,37,61,67,73,103,127,137,191,547}
def I53 : Finset ℕ := {5,7,13,17,19,23,31,37,61,67,73,103,127,137,383,487,547}
def I54 : Finset ℕ := {5,7,13,17,19,23,31,37,61,67,73,103,127,137,383,547}
def I55 : Finset ℕ := {5,7,13,17,19,23,31,37,61,67,73,103,127,137,401,487,547}
def I56 : Finset ℕ := {5,7,13,17,19,23,31,37,61,67,73,103,127,137,401,547}
def I57 : Finset ℕ := {5,7,13,17,19,23,31,37,61,67,73,103,127,137,487,547}
def I58 : Finset ℕ := {5,7,13,17,19,23,31,37,61,67,73,103,127,137,547}
def I59 : Finset ℕ := {5,7,13,17,19,23,31,37,61,67,73,103,137,191,487,547}
def I60 : Finset ℕ := {5,7,13,17,19,23,31,37,61,67,73,103,137,191,547}
def I61 : Finset ℕ := {5,7,13,17,19,23,31,37,61,67,73,103,137,383,487,547}
def I62 : Finset ℕ := {5,7,13,17,19,23,31,37,61,67,73,103,137,383,547}
def I63 : Finset ℕ := {5,7,13,17,19,23,31,37,61,67,73,103,137,401,487,547}
def I64 : Finset ℕ := {5,7,13,17,19,23,31,37,61,67,73,103,137,487,547}
def I65 : Finset ℕ := {5,7,13,17,19,23,31,37,61,67,73,127,137,191,487,547}
def I66 : Finset ℕ := {5,7,13,17,19,23,31,37,61,67,73,127,137,191,547}
def I67 : Finset ℕ := {5,7,13,17,19,23,31,37,61,67,73,127,137,311,487,547}
def I68 : Finset ℕ := {5,7,13,17,19,23,31,37,61,67,73,127,137,311,547}
def I69 : Finset ℕ := {5,7,13,17,19,23,31,37,61,67,73,127,137,383,487,547}
def I70 : Finset ℕ := {5,7,13,17,19,23,31,37,61,67,73,127,137,383,547}
def I71 : Finset ℕ := {5,7,13,17,19,23,31,37,61,67,73,127,137,401,487,547}
def I72 : Finset ℕ := {5,7,13,17,19,23,31,37,61,67,73,127,137,401,547}
def I73 : Finset ℕ := {5,7,13,17,19,23,31,37,61,67,73,127,137,487,547}
def I74 : Finset ℕ := {5,7,13,17,19,23,31,37,61,67,73,127,137,547}
def I75 : Finset ℕ := {5,7,13,17,19,23,31,37,61,67,103,127,137,191,487,547}
def I76 : Finset ℕ := {5,7,13,17,19,23,31,37,61,67,103,127,137,191,547}
def I77 : Finset ℕ := {5,7,13,17,19,23,31,37,61,67,103,127,137,383,487,547}
def I78 : Finset ℕ := {5,7,13,17,19,23,31,37,61,67,103,127,137,383,547}
def I79 : Finset ℕ := {5,7,13,17,19,23,31,37,61,73,101,103,127,137,487,547}
def I80 : Finset ℕ := {5,7,13,17,19,23,31,37,61,73,101,103,127,137,547}
def I81 : Finset ℕ := {5,7,13,17,19,23,31,37,61,73,103,127,137,191,271,487,541,547}
def I82 : Finset ℕ := {5,7,13,17,19,23,31,37,61,73,103,127,137,191,271,487,547}
def I83 : Finset ℕ := {5,7,13,17,19,23,31,37,61,73,103,127,137,191,271,541,547}
def I84 : Finset ℕ := {5,7,13,17,19,23,31,37,61,73,103,127,137,191,271,547}
def I85 : Finset ℕ := {5,7,13,17,19,23,31,37,61,73,103,127,137,191,487,547}
def I86 : Finset ℕ := {5,7,13,17,19,23,31,37,61,73,103,127,137,191,547}
def I87 : Finset ℕ := {5,7,13,17,19,23,31,37,61,73,103,127,137,271,383,487,541,547}
def I88 : Finset ℕ := {5,7,13,17,19,23,31,37,61,73,103,127,137,271,383,487,547}
def I89 : Finset ℕ := {5,7,13,17,19,23,31,37,61,73,103,127,137,271,383,541,547}
def I90 : Finset ℕ := {5,7,13,17,19,23,31,37,61,73,103,127,137,271,383,547}
def I91 : Finset ℕ := {5,7,13,17,19,23,31,37,61,73,103,127,137,271,487,541,547}
def I92 : Finset ℕ := {5,7,13,17,19,23,31,37,61,73,103,127,137,271,487,547}
def I93 : Finset ℕ := {5,7,13,17,19,23,31,37,61,73,103,127,137,271,541,547}
def I94 : Finset ℕ := {5,7,13,17,19,23,31,37,61,73,103,127,137,271,547}
def I95 : Finset ℕ := {5,7,13,17,19,23,31,37,61,73,103,127,137,383,487,547}
def I96 : Finset ℕ := {5,7,13,17,19,23,31,37,67,73,103,127,137,191,547}
def I97 : Finset ℕ := {5,7,13,17,19,23,31,47,61,67,103,127,137,151,487,547}
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem eqrootaaaaa : visit547 {5,7,13,17,19,23,137,547} [73, 101, 103, 113, 127, 151, 191, 227, 271, 281, 311, 383, 401, 443, 487, 541] = ∅ := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem eqrootaaaab : visit547 {67,5,7,13,17,19,23,137,547} [73, 101, 103, 113, 127, 151, 191, 227, 271, 281, 311, 383, 401, 443, 487, 541] = ∅ := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem eqrootaaaa : visit547 {5,7,13,17,19,23,137,547} [67, 73, 101, 103, 113, 127, 151, 191, 227, 271, 281, 311, 383, 401, 443, 487, 541] = ∅ := by
  rw [visit547,eqrootaaaaa,if_pos (by decide +kernel),eqrootaaaab]
  all_goals decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem eqrootaaa : visit547 {5,7,13,17,19,23,137,547} [61, 67, 73, 101, 103, 113, 127, 151, 191, 227, 271, 281, 311, 383, 401, 443, 487, 541] = ∅ := by
  rw [visit547,eqrootaaaa,if_neg (by decide +kernel)]
  all_goals decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem eqrootaabaa : visit547 {47,5,7,13,17,19,23,137,547} [73, 101, 103, 113, 127, 151, 191, 227, 271, 281, 311, 383, 401, 443, 487, 541] = ∅ := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem eqrootaabab : visit547 {67,47,5,7,13,17,19,23,137,547} [73, 101, 103, 113, 127, 151, 191, 227, 271, 281, 311, 383, 401, 443, 487, 541] = ∅ := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem eqrootaaba : visit547 {47,5,7,13,17,19,23,137,547} [67, 73, 101, 103, 113, 127, 151, 191, 227, 271, 281, 311, 383, 401, 443, 487, 541] = ∅ := by
  rw [visit547,eqrootaabaa,if_pos (by decide +kernel),eqrootaabab]
  all_goals decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem eqrootaab : visit547 {47,5,7,13,17,19,23,137,547} [61, 67, 73, 101, 103, 113, 127, 151, 191, 227, 271, 281, 311, 383, 401, 443, 487, 541] = ∅ := by
  rw [visit547,eqrootaaba,if_neg (by decide +kernel)]
  all_goals decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem eqrootaa : visit547 {5,7,13,17,19,23,137,547} [47, 61, 67, 73, 101, 103, 113, 127, 151, 191, 227, 271, 281, 311, 383, 401, 443, 487, 541] = ∅ := by
  rw [visit547,eqrootaaa,if_pos (by decide +kernel),eqrootaab]
  all_goals decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem eqrootabaaa : visit547 {37,5,7,13,17,19,23,137,547} [73, 101, 103, 113, 127, 151, 191, 227, 271, 281, 311, 383, 401, 443, 487, 541] = ∅ := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem eqrootabaab : visit547 {67,37,5,7,13,17,19,23,137,547} [73, 101, 103, 113, 127, 151, 191, 227, 271, 281, 311, 383, 401, 443, 487, 541] = ∅ := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem eqrootabaa : visit547 {37,5,7,13,17,19,23,137,547} [67, 73, 101, 103, 113, 127, 151, 191, 227, 271, 281, 311, 383, 401, 443, 487, 541] = ∅ := by
  rw [visit547,eqrootabaaa,if_pos (by decide +kernel),eqrootabaab]
  all_goals decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem eqrootaba : visit547 {37,5,7,13,17,19,23,137,547} [61, 67, 73, 101, 103, 113, 127, 151, 191, 227, 271, 281, 311, 383, 401, 443, 487, 541] = ∅ := by
  rw [visit547,eqrootabaa,if_neg (by decide +kernel)]
  all_goals decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem eqrootabbaa : visit547 {47,37,5,7,13,17,19,23,137,547} [73, 101, 103, 113, 127, 151, 191, 227, 271, 281, 311, 383, 401, 443, 487, 541] = ∅ := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem eqrootabbab : visit547 {67,47,37,5,7,13,17,19,23,137,547} [73, 101, 103, 113, 127, 151, 191, 227, 271, 281, 311, 383, 401, 443, 487, 541] = ∅ := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem eqrootabba : visit547 {47,37,5,7,13,17,19,23,137,547} [67, 73, 101, 103, 113, 127, 151, 191, 227, 271, 281, 311, 383, 401, 443, 487, 541] = ∅ := by
  rw [visit547,eqrootabbaa,if_pos (by decide +kernel),eqrootabbab]
  all_goals decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem eqrootabb : visit547 {47,37,5,7,13,17,19,23,137,547} [61, 67, 73, 101, 103, 113, 127, 151, 191, 227, 271, 281, 311, 383, 401, 443, 487, 541] = ∅ := by
  rw [visit547,eqrootabba,if_neg (by decide +kernel)]
  all_goals decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem eqrootab : visit547 {37,5,7,13,17,19,23,137,547} [47, 61, 67, 73, 101, 103, 113, 127, 151, 191, 227, 271, 281, 311, 383, 401, 443, 487, 541] = ∅ := by
  rw [visit547,eqrootaba,if_pos (by decide +kernel),eqrootabb]
  all_goals decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem eqroota : visit547 {5,7,13,17,19,23,137,547} [37, 47, 61, 67, 73, 101, 103, 113, 127, 151, 191, 227, 271, 281, 311, 383, 401, 443, 487, 541] = ∅ := by
  rw [visit547,eqrootaa,if_pos (by decide +kernel),eqrootab]
  all_goals decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem eqrootbaaaa : visit547 {31,5,7,13,17,19,23,137,547} [73, 101, 103, 113, 127, 151, 191, 227, 271, 281, 311, 383, 401, 443, 487, 541] = ∅ := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem eqrootbaaab : visit547 {67,31,5,7,13,17,19,23,137,547} [73, 101, 103, 113, 127, 151, 191, 227, 271, 281, 311, 383, 401, 443, 487, 541] = ∅ := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem eqrootbaaa : visit547 {31,5,7,13,17,19,23,137,547} [67, 73, 101, 103, 113, 127, 151, 191, 227, 271, 281, 311, 383, 401, 443, 487, 541] = ∅ := by
  rw [visit547,eqrootbaaaa,if_pos (by decide +kernel),eqrootbaaab]
  all_goals decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem eqrootbaaba : visit547 {61,31,5,7,13,17,19,23,137,547} [73, 101, 103, 113, 127, 151, 191, 227, 271, 281, 311, 383, 401, 443, 487, 541] = ∅ := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem eqrootbaabb : visit547 {67,61,31,5,7,13,17,19,23,137,547} [73, 101, 103, 113, 127, 151, 191, 227, 271, 281, 311, 383, 401, 443, 487, 541] = ∅ := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem eqrootbaab : visit547 {61,31,5,7,13,17,19,23,137,547} [67, 73, 101, 103, 113, 127, 151, 191, 227, 271, 281, 311, 383, 401, 443, 487, 541] = ∅ := by
  rw [visit547,eqrootbaaba,if_pos (by decide +kernel),eqrootbaabb]
  all_goals decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem eqrootbaa : visit547 {31,5,7,13,17,19,23,137,547} [61, 67, 73, 101, 103, 113, 127, 151, 191, 227, 271, 281, 311, 383, 401, 443, 487, 541] = ∅ := by
  rw [visit547,eqrootbaaa,if_pos (by decide +kernel),eqrootbaab]
  all_goals decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem eqrootbabaa : visit547 {47,31,5,7,13,17,19,23,137,547} [73, 101, 103, 113, 127, 151, 191, 227, 271, 281, 311, 383, 401, 443, 487, 541] = ∅ := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem eqrootbabab : visit547 {67,47,31,5,7,13,17,19,23,137,547} [73, 101, 103, 113, 127, 151, 191, 227, 271, 281, 311, 383, 401, 443, 487, 541] = ∅ := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem eqrootbaba : visit547 {47,31,5,7,13,17,19,23,137,547} [67, 73, 101, 103, 113, 127, 151, 191, 227, 271, 281, 311, 383, 401, 443, 487, 541] = ∅ := by
  rw [visit547,eqrootbabaa,if_pos (by decide +kernel),eqrootbabab]
  all_goals decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem eqrootbabba : visit547 {61,47,31,5,7,13,17,19,23,137,547} [73, 101, 103, 113, 127, 151, 191, 227, 271, 281, 311, 383, 401, 443, 487, 541] = ∅ := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem eqrootbabbb : visit547 {67,61,47,31,5,7,13,17,19,23,137,547} [73, 101, 103, 113, 127, 151, 191, 227, 271, 281, 311, 383, 401, 443, 487, 541] = {I97} := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem eqrootbabb : visit547 {61,47,31,5,7,13,17,19,23,137,547} [67, 73, 101, 103, 113, 127, 151, 191, 227, 271, 281, 311, 383, 401, 443, 487, 541] = {I97} := by
  rw [visit547,eqrootbabba,if_pos (by decide +kernel),eqrootbabbb]
  all_goals decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem eqrootbab : visit547 {47,31,5,7,13,17,19,23,137,547} [61, 67, 73, 101, 103, 113, 127, 151, 191, 227, 271, 281, 311, 383, 401, 443, 487, 541] = {I97} := by
  rw [visit547,eqrootbaba,if_pos (by decide +kernel),eqrootbabb]
  all_goals decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem eqrootba : visit547 {31,5,7,13,17,19,23,137,547} [47, 61, 67, 73, 101, 103, 113, 127, 151, 191, 227, 271, 281, 311, 383, 401, 443, 487, 541] = {I97} := by
  rw [visit547,eqrootbaa,if_pos (by decide +kernel),eqrootbab]
  all_goals decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem eqrootbbaaa : visit547 {37,31,5,7,13,17,19,23,137,547} [73, 101, 103, 113, 127, 151, 191, 227, 271, 281, 311, 383, 401, 443, 487, 541] = ∅ := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem eqrootbbaab : visit547 {67,37,31,5,7,13,17,19,23,137,547} [73, 101, 103, 113, 127, 151, 191, 227, 271, 281, 311, 383, 401, 443, 487, 541] = {I96} := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem eqrootbbaa : visit547 {37,31,5,7,13,17,19,23,137,547} [67, 73, 101, 103, 113, 127, 151, 191, 227, 271, 281, 311, 383, 401, 443, 487, 541] = {I96} := by
  rw [visit547,eqrootbbaaa,if_pos (by decide +kernel),eqrootbbaab]
  all_goals decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem eqrootbbaba : visit547 {61,37,31,5,7,13,17,19,23,137,547} [73, 101, 103, 113, 127, 151, 191, 227, 271, 281, 311, 383, 401, 443, 487, 541] = {I79,I80,I81,I82,I83,I84,I85,I86,I87,I88,I89,I90,I91,I92,I93,I94,I95} := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem eqrootbbabb : visit547 {67,61,37,31,5,7,13,17,19,23,137,547} [73, 101, 103, 113, 127, 151, 191, 227, 271, 281, 311, 383, 401, 443, 487, 541] = {I51,I52,I53,I54,I55,I56,I57,I58,I59,I60,I61,I62,I63,I64,I65,I66,I67,I68,I69,I70,I71,I72,I73,I74,I75,I76,I77,I78} := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem eqrootbbab : visit547 {61,37,31,5,7,13,17,19,23,137,547} [67, 73, 101, 103, 113, 127, 151, 191, 227, 271, 281, 311, 383, 401, 443, 487, 541] = {I51,I52,I53,I54,I55,I56,I57,I58,I59,I60,I61,I62,I63,I64,I65,I66,I67,I68,I69,I70,I71,I72,I73,I74,I75,I76,I77,I78,I79,I80,I81,I82,I83,I84,I85,I86,I87,I88,I89,I90,I91,I92,I93,I94,I95} := by
  rw [visit547,eqrootbbaba,if_pos (by decide +kernel),eqrootbbabb]
  all_goals decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem eqrootbba : visit547 {37,31,5,7,13,17,19,23,137,547} [61, 67, 73, 101, 103, 113, 127, 151, 191, 227, 271, 281, 311, 383, 401, 443, 487, 541] = {I51,I52,I53,I54,I55,I56,I57,I58,I59,I60,I61,I62,I63,I64,I65,I66,I67,I68,I69,I70,I71,I72,I73,I74,I75,I76,I77,I78,I79,I80,I81,I82,I83,I84,I85,I86,I87,I88,I89,I90,I91,I92,I93,I94,I95,I96} := by
  rw [visit547,eqrootbbaa,if_pos (by decide +kernel),eqrootbbab]
  all_goals decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem eqrootbbbaa : visit547 {47,37,31,5,7,13,17,19,23,137,547} [73, 101, 103, 113, 127, 151, 191, 227, 271, 281, 311, 383, 401, 443, 487, 541] = {I48,I49,I50} := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem eqrootbbbab : visit547 {67,47,37,31,5,7,13,17,19,23,137,547} [73, 101, 103, 113, 127, 151, 191, 227, 271, 281, 311, 383, 401, 443, 487, 541] = {I44,I45,I46,I47} := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem eqrootbbba : visit547 {47,37,31,5,7,13,17,19,23,137,547} [67, 73, 101, 103, 113, 127, 151, 191, 227, 271, 281, 311, 383, 401, 443, 487, 541] = {I44,I45,I46,I47,I48,I49,I50} := by
  rw [visit547,eqrootbbbaa,if_pos (by decide +kernel),eqrootbbbab]
  all_goals decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem eqrootbbbba : visit547 {61,47,37,31,5,7,13,17,19,23,137,547} [73, 101, 103, 113, 127, 151, 191, 227, 271, 281, 311, 383, 401, 443, 487, 541] = {I13,I14,I15,I16,I17,I18,I19,I20,I21,I22,I23,I24,I25,I26,I27,I28,I29,I30,I31,I32,I33,I34,I35,I36,I37,I38,I39,I40,I41,I42,I43} := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem eqrootbbbbb : visit547 {67,61,47,37,31,5,7,13,17,19,23,137,547} [73, 101, 103, 113, 127, 151, 191, 227, 271, 281, 311, 383, 401, 443, 487, 541] = {I0,I1,I2,I3,I4,I5,I6,I7,I8,I9,I10,I11,I12} := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem eqrootbbbb : visit547 {61,47,37,31,5,7,13,17,19,23,137,547} [67, 73, 101, 103, 113, 127, 151, 191, 227, 271, 281, 311, 383, 401, 443, 487, 541] = {I0,I1,I2,I3,I4,I5,I6,I7,I8,I9,I10,I11,I12,I13,I14,I15,I16,I17,I18,I19,I20,I21,I22,I23,I24,I25,I26,I27,I28,I29,I30,I31,I32,I33,I34,I35,I36,I37,I38,I39,I40,I41,I42,I43} := by
  rw [visit547,eqrootbbbba,if_pos (by decide +kernel),eqrootbbbbb]
  all_goals decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem eqrootbbb : visit547 {47,37,31,5,7,13,17,19,23,137,547} [61, 67, 73, 101, 103, 113, 127, 151, 191, 227, 271, 281, 311, 383, 401, 443, 487, 541] = {I0,I1,I2,I3,I4,I5,I6,I7,I8,I9,I10,I11,I12,I13,I14,I15,I16,I17,I18,I19,I20,I21,I22,I23,I24,I25,I26,I27,I28,I29,I30,I31,I32,I33,I34,I35,I36,I37,I38,I39,I40,I41,I42,I43,I44,I45,I46,I47,I48,I49,I50} := by
  rw [visit547,eqrootbbba,if_pos (by decide +kernel),eqrootbbbb]
  all_goals decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem eqrootbb : visit547 {37,31,5,7,13,17,19,23,137,547} [47, 61, 67, 73, 101, 103, 113, 127, 151, 191, 227, 271, 281, 311, 383, 401, 443, 487, 541] = {I0,I1,I2,I3,I4,I5,I6,I7,I8,I9,I10,I11,I12,I13,I14,I15,I16,I17,I18,I19,I20,I21,I22,I23,I24,I25,I26,I27,I28,I29,I30,I31,I32,I33,I34,I35,I36,I37,I38,I39,I40,I41,I42,I43,I44,I45,I46,I47,I48,I49,I50,I51,I52,I53,I54,I55,I56,I57,I58,I59,I60,I61,I62,I63,I64,I65,I66,I67,I68,I69,I70,I71,I72,I73,I74,I75,I76,I77,I78,I79,I80,I81,I82,I83,I84,I85,I86,I87,I88,I89,I90,I91,I92,I93,I94,I95,I96} := by
  rw [visit547,eqrootbba,if_pos (by decide +kernel),eqrootbbb]
  all_goals decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem eqrootb : visit547 {31,5,7,13,17,19,23,137,547} [37, 47, 61, 67, 73, 101, 103, 113, 127, 151, 191, 227, 271, 281, 311, 383, 401, 443, 487, 541] = {I0,I1,I2,I3,I4,I5,I6,I7,I8,I9,I10,I11,I12,I13,I14,I15,I16,I17,I18,I19,I20,I21,I22,I23,I24,I25,I26,I27,I28,I29,I30,I31,I32,I33,I34,I35,I36,I37,I38,I39,I40,I41,I42,I43,I44,I45,I46,I47,I48,I49,I50,I51,I52,I53,I54,I55,I56,I57,I58,I59,I60,I61,I62,I63,I64,I65,I66,I67,I68,I69,I70,I71,I72,I73,I74,I75,I76,I77,I78,I79,I80,I81,I82,I83,I84,I85,I86,I87,I88,I89,I90,I91,I92,I93,I94,I95,I96,I97} := by
  rw [visit547,eqrootba,if_pos (by decide +kernel),eqrootbb]
  all_goals decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem eqroot : visit547 {5,7,13,17,19,23,137,547} [31, 37, 47, 61, 67, 73, 101, 103, 113, 127, 151, 191, 227, 271, 281, 311, 383, 401, 443, 487, 541] = {I0,I1,I2,I3,I4,I5,I6,I7,I8,I9,I10,I11,I12,I13,I14,I15,I16,I17,I18,I19,I20,I21,I22,I23,I24,I25,I26,I27,I28,I29,I30,I31,I32,I33,I34,I35,I36,I37,I38,I39,I40,I41,I42,I43,I44,I45,I46,I47,I48,I49,I50,I51,I52,I53,I54,I55,I56,I57,I58,I59,I60,I61,I62,I63,I64,I65,I66,I67,I68,I69,I70,I71,I72,I73,I74,I75,I76,I77,I78,I79,I80,I81,I82,I83,I84,I85,I86,I87,I88,I89,I90,I91,I92,I93,I94,I95,I96,I97} := by
  rw [visit547,eqroota,if_pos (by decide +kernel),eqrootb]
  all_goals decide +kernel
end OzanSearch.InitTable

namespace OzanSearch
open Finset
def successors (L : List ℕ) (U W T : Finset ℕ) (B : ℕ) :=
  ((search (windowLabel U) (L.filter (·∈W)) U).image (T∪·)).filter (runKeep (2*B) ·)
theorem successors_eq (L : List ℕ) (U W T : Finset ℕ) (B : ℕ)
    (hn : L.Nodup) (hw : W ⊆ L.toFinset) :
    successors L U W T B =
      ((search (windowLabel U) (W.sort (·≤·)) U).image (T∪·)).filter (runKeep (2*B) ·) := by
  have eqs : search (windowLabel U) (L.filter (·∈W)) U = search (windowLabel U) (W.sort (·≤·)) U := by
    ext S
    rw [search_exact _ _ (hn.filter _) _ _,search_exact _ _ (sort_nodup _ _) _ _,sort_toFinset]
    have he : (L.filter (·∈W)).toFinset = W := by
      ext t; simp only [List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
      exact ⟨And.right,fun h => ⟨List.mem_toFinset.mp (hw h),h⟩⟩
    rw [he]
  unfold successors; rw [eqs]

def replay (w : ℕ → ℕ) : List (List ℕ) → ℕ → Finset ℕ → Bool
  | [], _, _ => false
  | L::Ls,B,T =>
    let U := pool T
    let W := trialWindow B (fastSpare T) U w
    decide (L.Nodup ∧ W ⊆ L.toFinset ∧
      ∀ S ∈ successors L U W T B, replay w Ls (2*B) S = true)

theorem replay_sound (w : ℕ → ℕ) (Ls : List (List ℕ)) (B : ℕ) (T : Finset ℕ) (hb : 8≤B)
    (cert : replay w Ls B T = true) : ¬feasible B T := by
  induction Ls generalizing B T with
  | nil => simp [replay] at cert
  | cons L Ls ih =>
    rw [replay,decide_eq_true_eq] at cert
    obtain ⟨hn,hw,h⟩ := cert
    apply backStep w hb
    intro S hs
    apply ih _ _ (by omega)
    apply h S
    rw [successors_eq _ _ _ _ _ hn hw]
    exact hs
end OzanSearch

namespace OzanSearch
open Finset
abbrev Row := ℕ × List ℕ
def rowCheck (f : ℕ → Finset ℕ) (w : ℕ → ℕ) (L : List ℕ) (B : ℕ) (row : Row) : Bool :=
  let T := f row.1
  let U := pool T
  let W := trialWindow B (fastSpare T) U w
  decide (W ⊆ L.toFinset ∧
      ∀ S ∈ successors L U W T B, S∈(row.2.map f))
theorem row_sound {f : ℕ → Finset ℕ} {w : ℕ → ℕ} {L : List ℕ} {B : ℕ} {row : Row}
    (hb : 8≤B) (hn : L.Nodup) (cert : rowCheck f w L B row = true)
    (hs : ∀ id∈row.2, ¬feasible (2*B) (f id)) : ¬feasible B (f row.1) := by
  apply backStep w hb
  intro S h
  unfold rowCheck at cert
  rw [decide_eq_true_eq] at cert
  obtain ⟨hw,hc⟩ := cert
  rw [successors_eq _ _ _ _ _ hn hw] at hc
  obtain ⟨id,hi,rfl⟩ := List.mem_map.mp (hc S h)
  exact hs id hi
theorem rows_sound {f : ℕ → Finset ℕ} {w : ℕ → ℕ} {L : List ℕ} {B : ℕ} {rows : List Row} {next : List ℕ}
    (hb : 8≤B) (hn : L.Nodup) (hc : rows.all (rowCheck f w L B) = true)
    (links : ∀ r∈rows, ∀ k∈r.2, k∈next) (hs : ∀ k∈next, ¬feasible (2*B) (f k)) :
    ∀ k∈rows.map Prod.fst, ¬feasible B (f k) := by
  intro k hk
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hk
  exact row_sound hb hn (List.all_eq_true.mp hc r hr) (fun i hi => hs i (links r hr i hi))
end OzanSearch

namespace OzanSearch.Table
def t0 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,67,73,103,127,137,547}
def t1 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,67,73,103,137,487,547}
def t2 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,67,73,103,137,547}
def t3 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,67,73,127,137,487,547}
def t4 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,67,73,127,137,547}
def t5 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,67,73,137,487,547}
def t6 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,67,73,137,547}
def t7 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,67,103,127,137,487,547}
def t8 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,67,103,127,137,547}
def t9 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,67,103,137,487,547}
def t10 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,67,103,137,547}
def t11 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,67,127,137,487,547}
def t12 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,67,127,137,547}
def t13 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,73,103,127,137,271,487,541,547}
def t14 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,73,103,127,137,271,487,547}
def t15 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,73,103,127,137,271,541,547}
def t16 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,73,103,127,137,271,547}
def t17 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,73,103,127,137,487,547}
def t18 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,73,103,127,137,547}
def t19 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,73,103,137,271,487,541,547}
def t20 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,73,103,137,271,487,547}
def t21 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,73,103,137,271,541,547}
def t22 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,73,103,137,271,547}
def t23 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,73,103,137,487,547}
def t24 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,73,103,137,547}
def t25 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,73,127,137,271,487,541,547}
def t26 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,73,127,137,271,487,547}
def t27 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,73,127,137,271,541,547}
def t28 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,73,127,137,271,547}
def t29 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,73,127,137,487,547}
def t30 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,73,127,137,547}
def t31 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,73,137,271,487,541,547}
def t32 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,73,137,271,487,547}
def t33 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,73,137,271,541,547}
def t34 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,73,137,271,547}
def t35 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,103,127,137,271,487,541,547}
def t36 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,103,127,137,271,487,547}
def t37 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,103,127,137,271,541,547}
def t38 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,103,127,137,271,547}
def t39 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,103,127,137,487,547}
def t40 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,103,127,137,547}
def t41 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,103,137,271,487,541,547}
def t42 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,127,137,271,487,541,547}
def t43 : Finset ℕ := {5,7,13,17,19,23,31,37,47,61,127,137,271,487,547}
def t44 : Finset ℕ := {5,7,13,17,19,23,31,37,47,67,73,103,127,137,547}
def t45 : Finset ℕ := {5,7,13,17,19,23,31,37,47,67,73,103,137,547}
def t46 : Finset ℕ := {5,7,13,17,19,23,31,37,47,67,73,127,137,547}
def t47 : Finset ℕ := {5,7,13,17,19,23,31,37,47,67,103,127,137,547}
def t48 : Finset ℕ := {5,7,13,17,19,23,31,37,47,73,103,127,137,271,541,547}
def t49 : Finset ℕ := {5,7,13,17,19,23,31,37,47,73,103,127,137,271,547}
def t50 : Finset ℕ := {5,7,13,17,19,23,31,37,47,73,103,127,137,547}
def t51 : Finset ℕ := {5,7,13,17,19,23,31,37,61,67,73,103,127,137,191,487,547}
def t52 : Finset ℕ := {5,7,13,17,19,23,31,37,61,67,73,103,127,137,191,547}
def t53 : Finset ℕ := {5,7,13,17,19,23,31,37,61,67,73,103,127,137,383,487,547}
def t54 : Finset ℕ := {5,7,13,17,19,23,31,37,61,67,73,103,127,137,383,547}
def t55 : Finset ℕ := {5,7,13,17,19,23,31,37,61,67,73,103,127,137,401,487,547}
def t56 : Finset ℕ := {5,7,13,17,19,23,31,37,61,67,73,103,127,137,401,547}
def t57 : Finset ℕ := {5,7,13,17,19,23,31,37,61,67,73,103,127,137,487,547}
def t58 : Finset ℕ := {5,7,13,17,19,23,31,37,61,67,73,103,127,137,547}
def t59 : Finset ℕ := {5,7,13,17,19,23,31,37,61,67,73,103,137,191,487,547}
def t60 : Finset ℕ := {5,7,13,17,19,23,31,37,61,67,73,103,137,191,547}
def t61 : Finset ℕ := {5,7,13,17,19,23,31,37,61,67,73,103,137,383,487,547}
def t62 : Finset ℕ := {5,7,13,17,19,23,31,37,61,67,73,103,137,383,547}
def t63 : Finset ℕ := {5,7,13,17,19,23,31,37,61,67,73,103,137,401,487,547}
def t64 : Finset ℕ := {5,7,13,17,19,23,31,37,61,67,73,103,137,487,547}
def t65 : Finset ℕ := {5,7,13,17,19,23,31,37,61,67,73,127,137,191,487,547}
def t66 : Finset ℕ := {5,7,13,17,19,23,31,37,61,67,73,127,137,191,547}
def t67 : Finset ℕ := {5,7,13,17,19,23,31,37,61,67,73,127,137,311,487,547}
def t68 : Finset ℕ := {5,7,13,17,19,23,31,37,61,67,73,127,137,311,547}
def t69 : Finset ℕ := {5,7,13,17,19,23,31,37,61,67,73,127,137,383,487,547}
def t70 : Finset ℕ := {5,7,13,17,19,23,31,37,61,67,73,127,137,383,547}
def t71 : Finset ℕ := {5,7,13,17,19,23,31,37,61,67,73,127,137,401,487,547}
def t72 : Finset ℕ := {5,7,13,17,19,23,31,37,61,67,73,127,137,401,547}
def t73 : Finset ℕ := {5,7,13,17,19,23,31,37,61,67,73,127,137,487,547}
def t74 : Finset ℕ := {5,7,13,17,19,23,31,37,61,67,73,127,137,547}
def t75 : Finset ℕ := {5,7,13,17,19,23,31,37,61,67,103,127,137,191,487,547}
def t76 : Finset ℕ := {5,7,13,17,19,23,31,37,61,67,103,127,137,191,547}
def t77 : Finset ℕ := {5,7,13,17,19,23,31,37,61,67,103,127,137,383,487,547}
def t78 : Finset ℕ := {5,7,13,17,19,23,31,37,61,67,103,127,137,383,547}
def t79 : Finset ℕ := {5,7,13,17,19,23,31,37,61,73,101,103,127,137,487,547}
def t80 : Finset ℕ := {5,7,13,17,19,23,31,37,61,73,101,103,127,137,547}
def t81 : Finset ℕ := {5,7,13,17,19,23,31,37,61,73,103,127,137,191,271,487,541,547}
def t82 : Finset ℕ := {5,7,13,17,19,23,31,37,61,73,103,127,137,191,271,487,547}
def t83 : Finset ℕ := {5,7,13,17,19,23,31,37,61,73,103,127,137,191,271,541,547}
def t84 : Finset ℕ := {5,7,13,17,19,23,31,37,61,73,103,127,137,191,271,547}
def t85 : Finset ℕ := {5,7,13,17,19,23,31,37,61,73,103,127,137,191,487,547}
def t86 : Finset ℕ := {5,7,13,17,19,23,31,37,61,73,103,127,137,191,547}
def t87 : Finset ℕ := {5,7,13,17,19,23,31,37,61,73,103,127,137,271,383,487,541,547}
def t88 : Finset ℕ := {5,7,13,17,19,23,31,37,61,73,103,127,137,271,383,487,547}
def t89 : Finset ℕ := {5,7,13,17,19,23,31,37,61,73,103,127,137,271,383,541,547}
def t90 : Finset ℕ := {5,7,13,17,19,23,31,37,61,73,103,127,137,271,383,547}
def t91 : Finset ℕ := {5,7,13,17,19,23,31,37,61,73,103,127,137,271,487,541,547}
def t92 : Finset ℕ := {5,7,13,17,19,23,31,37,61,73,103,127,137,271,487,547}
def t93 : Finset ℕ := {5,7,13,17,19,23,31,37,61,73,103,127,137,271,541,547}
def t94 : Finset ℕ := {5,7,13,17,19,23,31,37,61,73,103,127,137,271,547}
def t95 : Finset ℕ := {5,7,13,17,19,23,31,37,61,73,103,127,137,383,487,547}
def t96 : Finset ℕ := {5,7,13,17,19,23,31,37,67,73,103,127,137,191,547}
def t97 : Finset ℕ := {5,7,13,17,19,23,31,47,61,67,103,127,137,151,487,547}
def t98 : Finset ℕ := (insert 751 t1)
def t99 : Finset ℕ := (insert 823 (insert 751 t1))
def t100 : Finset ℕ := (insert 823 t1)
def t101 : Finset ℕ := (insert 751 t2)
def t102 : Finset ℕ := (insert 823 (insert 751 t2))
def t103 : Finset ℕ := (insert 823 t2)
def t104 : Finset ℕ := (insert 751 t3)
def t105 : Finset ℕ := (insert 751 t4)
def t106 : Finset ℕ := (insert 751 t7)
def t107 : Finset ℕ := (insert 823 (insert 751 t7))
def t108 : Finset ℕ := (insert 823 t7)
def t109 : Finset ℕ := (insert 751 t8)
def t110 : Finset ℕ := (insert 823 (insert 751 t8))
def t111 : Finset ℕ := (insert 823 t8)
def t112 : Finset ℕ := (insert 751 t13)
def t113 : Finset ℕ := (insert 823 (insert 751 t13))
def t114 : Finset ℕ := (insert 823 t13)
def t115 : Finset ℕ := (insert 751 t14)
def t116 : Finset ℕ := (insert 823 (insert 751 t14))
def t117 : Finset ℕ := (insert 823 t14)
def t118 : Finset ℕ := (insert 751 t15)
def t119 : Finset ℕ := (insert 823 (insert 751 t15))
def t120 : Finset ℕ := (insert 823 t15)
def t121 : Finset ℕ := (insert 751 t16)
def t122 : Finset ℕ := (insert 823 (insert 751 t16))
def t123 : Finset ℕ := (insert 823 t16)
def t124 : Finset ℕ := (insert 751 t17)
def t125 : Finset ℕ := (insert 823 (insert 751 t17))
def t126 : Finset ℕ := (insert 1087 (insert 823 (insert 751 t17)))
def t127 : Finset ℕ := (insert 1087 (insert 751 t17))
def t128 : Finset ℕ := (insert 823 t17)
def t129 : Finset ℕ := (insert 1087 (insert 823 t17))
def t130 : Finset ℕ := (insert 1087 t17)
def t131 : Finset ℕ := (insert 751 t18)
def t132 : Finset ℕ := (insert 823 (insert 751 t18))
def t133 : Finset ℕ := (insert 1087 (insert 823 (insert 751 t18)))
def t134 : Finset ℕ := (insert 1087 (insert 751 t18))
def t135 : Finset ℕ := (insert 823 t18)
def t136 : Finset ℕ := (insert 1087 (insert 823 t18))
def t137 : Finset ℕ := (insert 1087 t18)
def t138 : Finset ℕ := (insert 751 t19)
def t139 : Finset ℕ := (insert 823 (insert 751 t19))
def t140 : Finset ℕ := (insert 823 t19)
def t141 : Finset ℕ := (insert 751 t25)
def t142 : Finset ℕ := (insert 751 t44)
def t143 : Finset ℕ := (insert 823 (insert 751 t44))
def t144 : Finset ℕ := (insert 991 (insert 823 (insert 751 t44)))
def t145 : Finset ℕ := (insert 991 (insert 751 t44))
def t146 : Finset ℕ := (insert 823 t44)
def t147 : Finset ℕ := (insert 991 (insert 823 t44))
def t148 : Finset ℕ := (insert 991 t44)
def t149 : Finset ℕ := (insert 823 t51)
def t150 : Finset ℕ := (insert 823 t52)
def t151 : Finset ℕ := (insert 823 t53)
def t152 : Finset ℕ := (insert 1951 t0)
def t153 : Finset ℕ := (insert 2143 t0)
def t154 : Finset ℕ := (insert 2143 t99)
def t155 : Finset ℕ := (insert 2143 t98)
def t156 : Finset ℕ := (insert 2143 t100)
def t157 : Finset ℕ := (insert 2143 t1)
def t158 : Finset ℕ := (insert 1951 t102)
def t159 : Finset ℕ := (insert 2143 (insert 1951 t102))
def t160 : Finset ℕ := (insert 2143 t102)
def t161 : Finset ℕ := (insert 1951 t101)
def t162 : Finset ℕ := (insert 2143 (insert 1951 t101))
def t163 : Finset ℕ := (insert 2143 t101)
def t164 : Finset ℕ := (insert 1951 t103)
def t165 : Finset ℕ := (insert 2143 (insert 1951 t103))
def t166 : Finset ℕ := (insert 2143 t103)
def t167 : Finset ℕ := (insert 1663 t104)
def t168 : Finset ℕ := (insert 2143 (insert 1663 t104))
def t169 : Finset ℕ := (insert 1741 t104)
def t170 : Finset ℕ := (insert 2143 t104)
def t171 : Finset ℕ := (insert 1663 t3)
def t172 : Finset ℕ := (insert 2143 (insert 1663 t3))
def t173 : Finset ℕ := (insert 2143 t3)
def t174 : Finset ℕ := (insert 1951 (insert 1663 t105))
def t175 : Finset ℕ := (insert 2143 (insert 1951 (insert 1663 t105)))
def t176 : Finset ℕ := (insert 2143 (insert 1663 t105))
def t177 : Finset ℕ := (insert 2143 (insert 1951 t105))
def t178 : Finset ℕ := (insert 1951 t119)
def t179 : Finset ℕ := (insert 8191 t152)
def t180 : Finset ℕ := (insert 8191 t153)
def t181 : Finset ℕ := (insert 8191 t0)
def t182 : Finset ℕ := (insert 9343 t179)
def t183 : Finset ℕ := (insert 13183 (insert 9343 t179))
def t184 : Finset ℕ := (insert 15607 (insert 13183 (insert 9343 t179)))
def t185 : Finset ℕ := (insert 16381 (insert 15607 (insert 13183 (insert 9343 t179))))
def t186 : Finset ℕ := (insert 16381 (insert 13183 (insert 9343 t179)))
def t187 : Finset ℕ := (insert 15607 (insert 9343 t179))
def t188 : Finset ℕ := (insert 16381 (insert 15607 (insert 9343 t179)))
def t189 : Finset ℕ := (insert 16381 (insert 9343 t179))
def t190 : Finset ℕ := (insert 9781 t179)
def t191 : Finset ℕ := (insert 13183 (insert 9781 t179))
def t192 : Finset ℕ := (insert 15607 (insert 13183 (insert 9781 t179)))
def t193 : Finset ℕ := (insert 16381 (insert 15607 (insert 13183 (insert 9781 t179))))
def t194 : Finset ℕ := (insert 16381 (insert 13183 (insert 9781 t179)))
def t195 : Finset ℕ := (insert 15607 (insert 9781 t179))
def t196 : Finset ℕ := (insert 16381 (insert 15607 (insert 9781 t179)))
def t197 : Finset ℕ := (insert 16381 (insert 9781 t179))
def t198 : Finset ℕ := (insert 13183 t179)
def t199 : Finset ℕ := (insert 13723 (insert 13183 t179))
def t200 : Finset ℕ := (insert 15607 (insert 13723 (insert 13183 t179)))
def t201 : Finset ℕ := (insert 16381 (insert 15607 (insert 13723 (insert 13183 t179))))
def t202 : Finset ℕ := (insert 16381 (insert 13723 (insert 13183 t179)))
def t203 : Finset ℕ := (insert 15607 (insert 13183 t179))
def t204 : Finset ℕ := (insert 16381 (insert 15607 (insert 13183 t179)))
def t205 : Finset ℕ := (insert 16381 (insert 13183 t179))
def t206 : Finset ℕ := (insert 13723 t179)
def t207 : Finset ℕ := (insert 15607 (insert 13723 t179))
def t208 : Finset ℕ := (insert 16381 (insert 15607 (insert 13723 t179)))
def t209 : Finset ℕ := (insert 16381 (insert 13723 t179))
def t210 : Finset ℕ := (insert 15607 t179)
def t211 : Finset ℕ := (insert 16381 (insert 15607 t179))
def t212 : Finset ℕ := (insert 16381 t179)
def t213 : Finset ℕ := (insert 9343 t152)
def t214 : Finset ℕ := (insert 13183 (insert 9343 t152))
def t215 : Finset ℕ := (insert 15607 (insert 13183 (insert 9343 t152)))
def t216 : Finset ℕ := (insert 15607 (insert 9343 t152))
def t217 : Finset ℕ := (insert 9781 t152)
def t218 : Finset ℕ := (insert 13183 (insert 9781 t152))
def t219 : Finset ℕ := (insert 15607 (insert 13183 (insert 9781 t152)))
def t220 : Finset ℕ := (insert 15607 (insert 9781 t152))
def t221 : Finset ℕ := (insert 13183 t152)
def t222 : Finset ℕ := (insert 13723 (insert 13183 t152))
def t223 : Finset ℕ := (insert 15607 (insert 13723 (insert 13183 t152)))
def t224 : Finset ℕ := (insert 15607 (insert 13183 t152))
def t225 : Finset ℕ := (insert 13723 t152)
def t226 : Finset ℕ := (insert 15607 (insert 13723 t152))
def t227 : Finset ℕ := (insert 15607 t152)
def t228 : Finset ℕ := (insert 9343 t180)
def t229 : Finset ℕ := (insert 11467 (insert 9343 t180))
def t230 : Finset ℕ := (insert 13183 (insert 11467 (insert 9343 t180)))
def t231 : Finset ℕ := (insert 16381 (insert 13183 (insert 11467 (insert 9343 t180))))
def t232 : Finset ℕ := (insert 16381 (insert 11467 (insert 9343 t180)))
def t233 : Finset ℕ := (insert 13183 (insert 9343 t180))
def t234 : Finset ℕ := (insert 15493 (insert 13183 (insert 9343 t180)))
def t235 : Finset ℕ := (insert 16381 (insert 15493 (insert 13183 (insert 9343 t180))))
def t236 : Finset ℕ := (insert 16381 (insert 13183 (insert 9343 t180)))
def t237 : Finset ℕ := (insert 15493 (insert 9343 t180))
def t238 : Finset ℕ := (insert 16381 (insert 15493 (insert 9343 t180)))
def t239 : Finset ℕ := (insert 16381 (insert 9343 t180))
def t240 : Finset ℕ := (insert 11467 t180)
def t241 : Finset ℕ := (insert 13183 (insert 11467 t180))
def t242 : Finset ℕ := (insert 16381 (insert 13183 (insert 11467 t180)))
def t243 : Finset ℕ := (insert 16381 (insert 11467 t180))
def t244 : Finset ℕ := (insert 13183 t180)
def t245 : Finset ℕ := (insert 13723 (insert 13183 t180))
def t246 : Finset ℕ := (insert 15493 (insert 13723 (insert 13183 t180)))
def t247 : Finset ℕ := (insert 16381 (insert 15493 (insert 13723 (insert 13183 t180))))
def t248 : Finset ℕ := (insert 16381 (insert 13723 (insert 13183 t180)))
def t249 : Finset ℕ := (insert 15493 (insert 13183 t180))
def t250 : Finset ℕ := (insert 16381 (insert 15493 (insert 13183 t180)))
def t251 : Finset ℕ := (insert 16381 (insert 13183 t180))
def t252 : Finset ℕ := (insert 13723 t180)
def t253 : Finset ℕ := (insert 15493 (insert 13723 t180))
def t254 : Finset ℕ := (insert 16381 (insert 15493 (insert 13723 t180)))
def t255 : Finset ℕ := (insert 16381 (insert 13723 t180))
def t256 : Finset ℕ := (insert 15493 t180)
def t257 : Finset ℕ := (insert 16381 (insert 15493 t180))
def t258 : Finset ℕ := (insert 16381 t180)
def t259 : Finset ℕ := (insert 9343 t153)
def t260 : Finset ℕ := (insert 11467 (insert 9343 t153))
def t261 : Finset ℕ := (insert 13183 (insert 11467 (insert 9343 t153)))
def t262 : Finset ℕ := (insert 13183 (insert 9343 t153))
def t263 : Finset ℕ := (insert 15493 (insert 13183 (insert 9343 t153)))
def t264 : Finset ℕ := (insert 15493 (insert 9343 t153))
def t265 : Finset ℕ := (insert 11467 t153)
def t266 : Finset ℕ := (insert 13183 (insert 11467 t153))
def t267 : Finset ℕ := (insert 13183 t153)
def t268 : Finset ℕ := (insert 13723 (insert 13183 t153))
def t269 : Finset ℕ := (insert 15493 (insert 13723 (insert 13183 t153)))
def t270 : Finset ℕ := (insert 15493 (insert 13183 t153))
def t271 : Finset ℕ := (insert 13723 t153)
def t272 : Finset ℕ := (insert 15493 (insert 13723 t153))
def t273 : Finset ℕ := (insert 15493 t153)
def t274 : Finset ℕ := (insert 9343 t181)
def t275 : Finset ℕ := (insert 11467 (insert 9343 t181))
def t276 : Finset ℕ := (insert 13183 (insert 11467 (insert 9343 t181)))
def t277 : Finset ℕ := (insert 16381 (insert 13183 (insert 11467 (insert 9343 t181))))
def t278 : Finset ℕ := (insert 16381 (insert 11467 (insert 9343 t181)))
def t279 : Finset ℕ := (insert 13183 (insert 9343 t181))
def t280 : Finset ℕ := (insert 15493 (insert 13183 (insert 9343 t181)))
def t281 : Finset ℕ := (insert 16381 (insert 15493 (insert 13183 (insert 9343 t181))))
def t282 : Finset ℕ := (insert 16381 (insert 13183 (insert 9343 t181)))
def t283 : Finset ℕ := (insert 15493 (insert 9343 t181))
def t284 : Finset ℕ := (insert 16381 (insert 15493 (insert 9343 t181)))
def t285 : Finset ℕ := (insert 16381 (insert 9343 t181))
def t286 : Finset ℕ := (insert 9781 t181)
def t287 : Finset ℕ := (insert 11467 (insert 9781 t181))
def t288 : Finset ℕ := (insert 13183 (insert 11467 (insert 9781 t181)))
def t289 : Finset ℕ := (insert 16381 (insert 13183 (insert 11467 (insert 9781 t181))))
def t290 : Finset ℕ := (insert 16381 (insert 11467 (insert 9781 t181)))
def t291 : Finset ℕ := (insert 13183 (insert 9781 t181))
def t292 : Finset ℕ := (insert 15493 (insert 13183 (insert 9781 t181)))
def t293 : Finset ℕ := (insert 16381 (insert 15493 (insert 13183 (insert 9781 t181))))
def t294 : Finset ℕ := (insert 16381 (insert 13183 (insert 9781 t181)))
def t295 : Finset ℕ := (insert 15493 (insert 9781 t181))
def t296 : Finset ℕ := (insert 16381 (insert 15493 (insert 9781 t181)))
def t297 : Finset ℕ := (insert 16381 (insert 9781 t181))
def t298 : Finset ℕ := (insert 11467 t181)
def t299 : Finset ℕ := (insert 13183 (insert 11467 t181))
def t300 : Finset ℕ := (insert 16381 (insert 13183 (insert 11467 t181)))
def t301 : Finset ℕ := (insert 16381 (insert 11467 t181))
def t302 : Finset ℕ := (insert 13183 t181)
def t303 : Finset ℕ := (insert 13723 (insert 13183 t181))
def t304 : Finset ℕ := (insert 15493 (insert 13723 (insert 13183 t181)))
def t305 : Finset ℕ := (insert 16381 (insert 15493 (insert 13723 (insert 13183 t181))))
def t306 : Finset ℕ := (insert 16381 (insert 13723 (insert 13183 t181)))
def t307 : Finset ℕ := (insert 15493 (insert 13183 t181))
def t308 : Finset ℕ := (insert 16381 (insert 15493 (insert 13183 t181)))
def t309 : Finset ℕ := (insert 16381 (insert 13183 t181))
def t310 : Finset ℕ := (insert 13723 t181)
def t311 : Finset ℕ := (insert 15493 (insert 13723 t181))
def t312 : Finset ℕ := (insert 16381 (insert 15493 (insert 13723 t181)))
def t313 : Finset ℕ := (insert 16381 (insert 13723 t181))
def t314 : Finset ℕ := (insert 15493 t181)
def t315 : Finset ℕ := (insert 16381 (insert 15493 t181))
def t316 : Finset ℕ := (insert 16381 t181)
def t317 : Finset ℕ := (insert 9343 t0)
def t318 : Finset ℕ := (insert 11467 (insert 9343 t0))
def t319 : Finset ℕ := (insert 13183 (insert 11467 (insert 9343 t0)))
def t320 : Finset ℕ := (insert 13183 (insert 9343 t0))
def t321 : Finset ℕ := (insert 15493 (insert 13183 (insert 9343 t0)))
def t322 : Finset ℕ := (insert 15493 (insert 9343 t0))
def t323 : Finset ℕ := (insert 9781 t0)
def t324 : Finset ℕ := (insert 11467 (insert 9781 t0))
def t325 : Finset ℕ := (insert 13183 (insert 11467 (insert 9781 t0)))
def t326 : Finset ℕ := (insert 13183 (insert 9781 t0))
def t327 : Finset ℕ := (insert 15493 (insert 13183 (insert 9781 t0)))
def t328 : Finset ℕ := (insert 15493 (insert 9781 t0))
def t329 : Finset ℕ := (insert 11467 t0)
def t330 : Finset ℕ := (insert 13183 (insert 11467 t0))
def t331 : Finset ℕ := (insert 13183 t0)
def t332 : Finset ℕ := (insert 13723 (insert 13183 t0))
def t333 : Finset ℕ := (insert 15493 (insert 13723 (insert 13183 t0)))
def t334 : Finset ℕ := (insert 15493 (insert 13183 t0))
def t335 : Finset ℕ := (insert 13723 t0)
def t336 : Finset ℕ := (insert 15493 t0)
def t337 : Finset ℕ := (insert 34303 t184)
def t338 : Finset ℕ := (insert 34303 t186)
def t339 : Finset ℕ := (insert 34303 t183)
def t340 : Finset ℕ := (insert 26161 t188)
def t341 : Finset ℕ := (insert 34303 (insert 26161 t188))
def t342 : Finset ℕ := (insert 34303 t188)
def t343 : Finset ℕ := (insert 26161 t187)
def t344 : Finset ℕ := (insert 34303 (insert 26161 t187))
def t345 : Finset ℕ := (insert 34303 t187)
def t346 : Finset ℕ := (insert 26161 t189)
def t347 : Finset ℕ := (insert 34303 (insert 26161 t189))
def t348 : Finset ℕ := (insert 34303 t189)
def t349 : Finset ℕ := (insert 26161 t182)
def t350 : Finset ℕ := (insert 34303 (insert 26161 t182))
def t351 : Finset ℕ := (insert 34303 t182)
def t352 : Finset ℕ := (insert 26161 t196)
def t353 : Finset ℕ := (insert 26161 t195)
def t354 : Finset ℕ := (insert 26161 t197)
def t355 : Finset ℕ := (insert 26161 t190)
def t356 : Finset ℕ := (insert 34303 t201)
def t357 : Finset ℕ := (insert 34303 t200)
def t358 : Finset ℕ := (insert 34303 t202)
def t359 : Finset ℕ := (insert 34303 t199)
def t360 : Finset ℕ := (insert 18541 t204)
def t361 : Finset ℕ := (insert 34303 (insert 18541 t204))
def t362 : Finset ℕ := (insert 34303 t204)
def t363 : Finset ℕ := (insert 18541 t203)
def t364 : Finset ℕ := (insert 34303 (insert 18541 t203))
def t365 : Finset ℕ := (insert 34303 t203)
def t366 : Finset ℕ := (insert 18541 t205)
def t367 : Finset ℕ := (insert 34303 (insert 18541 t205))
def t368 : Finset ℕ := (insert 34303 t205)
def t369 : Finset ℕ := (insert 18541 t198)
def t370 : Finset ℕ := (insert 34303 (insert 18541 t198))
def t371 : Finset ℕ := (insert 34303 t198)
def t372 : Finset ℕ := (insert 26161 t208)
def t373 : Finset ℕ := (insert 34303 (insert 26161 t208))
def t374 : Finset ℕ := (insert 34303 t208)
def t375 : Finset ℕ := (insert 26161 t207)
def t376 : Finset ℕ := (insert 34303 (insert 26161 t207))
def t377 : Finset ℕ := (insert 34303 t207)
def t378 : Finset ℕ := (insert 26161 t209)
def t379 : Finset ℕ := (insert 34303 (insert 26161 t209))
def t380 : Finset ℕ := (insert 34303 t209)
def t381 : Finset ℕ := (insert 26161 t206)
def t382 : Finset ℕ := (insert 34303 (insert 26161 t206))
def t383 : Finset ℕ := (insert 34303 t206)
def t384 : Finset ℕ := (insert 18541 t211)
def t385 : Finset ℕ := (insert 34303 (insert 18541 t211))
def t386 : Finset ℕ := (insert 26161 t211)
def t387 : Finset ℕ := (insert 34303 (insert 26161 t211))
def t388 : Finset ℕ := (insert 34303 t211)
def t389 : Finset ℕ := (insert 18541 t210)
def t390 : Finset ℕ := (insert 34303 (insert 18541 t210))
def t391 : Finset ℕ := (insert 26161 t210)
def t392 : Finset ℕ := (insert 34303 (insert 26161 t210))
def t393 : Finset ℕ := (insert 34303 t210)
def t394 : Finset ℕ := (insert 18541 t212)
def t395 : Finset ℕ := (insert 34303 (insert 18541 t212))
def t396 : Finset ℕ := (insert 26161 t212)
def t397 : Finset ℕ := (insert 34303 (insert 26161 t212))
def t398 : Finset ℕ := (insert 34303 t212)
def t399 : Finset ℕ := (insert 18541 t179)
def t400 : Finset ℕ := (insert 34303 (insert 18541 t179))
def t401 : Finset ℕ := (insert 26161 t179)
def t402 : Finset ℕ := (insert 34303 (insert 26161 t179))
def t403 : Finset ℕ := (insert 34303 t179)
def t404 : Finset ℕ := (insert 34303 t215)
def t405 : Finset ℕ := (insert 34303 t214)
def t406 : Finset ℕ := (insert 26161 t216)
def t407 : Finset ℕ := (insert 34303 (insert 26161 t216))
def t408 : Finset ℕ := (insert 34303 t216)
def t409 : Finset ℕ := (insert 26161 t213)
def t410 : Finset ℕ := (insert 34303 (insert 26161 t213))
def t411 : Finset ℕ := (insert 34303 t213)
def t412 : Finset ℕ := (insert 26161 t220)
def t413 : Finset ℕ := (insert 26161 t217)
def t414 : Finset ℕ := (insert 34303 t223)
def t415 : Finset ℕ := (insert 34303 t222)
def t416 : Finset ℕ := (insert 18541 t224)
def t417 : Finset ℕ := (insert 34303 (insert 18541 t224))
def t418 : Finset ℕ := (insert 34303 t224)
def t419 : Finset ℕ := (insert 18541 t221)
def t420 : Finset ℕ := (insert 34303 (insert 18541 t221))
def t421 : Finset ℕ := (insert 34303 t221)
def t422 : Finset ℕ := (insert 26161 t226)
def t423 : Finset ℕ := (insert 34303 (insert 26161 t226))
def t424 : Finset ℕ := (insert 34303 t226)
def t425 : Finset ℕ := (insert 26161 t225)
def t426 : Finset ℕ := (insert 34303 (insert 26161 t225))
def t427 : Finset ℕ := (insert 34303 t225)
def t428 : Finset ℕ := (insert 18541 t227)
def t429 : Finset ℕ := (insert 34303 (insert 18541 t227))
def t430 : Finset ℕ := (insert 26161 t227)
def t431 : Finset ℕ := (insert 34303 (insert 26161 t227))
def t432 : Finset ℕ := (insert 34303 t227)
def t433 : Finset ℕ := (insert 18541 t152)
def t434 : Finset ℕ := (insert 34303 (insert 18541 t152))
def t435 : Finset ℕ := (insert 26161 t152)
def t436 : Finset ℕ := (insert 34303 (insert 26161 t152))
def t437 : Finset ℕ := (insert 34303 t152)
def t438 : Finset ℕ := (insert 26161 t232)
def t439 : Finset ℕ := (insert 26161 t229)
def t440 : Finset ℕ := (insert 31231 t236)
def t441 : Finset ℕ := (insert 31231 t233)
def t442 : Finset ℕ := (insert 26161 t239)
def t443 : Finset ℕ := (insert 31231 (insert 26161 t239))
def t444 : Finset ℕ := (insert 31231 t239)
def t445 : Finset ℕ := (insert 26161 t228)
def t446 : Finset ℕ := (insert 31231 (insert 26161 t228))
def t447 : Finset ℕ := (insert 31231 t228)
def t448 : Finset ℕ := (insert 18541 t242)
def t449 : Finset ℕ := (insert 18541 t241)
def t450 : Finset ℕ := (insert 18541 t243)
def t451 : Finset ℕ := (insert 26161 t243)
def t452 : Finset ℕ := (insert 18541 t240)
def t453 : Finset ℕ := (insert 26161 t240)
def t454 : Finset ℕ := (insert 31231 t248)
def t455 : Finset ℕ := (insert 31231 t245)
def t456 : Finset ℕ := (insert 18541 t251)
def t457 : Finset ℕ := (insert 31231 (insert 18541 t251))
def t458 : Finset ℕ := (insert 31231 t251)
def t459 : Finset ℕ := (insert 18541 t244)
def t460 : Finset ℕ := (insert 31231 (insert 18541 t244))
def t461 : Finset ℕ := (insert 31231 t244)
def t462 : Finset ℕ := (insert 26161 t255)
def t463 : Finset ℕ := (insert 31231 (insert 26161 t255))
def t464 : Finset ℕ := (insert 31231 t255)
def t465 : Finset ℕ := (insert 26161 t252)
def t466 : Finset ℕ := (insert 31231 (insert 26161 t252))
def t467 : Finset ℕ := (insert 31231 t252)
def t468 : Finset ℕ := (insert 18541 t258)
def t469 : Finset ℕ := (insert 31231 (insert 18541 t258))
def t470 : Finset ℕ := (insert 26161 t258)
def t471 : Finset ℕ := (insert 31231 (insert 26161 t258))
def t472 : Finset ℕ := (insert 31231 t258)
def t473 : Finset ℕ := (insert 18541 t180)
def t474 : Finset ℕ := (insert 31231 (insert 18541 t180))
def t475 : Finset ℕ := (insert 26161 t180)
def t476 : Finset ℕ := (insert 31231 (insert 26161 t180))
def t477 : Finset ℕ := (insert 31231 t180)
def t478 : Finset ℕ := (insert 26161 t260)
def t479 : Finset ℕ := (insert 31231 t262)
def t480 : Finset ℕ := (insert 26161 t259)
def t481 : Finset ℕ := (insert 31231 (insert 26161 t259))
def t482 : Finset ℕ := (insert 31231 t259)
def t483 : Finset ℕ := (insert 18541 t266)
def t484 : Finset ℕ := (insert 18541 t265)
def t485 : Finset ℕ := (insert 26161 t265)
def t486 : Finset ℕ := (insert 31231 t268)
def t487 : Finset ℕ := (insert 18541 t267)
def t488 : Finset ℕ := (insert 31231 (insert 18541 t267))
def t489 : Finset ℕ := (insert 31231 t267)
def t490 : Finset ℕ := (insert 26161 t271)
def t491 : Finset ℕ := (insert 31231 (insert 26161 t271))
def t492 : Finset ℕ := (insert 31231 t271)
def t493 : Finset ℕ := (insert 18541 t153)
def t494 : Finset ℕ := (insert 31231 (insert 18541 t153))
def t495 : Finset ℕ := (insert 26161 t153)
def t496 : Finset ℕ := (insert 31231 (insert 26161 t153))
def t497 : Finset ℕ := (insert 31231 t153)
def t498 : Finset ℕ := (insert 34303 t277)
def t499 : Finset ℕ := (insert 34303 t281)
def t500 : Finset ℕ := (insert 31231 t282)
def t501 : Finset ℕ := (insert 34303 (insert 31231 t282))
def t502 : Finset ℕ := (insert 34303 t282)
def t503 : Finset ℕ := (insert 68071 t185)
def t504 : Finset ℕ := (insert 50383 t184)
def t505 : Finset ℕ := (insert 68071 t184)
def t506 : Finset ℕ := (insert 50383 t186)
def t507 : Finset ℕ := (insert 68071 t186)
def t508 : Finset ℕ := (insert 50383 t183)
def t509 : Finset ℕ := (insert 68071 t183)
def t510 : Finset ℕ := (insert 52321 t341)
def t511 : Finset ℕ := (insert 50383 t340)
def t512 : Finset ℕ := (insert 52321 (insert 50383 t340))
def t513 : Finset ℕ := (insert 52321 t340)
def t514 : Finset ℕ := (insert 50383 t188)
def t515 : Finset ℕ := (insert 55207 t188)
def t516 : Finset ℕ := (insert 68071 t188)
def t517 : Finset ℕ := (insert 52321 t344)
def t518 : Finset ℕ := (insert 50383 t343)
def t519 : Finset ℕ := (insert 52321 (insert 50383 t343))
def t520 : Finset ℕ := (insert 52321 t343)
def t521 : Finset ℕ := (insert 50383 t187)
def t522 : Finset ℕ := (insert 55207 t187)
def t523 : Finset ℕ := (insert 68071 t187)
def t524 : Finset ℕ := (insert 52321 t347)
def t525 : Finset ℕ := (insert 50383 t346)
def t526 : Finset ℕ := (insert 52321 (insert 50383 t346))
def t527 : Finset ℕ := (insert 52321 t346)
def t528 : Finset ℕ := (insert 50383 t189)
def t529 : Finset ℕ := (insert 55207 t189)
def t530 : Finset ℕ := (insert 68071 t189)
def t531 : Finset ℕ := (insert 52321 t350)
def t532 : Finset ℕ := (insert 50383 t349)
def t533 : Finset ℕ := (insert 52321 (insert 50383 t349))
def t534 : Finset ℕ := (insert 52321 t349)
def t535 : Finset ℕ := (insert 50383 t182)
def t536 : Finset ℕ := (insert 55207 t182)
def t537 : Finset ℕ := (insert 68071 t182)
def t538 : Finset ℕ := (insert 52321 t352)
def t539 : Finset ℕ := (insert 52321 t353)
def t540 : Finset ℕ := (insert 52321 t354)
def t541 : Finset ℕ := (insert 52321 t355)
def t542 : Finset ℕ := (insert 68071 t201)
def t543 : Finset ℕ := (insert 68071 t200)
def t544 : Finset ℕ := (insert 68071 t202)
def t545 : Finset ℕ := (insert 68071 t199)
def t546 : Finset ℕ := (insert 50383 t360)
def t547 : Finset ℕ := (insert 50383 t204)
def t548 : Finset ℕ := (insert 68071 t204)
def t549 : Finset ℕ := (insert 50383 t363)
def t550 : Finset ℕ := (insert 50383 t203)
def t551 : Finset ℕ := (insert 68071 t203)
def t552 : Finset ℕ := (insert 50383 t366)
def t553 : Finset ℕ := (insert 50383 t205)
def t554 : Finset ℕ := (insert 68071 t205)
def t555 : Finset ℕ := (insert 50383 t369)
def t556 : Finset ℕ := (insert 50383 t198)
def t557 : Finset ℕ := (insert 68071 t198)
def t558 : Finset ℕ := (insert 52321 t373)
def t559 : Finset ℕ := (insert 52321 t372)
def t560 : Finset ℕ := (insert 55207 t208)
def t561 : Finset ℕ := (insert 68071 t208)
def t562 : Finset ℕ := (insert 52321 t376)
def t563 : Finset ℕ := (insert 52321 t375)
def t564 : Finset ℕ := (insert 55207 t207)
def t565 : Finset ℕ := (insert 68071 t207)
def t566 : Finset ℕ := (insert 52321 t379)
def t567 : Finset ℕ := (insert 52321 t378)
def t568 : Finset ℕ := (insert 55207 t209)
def t569 : Finset ℕ := (insert 68071 t209)
def t570 : Finset ℕ := (insert 52321 t382)
def t571 : Finset ℕ := (insert 52321 t381)
def t572 : Finset ℕ := (insert 50383 t384)
def t573 : Finset ℕ := (insert 55207 t384)
def t574 : Finset ℕ := (insert 52321 t387)
def t575 : Finset ℕ := (insert 50383 t386)
def t576 : Finset ℕ := (insert 52321 (insert 50383 t386))
def t577 : Finset ℕ := (insert 52321 t386)
def t578 : Finset ℕ := (insert 50383 t211)
def t579 : Finset ℕ := (insert 55207 t211)
def t580 : Finset ℕ := (insert 68071 t211)
def t581 : Finset ℕ := (insert 50383 t389)
def t582 : Finset ℕ := (insert 55207 t389)
def t583 : Finset ℕ := (insert 52321 t392)
def t584 : Finset ℕ := (insert 50383 t391)
def t585 : Finset ℕ := (insert 52321 (insert 50383 t391))
def t586 : Finset ℕ := (insert 52321 t391)
def t587 : Finset ℕ := (insert 50383 t210)
def t588 : Finset ℕ := (insert 55207 t210)
def t589 : Finset ℕ := (insert 68071 t210)
def t590 : Finset ℕ := (insert 50383 t394)
def t591 : Finset ℕ := (insert 55207 t394)
def t592 : Finset ℕ := (insert 52321 t397)
def t593 : Finset ℕ := (insert 50383 t396)
def t594 : Finset ℕ := (insert 52321 (insert 50383 t396))
def t595 : Finset ℕ := (insert 52321 t396)
def t596 : Finset ℕ := (insert 50383 t212)
def t597 : Finset ℕ := (insert 55207 t212)
def t598 : Finset ℕ := (insert 68071 t212)
def t599 : Finset ℕ := (insert 52321 t402)
def t600 : Finset ℕ := (insert 50383 t215)
def t601 : Finset ℕ := (insert 68071 t215)
def t602 : Finset ℕ := (insert 52321 t407)
def t603 : Finset ℕ := (insert 52321 (insert 50383 t406))
def t604 : Finset ℕ := (insert 52321 t406)
def t605 : Finset ℕ := (insert 52321 t438)
def t606 : Finset ℕ := (insert 52321 t439)
def t607 : Finset ℕ := (insert 52321 t443)
def t608 : Finset ℕ := (insert 52321 t442)
def t609 : Finset ℕ := (insert 50263 t239)
def t610 : Finset ℕ := (insert 52321 t446)
def t611 : Finset ℕ := (insert 52321 t445)
def t612 : Finset ℕ := (insert 50263 t228)
def t613 : Finset ℕ := (insert 52321 t451)
def t614 : Finset ℕ := (insert 52321 t453)
def t615 : Finset ℕ := (insert 52321 t463)
def t616 : Finset ℕ := (insert 52321 t462)
def t617 : Finset ℕ := (insert 50263 t255)
def t618 : Finset ℕ := (insert 52321 t466)
def t619 : Finset ℕ := (insert 52321 t471)
def t620 : Finset ℕ := (insert 52321 t470)
def t621 : Finset ℕ := (insert 131071 t185)
def t622 : Finset ℕ := (insert 131071 t337)
def t623 : Finset ℕ := (insert 131071 t504)
def t624 : Finset ℕ := (insert 131071 t505)
def t625 : Finset ℕ := (insert 131071 t184)
def t626 : Finset ℕ := (insert 131071 t338)
def t627 : Finset ℕ := (insert 131071 t506)
def t628 : Finset ℕ := (insert 131071 t507)
def t629 : Finset ℕ := (insert 131071 t186)
def t630 : Finset ℕ := (insert 131071 t339)
def t631 : Finset ℕ := (insert 131071 t508)
def t632 : Finset ℕ := (insert 131071 t509)
def t633 : Finset ℕ := (insert 131071 t183)
def t634 : Finset ℕ := (insert 131071 t510)
def t635 : Finset ℕ := (insert 131071 t341)
def t636 : Finset ℕ := (insert 131071 t512)
def t637 : Finset ℕ := (insert 131071 t511)
def t638 : Finset ℕ := (insert 131071 t513)
def t639 : Finset ℕ := (insert 131071 t340)
def t640 : Finset ℕ := (insert 131071 t342)
def t641 : Finset ℕ := (insert 131071 t514)
def t642 : Finset ℕ := (insert 131071 t515)
def t643 : Finset ℕ := (insert 131071 t516)
def t644 : Finset ℕ := (insert 131071 t188)
def t645 : Finset ℕ := (insert 131071 t517)
def t646 : Finset ℕ := (insert 131071 t344)
def t647 : Finset ℕ := (insert 131071 t519)
def t648 : Finset ℕ := (insert 131071 t518)
def t649 : Finset ℕ := (insert 131071 t520)
def t650 : Finset ℕ := (insert 131071 t343)
def t651 : Finset ℕ := (insert 131071 t345)
def t652 : Finset ℕ := (insert 131071 t521)
def t653 : Finset ℕ := (insert 131071 t522)
def t654 : Finset ℕ := (insert 131071 t523)
def t655 : Finset ℕ := (insert 131071 t187)
def t656 : Finset ℕ := (insert 131071 t524)
def t657 : Finset ℕ := (insert 131071 t347)
def t658 : Finset ℕ := (insert 131071 t526)
def t659 : Finset ℕ := (insert 131071 t525)
def t660 : Finset ℕ := (insert 131071 t527)
def t661 : Finset ℕ := (insert 131071 t346)
def t662 : Finset ℕ := (insert 131071 t348)
def t663 : Finset ℕ := (insert 131071 t528)
def t664 : Finset ℕ := (insert 131071 t529)
def t665 : Finset ℕ := (insert 131071 t530)
def t666 : Finset ℕ := (insert 131071 t189)
def t667 : Finset ℕ := (insert 131071 t531)
def t668 : Finset ℕ := (insert 131071 t193)
def t669 : Finset ℕ := (insert 131071 t192)
def t670 : Finset ℕ := (insert 131071 t194)
def t671 : Finset ℕ := (insert 131071 t191)
def t672 : Finset ℕ := (insert 131071 t538)
def t673 : Finset ℕ := (insert 131071 t352)
def t674 : Finset ℕ := (insert 131071 t196)
def t675 : Finset ℕ := (insert 131071 t539)
def t676 : Finset ℕ := (insert 131071 t353)
def t677 : Finset ℕ := (insert 131071 t540)
def t678 : Finset ℕ := (insert 131071 t354)
def t679 : Finset ℕ := (insert 131071 t356)
def t680 : Finset ℕ := (insert 131071 t542)
def t681 : Finset ℕ := (insert 131071 t201)
def t682 : Finset ℕ := (insert 131071 t357)
def t683 : Finset ℕ := (insert 131071 t543)
def t684 : Finset ℕ := (insert 131071 t200)
def t685 : Finset ℕ := (insert 131071 t358)
def t686 : Finset ℕ := (insert 131071 t544)
def t687 : Finset ℕ := (insert 131071 t202)
def t688 : Finset ℕ := (insert 131071 t359)
def t689 : Finset ℕ := (insert 131071 t361)
def t690 : Finset ℕ := (insert 131071 t546)
def t691 : Finset ℕ := (insert 131071 t360)
def t692 : Finset ℕ := (insert 74167 t362)
def t693 : Finset ℕ := (insert 131071 (insert 74167 t362))
def t694 : Finset ℕ := (insert 131071 t362)
def t695 : Finset ℕ := (insert 74167 t547)
def t696 : Finset ℕ := (insert 131071 (insert 74167 t547))
def t697 : Finset ℕ := (insert 131071 t547)
def t698 : Finset ℕ := (insert 131071 t548)
def t699 : Finset ℕ := (insert 74167 t204)
def t700 : Finset ℕ := (insert 131071 (insert 74167 t204))
def t701 : Finset ℕ := (insert 131071 t204)
def t702 : Finset ℕ := (insert 131071 t364)
def t703 : Finset ℕ := (insert 131071 t549)
def t704 : Finset ℕ := (insert 131071 t363)
def t705 : Finset ℕ := (insert 131071 (insert 74167 t365))
def t706 : Finset ℕ := (insert 131071 t365)
def t707 : Finset ℕ := (insert 131071 t367)
def t708 : Finset ℕ := (insert 131071 t552)
def t709 : Finset ℕ := (insert 131071 t366)
def t710 : Finset ℕ := (insert 131071 (insert 74167 t368))
def t711 : Finset ℕ := (insert 131071 t368)
def t712 : Finset ℕ := (insert 131071 t558)
def t713 : Finset ℕ := (insert 131071 t373)
def t714 : Finset ℕ := (insert 131071 t559)
def t715 : Finset ℕ := (insert 131071 t372)
def t716 : Finset ℕ := (insert 131071 t374)
def t717 : Finset ℕ := (insert 131071 t560)
def t718 : Finset ℕ := (insert 131071 t561)
def t719 : Finset ℕ := (insert 131071 t208)
def t720 : Finset ℕ := (insert 131071 t562)
def t721 : Finset ℕ := (insert 131071 t376)
def t722 : Finset ℕ := (insert 131071 t563)
def t723 : Finset ℕ := (insert 131071 t566)
def t724 : Finset ℕ := (insert 131071 t379)
def t725 : Finset ℕ := (insert 131071 t567)
def t726 : Finset ℕ := (insert 131071 t385)
def t727 : Finset ℕ := (insert 131071 t572)
def t728 : Finset ℕ := (insert 131071 t573)
def t729 : Finset ℕ := (insert 131071 t384)
def t730 : Finset ℕ := (insert 131071 t574)
def t731 : Finset ℕ := (insert 131071 t387)
def t732 : Finset ℕ := (insert 131071 t576)
def t733 : Finset ℕ := (insert 131071 t577)
def t734 : Finset ℕ := (insert 131071 t231)
def t735 : Finset ℕ := (insert 131071 t230)
def t736 : Finset ℕ := (insert 131071 t605)
def t737 : Finset ℕ := (insert 131071 t438)
def t738 : Finset ℕ := (insert 131071 t232)
def t739 : Finset ℕ := (insert 131071 t606)
def t740 : Finset ℕ := (insert 131071 t235)
def t741 : Finset ℕ := (insert 131071 t234)
def t742 : Finset ℕ := (insert 131071 t440)
def t743 : Finset ℕ := (insert 131071 t236)
def t744 : Finset ℕ := (insert 131071 t441)
def t745 : Finset ℕ := (insert 131071 t238)
def t746 : Finset ℕ := (insert 131071 t607)
def t747 : Finset ℕ := (insert 131071 t443)
def t748 : Finset ℕ := (insert 131071 t608)
def t749 : Finset ℕ := (insert 131071 t448)
def t750 : Finset ℕ := (insert 131071 (insert 74167 t242))
def t751 : Finset ℕ := (insert 131071 t242)
def t752 : Finset ℕ := (insert 131071 t247)
def t753 : Finset ℕ := (insert 131071 t454)
def t754 : Finset ℕ := (insert 131071 t457)
def t755 : Finset ℕ := (insert 272287 t621)
def t756 : Finset ℕ := (insert 272287 t185)
def t757 : Finset ℕ := (insert 262111 t622)
def t758 : Finset ℕ := (insert 274423 (insert 262111 t622))
def t759 : Finset ℕ := (insert 274423 t622)
def t760 : Finset ℕ := (insert 262111 t337)
def t761 : Finset ℕ := (insert 274423 (insert 262111 t337))
def t762 : Finset ℕ := (insert 274423 t337)
def t763 : Finset ℕ := (insert 262111 t623)
def t764 : Finset ℕ := (insert 262111 t504)
def t765 : Finset ℕ := (insert 262111 t624)
def t766 : Finset ℕ := (insert 262111 t505)
def t767 : Finset ℕ := (insert 262111 t625)
def t768 : Finset ℕ := (insert 272287 (insert 262111 t625))
def t769 : Finset ℕ := (insert 272287 t625)
def t770 : Finset ℕ := (insert 249727 t626)
def t771 : Finset ℕ := (insert 274423 (insert 249727 t626))
def t772 : Finset ℕ := (insert 274423 t626)
def t773 : Finset ℕ := (insert 249727 t338)
def t774 : Finset ℕ := (insert 274423 (insert 249727 t338))
def t775 : Finset ℕ := (insert 274423 t338)
def t776 : Finset ℕ := (insert 249727 t627)
def t777 : Finset ℕ := (insert 249727 t506)
def t778 : Finset ℕ := (insert 249727 t628)
def t779 : Finset ℕ := (insert 249727 t507)
def t780 : Finset ℕ := (insert 249727 t629)
def t781 : Finset ℕ := (insert 272287 (insert 249727 t629))
def t782 : Finset ℕ := (insert 261433 t629)
def t783 : Finset ℕ := (insert 272287 t629)
def t784 : Finset ℕ := (insert 274423 t510)
def t785 : Finset ℕ := (insert 274423 t635)
def t786 : Finset ℕ := (insert 274423 t341)
def t787 : Finset ℕ := (insert 210943 t640)
def t788 : Finset ℕ := (insert 274423 (insert 210943 t640))
def t789 : Finset ℕ := (insert 274423 t640)
def t790 : Finset ℕ := (insert 210943 t342)
def t791 : Finset ℕ := (insert 274423 (insert 210943 t342))
def t792 : Finset ℕ := (insert 274423 t342)
def t793 : Finset ℕ := (insert 210943 t641)
def t794 : Finset ℕ := (insert 210943 t643)
def t795 : Finset ℕ := (insert 262111 t645)
def t796 : Finset ℕ := (insert 274423 (insert 262111 t645))
def t797 : Finset ℕ := (insert 274423 t645)
def t798 : Finset ℕ := (insert 274423 (insert 262111 t517))
def t799 : Finset ℕ := (insert 249727 t656)
def t800 : Finset ℕ := (insert 274423 (insert 249727 t656))
def t801 : Finset ℕ := (insert 274423 t656)
def t802 : Finset ℕ := (insert 274423 (insert 249727 t524))
def t803 : Finset ℕ := (insert 274423 t679)
def t804 : Finset ℕ := (insert 274423 t356)
def t805 : Finset ℕ := (insert 272287 t681)
def t806 : Finset ℕ := (insert 272287 t201)
def t807 : Finset ℕ := (insert 274423 (insert 262111 t682))
def t808 : Finset ℕ := (insert 274423 t689)
def t809 : Finset ℕ := (insert 274423 t361)
def t810 : Finset ℕ := (insert 274423 (insert 149503 t694))
def t811 : Finset ℕ := (insert 274423 t712)
def t812 : Finset ℕ := (insert 274423 t558)
def t813 : Finset ℕ := (insert 274423 t713)
def t814 : Finset ℕ := (insert 499423 t503)
def t815 : Finset ℕ := (insert 524287 (insert 499423 t503))
def t816 : Finset ℕ := (insert 524287 t503)
def t817 : Finset ℕ := (insert 499423 t755)
def t818 : Finset ℕ := (insert 524287 (insert 499423 t755))
def t819 : Finset ℕ := (insert 524287 t755)
def t820 : Finset ℕ := (insert 499423 t621)
def t821 : Finset ℕ := (insert 524287 (insert 499423 t621))
def t822 : Finset ℕ := (insert 524287 t621)
def t823 : Finset ℕ := (insert 499423 t756)
def t824 : Finset ℕ := (insert 524287 (insert 499423 t756))
def t825 : Finset ℕ := (insert 524287 t756)
def t826 : Finset ℕ := (insert 499423 t185)
def t827 : Finset ℕ := (insert 524287 (insert 499423 t185))
def t828 : Finset ℕ := (insert 524287 t185)
def t829 : Finset ℕ := (insert 499423 t758)
def t830 : Finset ℕ := (insert 524221 (insert 499423 t758))
def t831 : Finset ℕ := (insert 524287 (insert 524221 (insert 499423 t758)))
def t832 : Finset ℕ := (insert 524287 (insert 499423 t758))
def t833 : Finset ℕ := (insert 524221 t758)
def t834 : Finset ℕ := (insert 524287 (insert 524221 t758))
def t835 : Finset ℕ := (insert 524287 t758)
def t836 : Finset ℕ := (insert 499423 t757)
def t837 : Finset ℕ := (insert 524221 (insert 499423 t757))
def t838 : Finset ℕ := (insert 524287 (insert 524221 (insert 499423 t757)))
def t839 : Finset ℕ := (insert 524287 (insert 499423 t757))
def t840 : Finset ℕ := (insert 524221 t757)
def t841 : Finset ℕ := (insert 524287 (insert 524221 t757))
def t842 : Finset ℕ := (insert 524287 t757)
def t843 : Finset ℕ := (insert 499423 t759)
def t844 : Finset ℕ := (insert 524287 (insert 499423 t759))
def t845 : Finset ℕ := (insert 524287 t759)
def t846 : Finset ℕ := (insert 524287 (insert 499423 t622))
def t847 : Finset ℕ := (insert 524287 t622)
def t848 : Finset ℕ := (insert 524287 (insert 524221 (insert 499423 t761)))
def t849 : Finset ℕ := (insert 524287 t771)
def t850 : Finset ℕ := (insert 524287 t770)
def t851 : Finset ℕ := (insert 524287 (insert 366787 t772))
def t852 : Finset ℕ := (insert 524287 t772)
def t853 : Finset ℕ := (insert 499423 t784)
def t854 : Finset ℕ := (insert 524287 (insert 499423 t784))
def t855 : Finset ℕ := (insert 524287 t784)
def t856 : Finset ℕ := (insert 499423 t510)
def t857 : Finset ℕ := (insert 524287 (insert 499423 t510))
def t858 : Finset ℕ := (insert 524287 t510)
def t859 : Finset ℕ := (insert 499423 t785)
def t860 : Finset ℕ := (insert 524287 (insert 499423 t785))
def t861 : Finset ℕ := (insert 524287 t785)
def t862 : Finset ℕ := (insert 499423 t635)
def t863 : Finset ℕ := (insert 524287 (insert 499423 t635))
def t864 : Finset ℕ := (insert 524287 t635)
def t865 : Finset ℕ := (insert 499423 t786)
def t866 : Finset ℕ := (insert 524287 (insert 499423 t786))
def t867 : Finset ℕ := (insert 524287 t786)
def t868 : Finset ℕ := (insert 499423 t341)
def t869 : Finset ℕ := (insert 524287 (insert 499423 t341))
def t870 : Finset ℕ := (insert 524287 t341)
def t871 : Finset ℕ := (insert 403063 t636)
def t872 : Finset ℕ := (insert 499423 (insert 403063 t636))
def t873 : Finset ℕ := (insert 524287 (insert 499423 (insert 403063 t636)))
def t874 : Finset ℕ := (insert 524287 (insert 403063 t636))
def t875 : Finset ℕ := (insert 499423 t636)
def t876 : Finset ℕ := (insert 524287 (insert 499423 t636))
def t877 : Finset ℕ := (insert 524287 t636)
def t878 : Finset ℕ := (insert 403063 t512)
def t879 : Finset ℕ := (insert 499423 (insert 403063 t512))
def t880 : Finset ℕ := (insert 524287 (insert 499423 (insert 403063 t512)))
def t881 : Finset ℕ := (insert 524287 (insert 403063 t512))
def t882 : Finset ℕ := (insert 499423 t512)
def t883 : Finset ℕ := (insert 524287 (insert 499423 t512))
def t884 : Finset ℕ := (insert 524287 t512)
def t885 : Finset ℕ := (insert 403063 t637)
def t886 : Finset ℕ := (insert 499423 (insert 403063 t637))
def t887 : Finset ℕ := (insert 524287 (insert 499423 (insert 403063 t637)))
def t888 : Finset ℕ := (insert 524287 (insert 403063 t637))
def t889 : Finset ℕ := (insert 499423 t637)
def t890 : Finset ℕ := (insert 524287 (insert 499423 t637))
def t891 : Finset ℕ := (insert 524287 t637)
def t892 : Finset ℕ := (insert 524287 (insert 499423 (insert 403063 t511)))
def t893 : Finset ℕ := (insert 499423 t638)
def t894 : Finset ℕ := (insert 524287 (insert 499423 t638))
def t895 : Finset ℕ := (insert 524287 t638)
def t896 : Finset ℕ := (insert 524287 (insert 499423 t513))
def t897 : Finset ℕ := (insert 524287 t513)
def t898 : Finset ℕ := (insert 499423 t668)
def t899 : Finset ℕ := (insert 524287 (insert 499423 t668))
def t900 : Finset ℕ := (insert 524287 t668)
def t901 : Finset ℕ := (insert 499423 t193)
def t902 : Finset ℕ := (insert 524287 (insert 499423 t193))
def t903 : Finset ℕ := (insert 524287 t193)
def t904 : Finset ℕ := (insert 524287 (insert 499423 t672))
def t905 : Finset ℕ := (insert 524287 t672)
def t906 : Finset ℕ := (insert 499423 t803)
def t907 : Finset ℕ := (insert 524287 (insert 499423 t803))
def t908 : Finset ℕ := (insert 524287 t803)
def t909 : Finset ℕ := (insert 499423 t679)
def t910 : Finset ℕ := (insert 524287 (insert 499423 t679))
def t911 : Finset ℕ := (insert 524287 t679)
def t912 : Finset ℕ := (insert 499423 t804)
def t913 : Finset ℕ := (insert 524287 (insert 499423 t804))
def t914 : Finset ℕ := (insert 524287 t804)
def t915 : Finset ℕ := (insert 499423 t356)
def t916 : Finset ℕ := (insert 524287 (insert 499423 t356))
def t917 : Finset ℕ := (insert 524287 t356)
def t918 : Finset ℕ := (insert 499423 t680)
def t919 : Finset ℕ := (insert 524287 (insert 499423 t680))
def t920 : Finset ℕ := (insert 524287 t680)
def t921 : Finset ℕ := (insert 499423 t808)
def t922 : Finset ℕ := (insert 524287 (insert 499423 t808))
def t923 : Finset ℕ := (insert 524287 t808)
def t924 : Finset ℕ := (insert 499423 t689)
def t925 : Finset ℕ := (insert 524287 (insert 499423 t689))
def t926 : Finset ℕ := (insert 524287 t689)
def t927 : Finset ℕ := (insert 524287 (insert 499423 t809))
def t928 : Finset ℕ := (insert 499423 t811)
def t929 : Finset ℕ := (insert 524287 (insert 499423 t811))
def t930 : Finset ℕ := (insert 524287 t811)
def t931 : Finset ℕ := (insert 524287 (insert 499423 t712))
def t932 : Finset ℕ := (insert 524287 t712)
def t933 : Finset ℕ := (insert 524287 t734)
def t934 : Finset ℕ := (insert 770047 t814)
def t935 : Finset ℕ := (insert 770047 t816)
def t936 : Finset ℕ := (insert 1048573 (insert 770047 t816))
def t937 : Finset ℕ := (insert 1048573 t816)
def t938 : Finset ℕ := (insert 770047 t503)
def t939 : Finset ℕ := (insert 770047 t818)
def t940 : Finset ℕ := (insert 1048573 (insert 770047 t818))
def t941 : Finset ℕ := (insert 1048573 t818)
def t942 : Finset ℕ := (insert 770047 t817)
def t943 : Finset ℕ := (insert 770047 t819)
def t944 : Finset ℕ := (insert 1048573 (insert 770047 t819))
def t945 : Finset ℕ := (insert 1048573 t819)
def t946 : Finset ℕ := (insert 770047 t755)
def t947 : Finset ℕ := (insert 770047 t821)
def t948 : Finset ℕ := (insert 1048573 (insert 770047 t821))
def t949 : Finset ℕ := (insert 1048573 t821)
def t950 : Finset ℕ := (insert 770047 t820)
def t951 : Finset ℕ := (insert 770047 t822)
def t952 : Finset ℕ := (insert 1048573 (insert 770047 t822))
def t953 : Finset ℕ := (insert 1048573 t822)
def t954 : Finset ℕ := (insert 770047 t621)
def t955 : Finset ℕ := (insert 770047 t824)
def t956 : Finset ℕ := (insert 1048573 (insert 770047 t824))
def t957 : Finset ℕ := (insert 1048573 t824)
def t958 : Finset ℕ := (insert 770047 t823)
def t959 : Finset ℕ := (insert 770047 t825)
def t960 : Finset ℕ := (insert 1048573 (insert 770047 t825))
def t961 : Finset ℕ := (insert 1048573 t825)
def t962 : Finset ℕ := (insert 770047 t756)
def t963 : Finset ℕ := (insert 770047 t827)
def t964 : Finset ℕ := (insert 1048573 (insert 770047 t827))
def t965 : Finset ℕ := (insert 1048573 t827)
def t966 : Finset ℕ := (insert 770047 t826)
def t967 : Finset ℕ := (insert 770047 t828)
def t968 : Finset ℕ := (insert 1048573 (insert 770047 t828))
def t969 : Finset ℕ := (insert 1048573 t828)
def t970 : Finset ℕ := (insert 770047 t185)
def t971 : Finset ℕ := (insert 1048573 t854)
def t972 : Finset ℕ := (insert 770047 t853)
def t973 : Finset ℕ := (insert 770047 t855)
def t974 : Finset ℕ := (insert 1048573 (insert 770047 t855))
def t975 : Finset ℕ := (insert 1048573 t855)
def t976 : Finset ℕ := (insert 770047 t784)
def t977 : Finset ℕ := (insert 770047 t857)
def t978 : Finset ℕ := (insert 1048573 (insert 770047 t857))
def t979 : Finset ℕ := (insert 1048573 t857)
def t980 : Finset ℕ := (insert 770047 t856)
def t981 : Finset ℕ := (insert 770047 t858)
def t982 : Finset ℕ := (insert 1048573 (insert 770047 t858))
def t983 : Finset ℕ := (insert 1048573 t858)
def t984 : Finset ℕ := (insert 770047 t510)
def t985 : Finset ℕ := (insert 770047 t860)
def t986 : Finset ℕ := (insert 1048573 (insert 770047 t860))
def t987 : Finset ℕ := (insert 1048573 t860)
def t988 : Finset ℕ := (insert 770047 t859)
def t989 : Finset ℕ := (insert 770047 t861)
def t990 : Finset ℕ := (insert 1048573 (insert 770047 t861))
def t991 : Finset ℕ := (insert 1048573 t861)
def t992 : Finset ℕ := (insert 770047 t785)
def t993 : Finset ℕ := (insert 770047 t863)
def t994 : Finset ℕ := (insert 1048573 (insert 770047 t863))
def t995 : Finset ℕ := (insert 1048573 t863)
def t996 : Finset ℕ := (insert 770047 t862)
def t997 : Finset ℕ := (insert 770047 t864)
def t998 : Finset ℕ := (insert 1048573 (insert 770047 t864))
def t999 : Finset ℕ := (insert 1048573 t864)
def t1000 : Finset ℕ := (insert 1048573 (insert 770047 t866))
def t1001 : Finset ℕ := (insert 1048573 t873)
def t1002 : Finset ℕ := (insert 1048573 t874)
def t1003 : Finset ℕ := (insert 1048573 t876)
def t1004 : Finset ℕ := (insert 1048573 t877)
def t1005 : Finset ℕ := (insert 1048573 t880)
def t1006 : Finset ℕ := (insert 1048573 t881)
def t1007 : Finset ℕ := (insert 1048573 t883)
def t1008 : Finset ℕ := (insert 1048573 t884)
def t1009 : Finset ℕ := (insert 770047 t899)
def t1010 : Finset ℕ := (insert 1048573 (insert 770047 t899))
def t1011 : Finset ℕ := (insert 1048573 t899)
def t1012 : Finset ℕ := (insert 770047 t898)
def t1013 : Finset ℕ := (insert 770047 t900)
def t1014 : Finset ℕ := (insert 1048573 (insert 770047 t900))
def t1015 : Finset ℕ := (insert 1048573 t900)
def t1016 : Finset ℕ := (insert 770047 t668)
def t1017 : Finset ℕ := (insert 1048573 (insert 770047 t902))
def t1018 : Finset ℕ := (insert 1048573 t907)
def t1019 : Finset ℕ := (insert 1048573 t908)
def t1020 : Finset ℕ := (insert 1048573 t910)
def t1021 : Finset ℕ := (insert 1048573 t911)
def t1022 : Finset ℕ := (insert 1048573 t913)
def t1023 : Finset ℕ := (insert 1048573 t914)
def t1024 : Finset ℕ := (insert 1756483 t815)
def t1025 : Finset ℕ := (insert 2178271 t815)
def t1026 : Finset ℕ := (insert 2178271 t934)
def t1027 : Finset ℕ := (insert 1756483 t814)
def t1028 : Finset ℕ := (insert 2178271 (insert 1756483 t814))
def t1029 : Finset ℕ := (insert 2178271 t814)
def t1030 : Finset ℕ := (insert 2178271 t936)
def t1031 : Finset ℕ := (insert 2178271 t935)
def t1032 : Finset ℕ := (insert 1756483 t937)
def t1033 : Finset ℕ := (insert 2178271 (insert 1756483 t937))
def t1034 : Finset ℕ := (insert 2178271 t937)
def t1035 : Finset ℕ := (insert 1756483 t816)
def t1036 : Finset ℕ := (insert 2178271 (insert 1756483 t816))
def t1037 : Finset ℕ := (insert 2178271 t816)
def t1038 : Finset ℕ := (insert 2178271 t938)
def t1039 : Finset ℕ := (insert 1756483 t503)
def t1040 : Finset ℕ := (insert 2178271 (insert 1756483 t503))
def t1041 : Finset ℕ := (insert 2178271 t503)
def t1042 : Finset ℕ := (insert 1756483 t941)
def t1043 : Finset ℕ := (insert 1756483 t818)
def t1044 : Finset ℕ := (insert 1756483 t817)
def t1045 : Finset ℕ := (insert 1756483 t945)
def t1046 : Finset ℕ := (insert 1756483 t819)
def t1047 : Finset ℕ := (insert 1756483 t755)
def t1048 : Finset ℕ := (insert 1251961 t948)
def t1049 : Finset ℕ := (insert 1251961 t947)
def t1050 : Finset ℕ := (insert 1251961 t949)
def t1051 : Finset ℕ := (insert 1599691 t949)
def t1052 : Finset ℕ := (insert 1756483 t949)
def t1053 : Finset ℕ := (insert 1251961 t821)
def t1054 : Finset ℕ := (insert 1599691 t821)
def t1055 : Finset ℕ := (insert 1756483 t821)
def t1056 : Finset ℕ := (insert 1251961 t950)
def t1057 : Finset ℕ := (insert 1251961 t820)
def t1058 : Finset ℕ := (insert 1251961 t952)
def t1059 : Finset ℕ := (insert 2091337 t952)
def t1060 : Finset ℕ := (insert 1251961 t951)
def t1061 : Finset ℕ := (insert 2091337 t951)
def t1062 : Finset ℕ := (insert 1251961 t953)
def t1063 : Finset ℕ := (insert 1599691 t953)
def t1064 : Finset ℕ := (insert 1756483 t953)
def t1065 : Finset ℕ := (insert 2091337 (insert 1756483 t953))
def t1066 : Finset ℕ := (insert 2091337 t953)
def t1067 : Finset ℕ := (insert 1251961 t822)
def t1068 : Finset ℕ := (insert 1756483 t822)
def t1069 : Finset ℕ := (insert 2091337 (insert 1756483 t822))
def t1070 : Finset ℕ := (insert 2091337 t822)
def t1071 : Finset ℕ := (insert 1674271 t634)
def t1072 : Finset ℕ := (insert 1756483 t634)
def t1073 : Finset ℕ := (insert 1674271 t854)
def t1074 : Finset ℕ := (insert 2195383 (insert 1674271 t854))
def t1075 : Finset ℕ := (insert 1756483 t854)
def t1076 : Finset ℕ := (insert 2195383 (insert 1756483 t854))
def t1077 : Finset ℕ := (insert 2195383 t854)
def t1078 : Finset ℕ := (insert 1674271 t972)
def t1079 : Finset ℕ := (insert 2195383 (insert 1674271 t972))
def t1080 : Finset ℕ := (insert 2195383 t972)
def t1081 : Finset ℕ := (insert 1674271 t853)
def t1082 : Finset ℕ := (insert 1756483 (insert 1674271 t853))
def t1083 : Finset ℕ := (insert 2195383 (insert 1756483 (insert 1674271 t853)))
def t1084 : Finset ℕ := (insert 2195383 (insert 1674271 t853))
def t1085 : Finset ℕ := (insert 1756483 t853)
def t1086 : Finset ℕ := (insert 2195383 (insert 1756483 t853))
def t1087 : Finset ℕ := (insert 2195383 t853)
def t1088 : Finset ℕ := (insert 1674271 t974)
def t1089 : Finset ℕ := (insert 2195383 t974)
def t1090 : Finset ℕ := (insert 1674271 t973)
def t1091 : Finset ℕ := (insert 2195383 (insert 1674271 t973))
def t1092 : Finset ℕ := (insert 2195383 t973)
def t1093 : Finset ℕ := (insert 1674271 t975)
def t1094 : Finset ℕ := (insert 1756483 (insert 1674271 t975))
def t1095 : Finset ℕ := (insert 2195383 (insert 1756483 (insert 1674271 t975)))
def t1096 : Finset ℕ := (insert 2195383 (insert 1674271 t975))
def t1097 : Finset ℕ := (insert 1756483 t975)
def t1098 : Finset ℕ := (insert 2195383 (insert 1756483 t975))
def t1099 : Finset ℕ := (insert 2195383 t975)
def t1100 : Finset ℕ := (insert 1674271 t855)
def t1101 : Finset ℕ := (insert 1756483 (insert 1674271 t855))
def t1102 : Finset ℕ := (insert 2195383 (insert 1756483 (insert 1674271 t855)))
def t1103 : Finset ℕ := (insert 2195383 (insert 1674271 t855))
def t1104 : Finset ℕ := (insert 1756483 t855)
def t1105 : Finset ℕ := (insert 2195383 (insert 1756483 t855))
def t1106 : Finset ℕ := (insert 2195383 t855)
def t1107 : Finset ℕ := (insert 1674271 t976)
def t1108 : Finset ℕ := (insert 2195383 (insert 1674271 t976))
def t1109 : Finset ℕ := (insert 2195383 t976)
def t1110 : Finset ℕ := (insert 1674271 t784)
def t1111 : Finset ℕ := (insert 1756483 (insert 1674271 t784))
def t1112 : Finset ℕ := (insert 2195383 (insert 1756483 (insert 1674271 t784)))
def t1113 : Finset ℕ := (insert 2195383 (insert 1674271 t784))
def t1114 : Finset ℕ := (insert 1756483 t784)
def t1115 : Finset ℕ := (insert 2195383 (insert 1756483 t784))
def t1116 : Finset ℕ := (insert 2195383 t784)
def t1117 : Finset ℕ := (insert 1674271 t978)
def t1118 : Finset ℕ := (insert 1674271 t977)
def t1119 : Finset ℕ := (insert 1674271 t979)
def t1120 : Finset ℕ := (insert 1756483 (insert 1674271 t979))
def t1121 : Finset ℕ := (insert 1756483 t979)
def t1122 : Finset ℕ := (insert 1674271 t857)
def t1123 : Finset ℕ := (insert 1756483 (insert 1674271 t857))
def t1124 : Finset ℕ := (insert 1756483 t857)
def t1125 : Finset ℕ := (insert 1674271 t980)
def t1126 : Finset ℕ := (insert 1674271 t856)
def t1127 : Finset ℕ := (insert 1756483 (insert 1674271 t856))
def t1128 : Finset ℕ := (insert 1756483 t856)
def t1129 : Finset ℕ := (insert 1674271 t982)
def t1130 : Finset ℕ := (insert 1674271 t981)
def t1131 : Finset ℕ := (insert 1674271 t983)
def t1132 : Finset ℕ := (insert 1756483 (insert 1674271 t983))
def t1133 : Finset ℕ := (insert 1756483 t983)
def t1134 : Finset ℕ := (insert 1674271 t858)
def t1135 : Finset ℕ := (insert 1756483 (insert 1674271 t858))
def t1136 : Finset ℕ := (insert 1756483 t858)
def t1137 : Finset ℕ := (insert 1674271 t984)
def t1138 : Finset ℕ := (insert 1674271 t510)
def t1139 : Finset ℕ := (insert 2195383 t986)
def t1140 : Finset ℕ := (insert 1674271 t1001)
def t1141 : Finset ℕ := (insert 1674271 t873)
def t1142 : Finset ℕ := (insert 1674271 t872)
def t1143 : Finset ℕ := (insert 1674271 t1002)
def t1144 : Finset ℕ := (insert 1674271 t874)
def t1145 : Finset ℕ := (insert 1674271 t871)
def t1146 : Finset ℕ := (insert 1674271 t1003)
def t1147 : Finset ℕ := (insert 1674271 t876)
def t1148 : Finset ℕ := (insert 1674271 t875)
def t1149 : Finset ℕ := (insert 1674271 t1004)
def t1150 : Finset ℕ := (insert 1674271 t877)
def t1151 : Finset ℕ := (insert 2195383 t1018)
def t1152 : Finset ℕ := (insert 2195383 t907)
def t1153 : Finset ℕ := (insert 2195383 t1019)
def t1154 : Finset ℕ := (insert 2478403 t815)
def t1155 : Finset ℕ := (insert 3079627 t815)
def t1156 : Finset ℕ := (insert 2478403 t1029)
def t1157 : Finset ℕ := (insert 3079627 t1029)
def t1158 : Finset ℕ := (insert 2478403 t814)
def t1159 : Finset ℕ := (insert 3079627 t814)
def t1160 : Finset ℕ := (insert 2478403 t1034)
def t1161 : Finset ℕ := (insert 3079627 t1034)
def t1162 : Finset ℕ := (insert 2478403 t937)
def t1163 : Finset ℕ := (insert 3079627 t937)
def t1164 : Finset ℕ := (insert 2478403 t1037)
def t1165 : Finset ℕ := (insert 3079627 t1037)
def t1166 : Finset ℕ := (insert 2478403 t816)
def t1167 : Finset ℕ := (insert 3079627 t816)
def t1168 : Finset ℕ := (insert 4194271 t940)
def t1169 : Finset ℕ := (insert 4194271 t939)
def t1170 : Finset ℕ := (insert 4194271 t1042)
def t1171 : Finset ℕ := (insert 2478403 t941)
def t1172 : Finset ℕ := (insert 4194271 (insert 2478403 t941))
def t1173 : Finset ℕ := (insert 3079627 t941)
def t1174 : Finset ℕ := (insert 4194271 (insert 3079627 t941))
def t1175 : Finset ℕ := (insert 4194271 t941)
def t1176 : Finset ℕ := (insert 4194271 t1043)
def t1177 : Finset ℕ := (insert 2478403 t818)
def t1178 : Finset ℕ := (insert 4194271 (insert 2478403 t818))
def t1179 : Finset ℕ := (insert 3079627 t818)
def t1180 : Finset ℕ := (insert 4194271 (insert 3079627 t818))
def t1181 : Finset ℕ := (insert 4194271 t818)
def t1182 : Finset ℕ := (insert 4194271 t942)
def t1183 : Finset ℕ := (insert 4194271 t944)
def t1184 : Finset ℕ := (insert 4194271 t943)
def t1185 : Finset ℕ := (insert 4194271 t1045)
def t1186 : Finset ℕ := (insert 4194271 t945)
def t1187 : Finset ℕ := (insert 3348481 t1048)
def t1188 : Finset ℕ := (insert 4194271 (insert 3348481 t1048))
def t1189 : Finset ℕ := (insert 4194271 t1048)
def t1190 : Finset ℕ := (insert 4194271 t948)
def t1191 : Finset ℕ := (insert 3079627 t1071)
def t1192 : Finset ℕ := (insert 4194271 t1071)
def t1193 : Finset ℕ := (insert 4194271 t1072)
def t1194 : Finset ℕ := (insert 3079627 t634)
def t1195 : Finset ℕ := (insert 4194271 (insert 3079627 t634))
def t1196 : Finset ℕ := (insert 4194271 t634)
def t1197 : Finset ℕ := (insert 3079627 t1073)
def t1198 : Finset ℕ := (insert 3079627 t1077)
def t1199 : Finset ℕ := (insert 3079627 t854)
def t1200 : Finset ℕ := (insert 3079627 t1084)
def t1201 : Finset ℕ := (insert 3079627 t1081)
def t1202 : Finset ℕ := (insert 3079627 t1087)
def t1203 : Finset ℕ := (insert 3079627 t853)
def t1204 : Finset ℕ := (insert 3079627 t1096)
def t1205 : Finset ℕ := (insert 3079627 t1093)
def t1206 : Finset ℕ := (insert 3079627 t1099)
def t1207 : Finset ℕ := (insert 3079627 t975)
def t1208 : Finset ℕ := (insert 3079627 t1103)
def t1209 : Finset ℕ := (insert 3079627 t1100)
def t1210 : Finset ℕ := (insert 3079627 t1106)
def t1211 : Finset ℕ := (insert 3079627 t855)
def t1212 : Finset ℕ := (insert 3079627 t1119)
def t1213 : Finset ℕ := (insert 3079627 t979)
def t1214 : Finset ℕ := (insert 3079627 t1122)
def t1215 : Finset ℕ := (insert 4194271 t1140)
def t1216 : Finset ℕ := (insert 4194271 t1001)
def t1217 : Finset ℕ := (insert 4194271 t1141)
def t1218 : Finset ℕ := (insert 4194271 t873)
def t1219 : Finset ℕ := (insert 4194271 t1143)
def t1220 : Finset ℕ := (insert 8713087 t1024)
def t1221 : Finset ℕ := (insert 8713087 t1154)
def t1222 : Finset ℕ := (insert 8713087 t1155)
def t1223 : Finset ℕ := (insert 8713087 t815)
def t1224 : Finset ℕ := (insert 8713087 t934)
def t1225 : Finset ℕ := (insert 8713087 t936)
def t1226 : Finset ℕ := (insert 8713087 t935)
def t1227 : Finset ℕ := (insert 8713087 t1032)
def t1228 : Finset ℕ := (insert 8713087 t1162)
def t1229 : Finset ℕ := (insert 8713087 t1163)
def t1230 : Finset ℕ := (insert 8713087 t937)
def t1231 : Finset ℕ := (insert 6697087 t1193)
def t1232 : Finset ℕ := (insert 6697087 t1072)
def t1233 : Finset ℕ := (insert 6697087 t1195)
def t1234 : Finset ℕ := (insert 6697087 t1194)
def t1235 : Finset ℕ := (insert 6697087 t1196)
def t1236 : Finset ℕ := (insert 6697087 t634)
def t1237 : Finset ℕ := (insert 6697087 t971)
def t1238 : Finset ℕ := (insert 6697087 t1075)
def t1239 : Finset ℕ := (insert 6697087 t1198)
def t1240 : Finset ℕ := (insert 6697087 t1077)
def t1241 : Finset ℕ := (insert 6697087 t1199)
def t1242 : Finset ℕ := (insert 6697087 t854)
def t1243 : Finset ℕ := (insert 6697087 t1080)
def t1244 : Finset ℕ := (insert 6697087 t972)
def t1245 : Finset ℕ := (insert 6697087 t1089)
def t1246 : Finset ℕ := (insert 6697087 t974)
def t1247 : Finset ℕ := (insert 6697087 t1092)
def t1248 : Finset ℕ := (insert 6697087 t973)
def t1249 : Finset ℕ := (insert 6697087 t1098)
def t1250 : Finset ℕ := (insert 6697087 t1097)
def t1251 : Finset ℕ := (insert 6697087 t1206)
def t1252 : Finset ℕ := (insert 6697087 t1099)
def t1253 : Finset ℕ := (insert 6697087 t1207)
def t1254 : Finset ℕ := (insert 6697087 t975)
def t1255 : Finset ℕ := (insert 6697087 t1105)
def t1256 : Finset ℕ := (insert 16777183 t1220)
def t1257 : Finset ℕ := (insert 16777183 t1024)
def t1258 : Finset ℕ := (insert 16777183 t1025)
def t1259 : Finset ℕ := (insert 16777183 t1221)
def t1260 : Finset ℕ := (insert 16777183 t1154)
def t1261 : Finset ℕ := (insert 16777183 t1222)
def t1262 : Finset ℕ := (insert 16777183 t1155)
def t1263 : Finset ℕ := (insert 16777183 t1223)
def t1264 : Finset ℕ := (insert 12797347 t815)
def t1265 : Finset ℕ := (insert 16777183 (insert 12797347 t815))
def t1266 : Finset ℕ := (insert 16777183 t815)
def t1267 : Finset ℕ := (insert 16777183 t1031)
def t1268 : Finset ℕ := (insert 16777183 t1074)
def t1269 : Finset ℕ := (insert 16777183 t1197)
def t1270 : Finset ℕ := (insert 16777183 t1073)
def t1271 : Finset ℕ := (insert 16777183 t1076)
def t1272 : Finset ℕ := (insert 16777183 t1238)
def t1273 : Finset ℕ := (insert 16777183 t1075)
def t1274 : Finset ℕ := (insert 16777183 t1239)
def t1275 : Finset ℕ := (insert 16777183 t1198)
def t1276 : Finset ℕ := (insert 16777183 t1240)
def t1277 : Finset ℕ := (insert 16777183 t1077)
def t1278 : Finset ℕ := (insert 16777183 t1241)
def t1279 : Finset ℕ := (insert 16777183 t1199)
def t1280 : Finset ℕ := (insert 16777183 t1242)
def t1281 : Finset ℕ := (insert 16777183 t854)
def t1282 : Finset ℕ := (insert 16777183 t1091)
def t1283 : Finset ℕ := (insert 33548287 t1220)
def t1284 : Finset ℕ := (insert 33548287 t1257)
def t1285 : Finset ℕ := (insert 33548287 t1024)
def t1286 : Finset ℕ := (insert 33548287 t1258)
def t1287 : Finset ℕ := (insert 33548287 t1025)
def t1288 : Finset ℕ := (insert 33548287 t1259)
def t1289 : Finset ℕ := (insert 33548287 t1221)
def t1290 : Finset ℕ := (insert 33548287 t1260)
def t1291 : Finset ℕ := (insert 33548287 t1154)
def t1292 : Finset ℕ := (insert 33548287 t1263)
def t1293 : Finset ℕ := (insert 33548287 t1030)
def t1294 : Finset ℕ := (insert 33548287 t1225)
def t1295 : Finset ℕ := (insert 33548287 t936)
def t1296 : Finset ℕ := (insert 33548287 t1192)
def t1297 : Finset ℕ := (insert 33554167 (insert 33548287 t1192))
def t1298 : Finset ℕ := (insert 33554167 t1192)
def t1299 : Finset ℕ := (insert 33548287 t1071)
def t1300 : Finset ℕ := (insert 33548287 t1231)
def t1301 : Finset ℕ := (insert 33554167 (insert 33548287 t1231))
def t1302 : Finset ℕ := (insert 33554167 t1231)
def t1303 : Finset ℕ := (insert 26788351 t1193)
def t1304 : Finset ℕ := (insert 33548287 (insert 26788351 t1193))
def t1305 : Finset ℕ := (insert 33554167 (insert 33548287 (insert 26788351 t1193)))
def t1306 : Finset ℕ := (insert 33554167 (insert 26788351 t1193))
def t1307 : Finset ℕ := (insert 33548287 t1193)
def t1308 : Finset ℕ := (insert 33554167 (insert 33548287 t1193))
def t1309 : Finset ℕ := (insert 33554167 t1193)
def t1310 : Finset ℕ := (insert 33548287 t1232)
def t1311 : Finset ℕ := (insert 26788351 t1072)
def t1312 : Finset ℕ := (insert 33548287 (insert 26788351 t1072))
def t1313 : Finset ℕ := (insert 33548287 t1072)
def t1314 : Finset ℕ := (insert 33554167 t1233)
def t1315 : Finset ℕ := (insert 26788351 t1195)
def t1316 : Finset ℕ := (insert 33554167 (insert 26788351 t1195))
def t1317 : Finset ℕ := (insert 33554167 t1195)
def t1318 : Finset ℕ := (insert 33548287 t1237)
def t1319 : Finset ℕ := (insert 26788351 t971)
def t1320 : Finset ℕ := (insert 33548287 (insert 26788351 t971))
def t1321 : Finset ℕ := (insert 33548287 t971)
def t1322 : Finset ℕ := (insert 33548287 t1268)
def t1323 : Finset ℕ := (insert 33548287 t1074)
def t1324 : Finset ℕ := (insert 33548287 t1270)
def t1325 : Finset ℕ := (insert 33548287 t1073)
def t1326 : Finset ℕ := (insert 26788351 t1271)
def t1327 : Finset ℕ := (insert 33548287 (insert 26788351 t1271))
def t1328 : Finset ℕ := (insert 33548287 t1271)
def t1329 : Finset ℕ := (insert 26788351 t1076)
def t1330 : Finset ℕ := (insert 33548287 (insert 26788351 t1076))
def t1331 : Finset ℕ := (insert 33548287 t1076)
def t1332 : Finset ℕ := (insert 33548287 t1272)
def t1333 : Finset ℕ := (insert 33548287 t1238)
def t1334 : Finset ℕ := (insert 26788351 t1273)
def t1335 : Finset ℕ := (insert 33548287 (insert 26788351 t1273))
def t1336 : Finset ℕ := (insert 33548287 t1273)
def t1337 : Finset ℕ := (insert 26788351 t1275)
def t1338 : Finset ℕ := (insert 26788351 t1198)
def t1339 : Finset ℕ := (insert 33548287 t1276)
def t1340 : Finset ℕ := (insert 33548287 t1240)
def t1341 : Finset ℕ := (insert 33548287 t1088)
def t1342 : Finset ℕ := (insert 33548287 t1245)
def t1343 : Finset ℕ := (insert 26788351 t1089)
def t1344 : Finset ℕ := (insert 33548287 (insert 26788351 t1089))
def t1345 : Finset ℕ := (insert 33548287 t1089)
def t1346 : Finset ℕ := (insert 63926143 t1283)
def t1347 : Finset ℕ := (insert 63926143 t1220)
def t1348 : Finset ℕ := (insert 63926143 t1284)
def t1349 : Finset ℕ := (insert 63926143 t1257)
def t1350 : Finset ℕ := (insert 63926143 t1285)
def t1351 : Finset ℕ := (insert 63926143 t1024)
def t1352 : Finset ℕ := (insert 63926143 t1286)
def t1353 : Finset ℕ := (insert 63926143 t1258)
def t1354 : Finset ℕ := (insert 63926143 t1287)
def t1355 : Finset ℕ := (insert 63926143 t1025)
def t1356 : Finset ℕ := (insert 63926143 t1288)
def t1357 : Finset ℕ := (insert 63926143 t1259)
def t1358 : Finset ℕ := (insert 63926143 t1289)
def t1359 : Finset ℕ := (insert 63926143 t1221)
def t1360 : Finset ℕ := (insert 63926143 t1290)
def t1361 : Finset ℕ := (insert 63926143 t1261)
def t1362 : Finset ℕ := (insert 67108351 t1191)
def t1363 : Finset ℕ := (insert 63926143 t1318)
def t1364 : Finset ℕ := (insert 63926143 t1237)
def t1365 : Finset ℕ := (insert 63926143 t1320)
def t1366 : Finset ℕ := (insert 63926143 t1319)
def t1367 : Finset ℕ := (insert 63926143 t1321)
def t1368 : Finset ℕ := (insert 63926143 t971)
def t1369 : Finset ℕ := (insert 63926143 t1322)
def t1370 : Finset ℕ := (insert 63926143 t1268)
def t1371 : Finset ℕ := (insert 63926143 t1323)
def t1372 : Finset ℕ := (insert 63926143 t1074)
def t1373 : Finset ℕ := (insert 63926143 t1269)
def t1374 : Finset ℕ := (insert 63926143 t1197)
def t1375 : Finset ℕ := (insert 63926143 t1326)
def t1376 : Finset ℕ := (insert 63926143 t1328)
def t1377 : Finset ℕ := (insert 63926143 t1271)
def t1378 : Finset ℕ := (insert 63926143 t1330)
def t1379 : Finset ℕ := (insert 63926143 t1329)
def t1380 : Finset ℕ := (insert 63926143 t1331)
def t1381 : Finset ℕ := (insert 63926143 t1076)
def t1382 : Finset ℕ := (insert 63926143 t1274)
def t1383 : Finset ℕ := (insert 63926143 t1239)
def t1384 : Finset ℕ := (insert 139409407 t1348)
def t1385 : Finset ℕ := (insert 139409407 t1284)
def t1386 : Finset ℕ := (insert 139409407 t1349)
def t1387 : Finset ℕ := (insert 139409407 t1257)
def t1388 : Finset ℕ := (insert 139409407 t1350)
def t1389 : Finset ℕ := (insert 214306783 t1301)
def t1390 : Finset ℕ := (insert 214306783 t1363)
def t1391 : Finset ℕ := (insert 214306783 t1318)
def t1392 : Finset ℕ := (insert 197096191 t1364)
def t1393 : Finset ℕ := (insert 214306783 (insert 197096191 t1364))
def t1394 : Finset ℕ := (insert 214306783 t1364)
def t1395 : Finset ℕ := (insert 197096191 t1237)
def t1396 : Finset ℕ := (insert 214306783 (insert 197096191 t1237))
def t1397 : Finset ℕ := (insert 214306783 t1237)
def t1398 : Finset ℕ := (insert 197096191 t1370)
def t1399 : Finset ℕ := (insert 197096191 t1268)
def t1400 : Finset ℕ := (insert 306151423 t1293)
def t1401 : Finset ℕ := (insert 306151423 t1390)
def t1402 : Finset ℕ := (insert 306151423 t1363)
def t1403 : Finset ℕ := (insert 306151423 t1391)
def t1404 : Finset ℕ := (insert 306151423 t1318)
def t1405 : Finset ℕ := (insert 306151423 t1393)
def t1406 : Finset ℕ := (insert 306151423 t1394)
def t1407 : Finset ℕ := (insert 306151423 t1322)
def t1408 : Finset ℕ := (insert 306151423 t1398)
def t1409 : Finset ℕ := (insert 306151423 t1370)
def t1410 : Finset ℕ := (insert 2147483647 t1256)
def t1411 : Finset ℕ := (insert 2147477503 t1400)
def t1412 : Finset ℕ := (insert 2147483647 (insert 2147477503 t1400))
def t1413 : Finset ℕ := (insert 2147483647 t1400)
def t1414 : Finset ℕ := (insert 2147483647 (insert 2147477503 (insert 1166529607 t1293)))
def t1415 : Finset ℕ := (insert 2147483647 (insert 1166529607 t1293))
def t1416 : Finset ℕ := (insert 2147483647 (insert 2147477503 t1293))
def t1417 : Finset ℕ := (insert 2147483647 t1293)
def t1418 : Finset ℕ := (insert 2147477503 t1401)
def t1419 : Finset ℕ := (insert 2147483647 (insert 2147477503 t1401))
def t1420 : Finset ℕ := (insert 2147483647 t1401)
def t1421 : Finset ℕ := (insert 2147477503 t1390)
def t1422 : Finset ℕ := (insert 2147483647 (insert 2147477503 t1390))
def t1423 : Finset ℕ := (insert 2147483647 t1390)
def t1424 : Finset ℕ := (insert 2147477503 t1402)
def t1425 : Finset ℕ := (insert 2147483647 (insert 2147477503 t1402))
def t1426 : Finset ℕ := (insert 2147483647 t1402)
def t1427 : Finset ℕ := (insert 2147483647 t1369)
def t1428 : Finset ℕ := (insert 2147483647 t1327)
def t1429 : Finset ℕ := (insert 3154110403 t1427)
def t1430 : Finset ℕ := (insert 3154110403 t1369)
def t1431 : Finset ℕ := (insert 8182546303 t1419)
def t1432 : Finset ℕ := (insert 8182546303 t1429)
def t1433 : Finset ℕ := (insert 8182546303 t1427)
def t1434 : Finset ℕ := (insert 8182546303 t1430)
def t1435 : Finset ℕ := (insert 8182546303 t1369)
def g0 : List (Finset ℕ) := [t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30,t31]
def g1 : List (Finset ℕ) := [t32,t33,t34,t35,t36,t37,t38,t39,t40,t41,t42,t43,t44,t45,t46,t47,t48,t49,t50,t51,t52,t53,t54,t55,t56,t57,t58,t59,t60,t61,t62,t63]
def g2 : List (Finset ℕ) := [t64,t65,t66,t67,t68,t69,t70,t71,t72,t73,t74,t75,t76,t77,t78,t79,t80,t81,t82,t83,t84,t85,t86,t87,t88,t89,t90,t91,t92,t93,t94,t95]
def g3 : List (Finset ℕ) := [t96,t97,t98,t99,t100,t101,t102,t103,t104,t105,t106,t107,t108,t109,t110,t111,t112,t113,t114,t115,t116,t117,t118,t119,t120,t121,t122,t123,t124,t125,t126,t127]
def g4 : List (Finset ℕ) := [t128,t129,t130,t131,t132,t133,t134,t135,t136,t137,t138,t139,t140,t141,t142,t143,t144,t145,t146,t147,t148,t149,t150,t151,t152,t153,t154,t155,t156,t157,t158,t159]
def g5 : List (Finset ℕ) := [t160,t161,t162,t163,t164,t165,t166,t167,t168,t169,t170,t171,t172,t173,t174,t175,t176,t177,t178,t179,t180,t181,t182,t183,t184,t185,t186,t187,t188,t189,t190,t191]
def g6 : List (Finset ℕ) := [t192,t193,t194,t195,t196,t197,t198,t199,t200,t201,t202,t203,t204,t205,t206,t207,t208,t209,t210,t211,t212,t213,t214,t215,t216,t217,t218,t219,t220,t221,t222,t223]
def g7 : List (Finset ℕ) := [t224,t225,t226,t227,t228,t229,t230,t231,t232,t233,t234,t235,t236,t237,t238,t239,t240,t241,t242,t243,t244,t245,t246,t247,t248,t249,t250,t251,t252,t253,t254,t255]
def g8 : List (Finset ℕ) := [t256,t257,t258,t259,t260,t261,t262,t263,t264,t265,t266,t267,t268,t269,t270,t271,t272,t273,t274,t275,t276,t277,t278,t279,t280,t281,t282,t283,t284,t285,t286,t287]
def g9 : List (Finset ℕ) := [t288,t289,t290,t291,t292,t293,t294,t295,t296,t297,t298,t299,t300,t301,t302,t303,t304,t305,t306,t307,t308,t309,t310,t311,t312,t313,t314,t315,t316,t317,t318,t319]
def g10 : List (Finset ℕ) := [t320,t321,t322,t323,t324,t325,t326,t327,t328,t329,t330,t331,t332,t333,t334,t335,t336,t337,t338,t339,t340,t341,t342,t343,t344,t345,t346,t347,t348,t349,t350,t351]
def g11 : List (Finset ℕ) := [t352,t353,t354,t355,t356,t357,t358,t359,t360,t361,t362,t363,t364,t365,t366,t367,t368,t369,t370,t371,t372,t373,t374,t375,t376,t377,t378,t379,t380,t381,t382,t383]
def g12 : List (Finset ℕ) := [t384,t385,t386,t387,t388,t389,t390,t391,t392,t393,t394,t395,t396,t397,t398,t399,t400,t401,t402,t403,t404,t405,t406,t407,t408,t409,t410,t411,t412,t413,t414,t415]
def g13 : List (Finset ℕ) := [t416,t417,t418,t419,t420,t421,t422,t423,t424,t425,t426,t427,t428,t429,t430,t431,t432,t433,t434,t435,t436,t437,t438,t439,t440,t441,t442,t443,t444,t445,t446,t447]
def g14 : List (Finset ℕ) := [t448,t449,t450,t451,t452,t453,t454,t455,t456,t457,t458,t459,t460,t461,t462,t463,t464,t465,t466,t467,t468,t469,t470,t471,t472,t473,t474,t475,t476,t477,t478,t479]
def g15 : List (Finset ℕ) := [t480,t481,t482,t483,t484,t485,t486,t487,t488,t489,t490,t491,t492,t493,t494,t495,t496,t497,t498,t499,t500,t501,t502,t503,t504,t505,t506,t507,t508,t509,t510,t511]
def g16 : List (Finset ℕ) := [t512,t513,t514,t515,t516,t517,t518,t519,t520,t521,t522,t523,t524,t525,t526,t527,t528,t529,t530,t531,t532,t533,t534,t535,t536,t537,t538,t539,t540,t541,t542,t543]
def g17 : List (Finset ℕ) := [t544,t545,t546,t547,t548,t549,t550,t551,t552,t553,t554,t555,t556,t557,t558,t559,t560,t561,t562,t563,t564,t565,t566,t567,t568,t569,t570,t571,t572,t573,t574,t575]
def g18 : List (Finset ℕ) := [t576,t577,t578,t579,t580,t581,t582,t583,t584,t585,t586,t587,t588,t589,t590,t591,t592,t593,t594,t595,t596,t597,t598,t599,t600,t601,t602,t603,t604,t605,t606,t607]
def g19 : List (Finset ℕ) := [t608,t609,t610,t611,t612,t613,t614,t615,t616,t617,t618,t619,t620,t621,t622,t623,t624,t625,t626,t627,t628,t629,t630,t631,t632,t633,t634,t635,t636,t637,t638,t639]
def g20 : List (Finset ℕ) := [t640,t641,t642,t643,t644,t645,t646,t647,t648,t649,t650,t651,t652,t653,t654,t655,t656,t657,t658,t659,t660,t661,t662,t663,t664,t665,t666,t667,t668,t669,t670,t671]
def g21 : List (Finset ℕ) := [t672,t673,t674,t675,t676,t677,t678,t679,t680,t681,t682,t683,t684,t685,t686,t687,t688,t689,t690,t691,t692,t693,t694,t695,t696,t697,t698,t699,t700,t701,t702,t703]
def g22 : List (Finset ℕ) := [t704,t705,t706,t707,t708,t709,t710,t711,t712,t713,t714,t715,t716,t717,t718,t719,t720,t721,t722,t723,t724,t725,t726,t727,t728,t729,t730,t731,t732,t733,t734,t735]
def g23 : List (Finset ℕ) := [t736,t737,t738,t739,t740,t741,t742,t743,t744,t745,t746,t747,t748,t749,t750,t751,t752,t753,t754,t755,t756,t757,t758,t759,t760,t761,t762,t763,t764,t765,t766,t767]
def g24 : List (Finset ℕ) := [t768,t769,t770,t771,t772,t773,t774,t775,t776,t777,t778,t779,t780,t781,t782,t783,t784,t785,t786,t787,t788,t789,t790,t791,t792,t793,t794,t795,t796,t797,t798,t799]
def g25 : List (Finset ℕ) := [t800,t801,t802,t803,t804,t805,t806,t807,t808,t809,t810,t811,t812,t813,t814,t815,t816,t817,t818,t819,t820,t821,t822,t823,t824,t825,t826,t827,t828,t829,t830,t831]
def g26 : List (Finset ℕ) := [t832,t833,t834,t835,t836,t837,t838,t839,t840,t841,t842,t843,t844,t845,t846,t847,t848,t849,t850,t851,t852,t853,t854,t855,t856,t857,t858,t859,t860,t861,t862,t863]
def g27 : List (Finset ℕ) := [t864,t865,t866,t867,t868,t869,t870,t871,t872,t873,t874,t875,t876,t877,t878,t879,t880,t881,t882,t883,t884,t885,t886,t887,t888,t889,t890,t891,t892,t893,t894,t895]
def g28 : List (Finset ℕ) := [t896,t897,t898,t899,t900,t901,t902,t903,t904,t905,t906,t907,t908,t909,t910,t911,t912,t913,t914,t915,t916,t917,t918,t919,t920,t921,t922,t923,t924,t925,t926,t927]
def g29 : List (Finset ℕ) := [t928,t929,t930,t931,t932,t933,t934,t935,t936,t937,t938,t939,t940,t941,t942,t943,t944,t945,t946,t947,t948,t949,t950,t951,t952,t953,t954,t955,t956,t957,t958,t959]
def g30 : List (Finset ℕ) := [t960,t961,t962,t963,t964,t965,t966,t967,t968,t969,t970,t971,t972,t973,t974,t975,t976,t977,t978,t979,t980,t981,t982,t983,t984,t985,t986,t987,t988,t989,t990,t991]
def g31 : List (Finset ℕ) := [t992,t993,t994,t995,t996,t997,t998,t999,t1000,t1001,t1002,t1003,t1004,t1005,t1006,t1007,t1008,t1009,t1010,t1011,t1012,t1013,t1014,t1015,t1016,t1017,t1018,t1019,t1020,t1021,t1022,t1023]
def g32 : List (Finset ℕ) := [t1024,t1025,t1026,t1027,t1028,t1029,t1030,t1031,t1032,t1033,t1034,t1035,t1036,t1037,t1038,t1039,t1040,t1041,t1042,t1043,t1044,t1045,t1046,t1047,t1048,t1049,t1050,t1051,t1052,t1053,t1054,t1055]
def g33 : List (Finset ℕ) := [t1056,t1057,t1058,t1059,t1060,t1061,t1062,t1063,t1064,t1065,t1066,t1067,t1068,t1069,t1070,t1071,t1072,t1073,t1074,t1075,t1076,t1077,t1078,t1079,t1080,t1081,t1082,t1083,t1084,t1085,t1086,t1087]
def g34 : List (Finset ℕ) := [t1088,t1089,t1090,t1091,t1092,t1093,t1094,t1095,t1096,t1097,t1098,t1099,t1100,t1101,t1102,t1103,t1104,t1105,t1106,t1107,t1108,t1109,t1110,t1111,t1112,t1113,t1114,t1115,t1116,t1117,t1118,t1119]
def g35 : List (Finset ℕ) := [t1120,t1121,t1122,t1123,t1124,t1125,t1126,t1127,t1128,t1129,t1130,t1131,t1132,t1133,t1134,t1135,t1136,t1137,t1138,t1139,t1140,t1141,t1142,t1143,t1144,t1145,t1146,t1147,t1148,t1149,t1150,t1151]
def g36 : List (Finset ℕ) := [t1152,t1153,t1154,t1155,t1156,t1157,t1158,t1159,t1160,t1161,t1162,t1163,t1164,t1165,t1166,t1167,t1168,t1169,t1170,t1171,t1172,t1173,t1174,t1175,t1176,t1177,t1178,t1179,t1180,t1181,t1182,t1183]
def g37 : List (Finset ℕ) := [t1184,t1185,t1186,t1187,t1188,t1189,t1190,t1191,t1192,t1193,t1194,t1195,t1196,t1197,t1198,t1199,t1200,t1201,t1202,t1203,t1204,t1205,t1206,t1207,t1208,t1209,t1210,t1211,t1212,t1213,t1214,t1215]
def g38 : List (Finset ℕ) := [t1216,t1217,t1218,t1219,t1220,t1221,t1222,t1223,t1224,t1225,t1226,t1227,t1228,t1229,t1230,t1231,t1232,t1233,t1234,t1235,t1236,t1237,t1238,t1239,t1240,t1241,t1242,t1243,t1244,t1245,t1246,t1247]
def g39 : List (Finset ℕ) := [t1248,t1249,t1250,t1251,t1252,t1253,t1254,t1255,t1256,t1257,t1258,t1259,t1260,t1261,t1262,t1263,t1264,t1265,t1266,t1267,t1268,t1269,t1270,t1271,t1272,t1273,t1274,t1275,t1276,t1277,t1278,t1279]
def g40 : List (Finset ℕ) := [t1280,t1281,t1282,t1283,t1284,t1285,t1286,t1287,t1288,t1289,t1290,t1291,t1292,t1293,t1294,t1295,t1296,t1297,t1298,t1299,t1300,t1301,t1302,t1303,t1304,t1305,t1306,t1307,t1308,t1309,t1310,t1311]
def g41 : List (Finset ℕ) := [t1312,t1313,t1314,t1315,t1316,t1317,t1318,t1319,t1320,t1321,t1322,t1323,t1324,t1325,t1326,t1327,t1328,t1329,t1330,t1331,t1332,t1333,t1334,t1335,t1336,t1337,t1338,t1339,t1340,t1341,t1342,t1343]
def g42 : List (Finset ℕ) := [t1344,t1345,t1346,t1347,t1348,t1349,t1350,t1351,t1352,t1353,t1354,t1355,t1356,t1357,t1358,t1359,t1360,t1361,t1362,t1363,t1364,t1365,t1366,t1367,t1368,t1369,t1370,t1371,t1372,t1373,t1374,t1375]
def g43 : List (Finset ℕ) := [t1376,t1377,t1378,t1379,t1380,t1381,t1382,t1383,t1384,t1385,t1386,t1387,t1388,t1389,t1390,t1391,t1392,t1393,t1394,t1395,t1396,t1397,t1398,t1399,t1400,t1401,t1402,t1403,t1404,t1405,t1406,t1407]
def g44 : List (Finset ℕ) := [t1408,t1409,t1410,t1411,t1412,t1413,t1414,t1415,t1416,t1417,t1418,t1419,t1420,t1421,t1422,t1423,t1424,t1425,t1426,t1427,t1428,t1429,t1430,t1431,t1432,t1433,t1434,t1435]
def f (k : ℕ) : Finset ℕ := (([g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13,g14,g15,g16,g17,g18,g19,g20,g21,g22,g23,g24,g25,g26,g27,g28,g29,g30,g31,g32,g33,g34,g35,g36,g37,g38,g39,g40,g41,g42,g43,g44][k/32]?.getD [])[k%32]?).getD ∅
end OzanSearch.Table

namespace OzanSearch.ReplayData
def w0 (t : ℕ) : ℕ := (if t<628 then (if t<603 then (if t<583 then (if t<575 then 2 else 5) else (if t<591 then 11 else (if t<602 then 3 else 2))) else (if t<610 then (if t<605 then 3 else 5) else (if t<621 then 2 else (if t<623 then 3 else 7)))) else (if t<792 then (if t<763 then (if t<731 then 2 else 17) else (if t<765 then 7 else (if t<767 then 3 else 13))) else (if t<803 then (if t<801 then 2 else 3) else (if t<805 then 11 else (if t<807 then 5 else 3)))))
def w20 (t : ℕ) : ℕ := (if t<975 then (if t<926 then (if t<831 then (if t<815 then 2 else 5) else (if t<870 then 3 else (if t<875 then 2 else 5))) else (if t<948 then (if t<935 then 2 else 5) else (if t<961 then 2 else (if t<973 then 31 else 7)))) else (if t<1081 then (if t<1023 then (if t<1015 then 3 else 5) else (if t<1036 then 3 else (if t<1053 then 2 else 3))) else (if t<1145 then (if t<1083 then 23 else (if t<1127 then 3 else 7)) else (if t<1148 then 5 else (if t<1167 then 2 else 3)))))
def w41 (t : ℕ) : ℕ := (if t<1622 then (if t<1456 then (if t<1235 then (if t<1221 then 7 else 3) else (if t<1240 then 5 else (if t<1247 then 2 else 29))) else (if t<1501 then (if t<1463 then 2 else 7) else (if t<1503 then 19 else (if t<1535 then 3 else 5)))) else (if t<1650 then (if t<1631 then (if t<1625 then 2 else 5) else (if t<1645 then 7 else (if t<1647 then 5 else 3))) else (if t<1832 then (if t<1751 then 2 else (if t<1775 then 17 else 5)) else (if t<1897 then 2 else (if t<1947 then 7 else 3)))))
def w62 (t : ℕ) : ℕ := (if t<2255 then (if t<2163 then (if t<2047 then (if t<1983 then 7 else 3) else (if t<2073 then 23 else (if t<2076 then 3 else 2))) else (if t<2173 then (if t<2167 then 3 else 11) else (if t<2175 then 41 else (if t<2252 then 3 else 2)))) else (if t<2612 then (if t<2468 then (if t<2443 then 5 else 7) else (if t<2471 then 2 else (if t<2495 then 7 else 5))) else (if t<3007 then (if t<2921 then 2 else (if t<3003 then 23 else 3)) else (if t<3047 then 31 else (if t<3071 then 11 else 37)))))
def w83 (t : ℕ) : ℕ := (if t<3795 then (if t<3430 then (if t<3291 then (if t<3215 then 2 else 5) else (if t<3295 then 3 else (if t<3327 then 5 else 3))) else (if t<3483 then (if t<3481 then 2 else 59) else (if t<3503 then 3 else (if t<3665 then 31 else 5)))) else (if t<4086 then (if t<3901 then (if t<3895 then 3 else 5) else (if t<3903 then 47 else (if t<4063 then 3 else 17))) else (if t<4287 then (if t<4095 then 2 else (if t<4285 then 3 else 5)) else (if t<4452 then 3 else (if t<4511 then 2 else 13)))))
def w104 (t : ℕ) : ℕ := (if t<6428 then (if t<5968 then (if t<5733 then (if t<4840 then 3 else 2) else (if t<5852 then 3 else (if t<5855 then 2 else 5))) else (if t<6095 then (if t<6015 then 2 else 3) else (if t<6282 then 5 else (if t<6297 then 2 else 3)))) else (if t<7518 then (if t<6591 then (if t<6431 then 2 else 59) else (if t<6900 then 3 else (if t<7007 then 2 else 7))) else (if t<8127 then (if t<7803 then 2 else (if t<7807 then 3 else 37)) else (if t<8173 then 3 else (if t<8508 then 11 else 2)))))
def w125 (t : ℕ) : ℕ := (if t<11937 then (if t<9270 then (if t<8600 then (if t<8575 then 3 else 5) else (if t<8905 then 2 else (if t<9023 then 5 else 7))) else (if t<10292 then (if t<9681 then 2 else 3) else (if t<11705 then 2 else (if t<11711 then 5 else 7)))) else (if t<12565 then (if t<12191 then (if t<12031 then 3 else 53) else (if t<12260 then 73 else (if t<12287 then 2 else 11))) else (if t<13080 then (if t<12857 then 5 else (if t<12863 then 13 else 19)) else (if t<13801 then 2 else (if t<14015 then 37 else 5)))))
def w146 (t : ℕ) : ℕ := (if t<18685 then (if t<17017 then (if t<15615 then (if t<15037 then 2 else 11) else (if t<16255 then 3 else (if t<16347 then 5 else 3))) else (if t<17201 then (if t<17151 then 7 else 3) else (if t<17811 then 103 else (if t<17906 then 3 else 2)))) else (if t<19561 then (if t<18848 then (if t<18687 then 5 else 3) else (if t<18893 then 2 else (if t<19363 then 7 else 17))) else (if t<20702 then (if t<19563 then 31 else (if t<19775 then 3 else 5)) else (if t<22933 then 2 else (if t<22935 then 17 else 3)))))
def w167 (t : ℕ) : ℕ := (if t<25526 then (if t<24383 then (if t<23423 then (if t<23411 then 2 else 41) else (if t<23875 then 59 else (if t<24063 then 5 else 3))) else (if t<24572 then (if t<24521 then 37 else 7) else (if t<24575 then 2 else (if t<25131 then 5 else 3)))) else (if t<27445 then (if t<25727 then (if t<25715 then 2 else 5) else (if t<26365 then 13 else (if t<26367 then 5 else 3))) else (if t<29045 then (if t<27447 then 5 else (if t<27812 then 3 else 2)) else (if t<29342 then 5 else (if t<29345 then 2 else 5)))))
def w188 (t : ℕ) : ℕ := (if t<34400 then (if t<32695 then (if t<30987 then (if t<30985 then 3 else 5) else (if t<31213 then 3 else (if t<31215 then 7 else 3))) else (if t<32763 then (if t<32761 then 5 else 181) else (if t<32767 then 3 else (if t<34035 then 7 else 3)))) else (if t<37083 then (if t<35813 then (if t<35623 then 2 else 7) else (if t<36095 then 59 else (if t<37081 then 5 else 11))) else (if t<37787 then (if t<37375 then 3 else (if t<37697 then 5 else 11)) else (if t<38727 then 29 else (if t<39127 then 3 else 11)))))
def w209 (t : ℕ) : ℕ := (if t<46847 then (if t<45871 then (if t<41405 then (if t<41171 then 2 else 13) else (if t<45113 then 5 else (if t<45867 then 197 else 3))) else (if t<46481 then (if t<46478 then 7 else 2) else (if t<46820 then 53 else (if t<46823 then 2 else 7)))) else (if t<49151 then (if t<48127 then (if t<47751 then 79 else 3) else (if t<49142 then 17 else (if t<49145 then 2 else 5))) else (if t<52323 then (if t<51053 then 23 else (if t<51455 then 19 else 5)) else (if t<52735 then 3 else (if t<54891 then 5 else 3)))))
def w230 (t : ℕ) : ℕ := (if t<61975 then (if t<58091 then (if t<55625 then (if t<55622 then 5 else 2) else (if t<56057 then 5 else (if t<56063 then 29 else 7))) else (if t<58691 then (if t<58685 then 11 else 5) else (if t<60151 then 19 else (if t<61971 then 7 else 3)))) else (if t<65023 then (if t<62431 then (if t<62427 then 5 else 3) else (if t<62461 then 149 else (if t<62463 then 7 else 3))) else (if t<65535 then (if t<65523 then 7 else (if t<65527 then 3 else 7)) else (if t<68575 then 3 else (if t<68607 then 5 else 3)))))
def w251 (t : ℕ) : ℕ := (if t<78255 then (if t<74163 then (if t<71247 then (if t<68807 then 107 else 83) else (if t<71627 then 3 else (if t<72191 then 41 else 7))) else (if t<74751 then (if t<74743 then 3 else 41) else (if t<75395 then 3 else (if t<78247 then 5 else 13)))) else (if t<82343 then (if t<78485 then (if t<78482 then 3 else 2) else (if t<79097 then 5 else (if t<82337 then 19 else 137))) else (if t<91743 then (if t<91696 then 67 else (if t<91735 then 2 else 5)) else (if t<92963 then 3 else (if t<93641 then 13 else 29)))))
def w272 (t : ℕ) : ℕ := (if t<100720 then (if t<97535 then (if t<93695 then (if t<93692 then 37 else 2) else (if t<95503 then 5 else (if t<96255 then 43 else 3))) else (if t<98303 then (if t<98291 then 5 else 227) else (if t<100525 then 197 else (if t<100527 then 5 else 3)))) else (if t<104641 then (if t<100767 then (if t<100765 then 2 else 5) else (if t<102863 then 3 else (if t<102908 then 29 else 2))) else (if t<105463 then (if t<104643 then 269 else (if t<104647 then 3 else 227)) else (if t<105471 then 263 else (if t<109783 then 3 else 311)))))
def w293 (t : ℕ) : ℕ := (if t<123943 then (if t<112115 then (if t<110415 then (if t<110413 then 3 else 41) else (if t<111245 then 3 else (if t<111251 then 5 else 7))) else (if t<116183 then (if t<112127 then 5 else 31) else (if t<117383 then 223 else (if t<120303 then 7 else 3)))) else (if t<130047 then (if t<124855 then (if t<123951 then 41 else 3) else (if t<124863 then 5 else (if t<124927 then 3 else 11))) else (if t<131055 then (if t<130716 then 3 else (if t<131047 then 2 else 7)) else (if t<136141 then 3 else (if t<136143 then 109 else 3)))))
def w314 (t : ℕ) : ℕ := (if t<154911 then (if t<148327 then (if t<137615 then (if t<137603 then 5 else 37) else (if t<142422 then 5 else (if t<143255 then 2 else 5))) else (if t<148335 then (if t<148333 then 23 else 19) else (if t<151148 then 3 else (if t<151151 then 2 else 7)))) else (if t<158207 then (if t<156495 then (if t<156438 then 3 else 2) else (if t<156962 then 3 else (if t<156965 then 2 else 5))) else (if t<165620 then (if t<164675 then 7 else (if t<164687 then 5 else 37)) else (if t<165623 then 2 else (if t<183393 then 19 else 3)))))
def w335 (t : ℕ) : ℕ := (if t<201441 then (if t<191007 then (if t<187283 then (if t<185927 then 5 else 7) else (if t<187295 then 19 else (if t<187391 then 5 else 17))) else (if t<196571 then (if t<192511 then 3 else 11) else (if t<196607 then 17 else (if t<200952 then 421 else 2)))) else (if t<209283 then (if t<204212 then (if t<201535 then 3 else 5) else (if t<204215 then 2 else (if t<205727 then 5 else 409))) else (if t<219583 then (if t<209287 then 3 else (if t<209295 then 13 else 3)) else (if t<220728 then 7 else (if t<220827 then 2 else 3)))))
def w356 (t : ℕ) : ℕ := (if t<247903 then (if t<224255 then (if t<222500 then (if t<222491 then 13 else 271) else (if t<222503 then 2 else (if t<224231 then 101 else 7))) else (if t<234767 then (if t<229876 then 5 else 2) else (if t<247776 then 13 else (if t<247887 then 2 else 3)))) else (if t<262095 then (if t<249847 then (if t<249711 then 157 else 3) else (if t<249855 then 13 else (if t<260095 then 3 else 5))) else (if t<272160 then (if t<262141 then 3 else (if t<262143 then 11 else 3)) else (if t<272283 then 2 else (if t<274303 then 3 else 19)))))
def w377 (t : ℕ) : ℕ := (if t<313943 then (if t<298975 then (if t<275231 then (if t<275090 then 3 else 2) else (if t<286511 then 11 else (if t<296655 then 23 else 3))) else (if t<302303 then (if t<302162 then 5 else 2) else (if t<312991 then 503 else (if t<313925 then 7 else 5)))) else (if t<374591 then (if t<329351 then (if t<316415 then 7 else 5) else (if t<366943 then 11 else (if t<374567 then 83 else 463))) else (if t<385023 then (if t<382015 then 7 else (if t<384976 then 5 else 2)) else (if t<390143 then 3 else (if t<392150 then 13 else 2)))))
def w398 (t : ℕ) : ℕ := (if t<418591 then (if t<403071 then (if t<393215 then (if t<393212 then 19 else 2) else (if t<399922 then 5 else (if t<402883 then 2 else 13))) else (if t<411647 then (if t<408425 then 3 else 5) else (if t<418567 then 73 else (if t<418575 then 89 else 3)))) else (if t<444983 then (if t<421887 then (if t<421855 then 17 else 5) else (if t<439120 then 3 else (if t<439135 then 2 else 5))) else (if t<464735 then (if t<448463 then 7 else (if t<448508 then 277 else 2)) else (if t<495553 then 5 else (if t<495775 then 277 else 5)))))
def w419 (t : ℕ) : ℕ := (if t<548796 then (if t<524223 then (if t<522865 then (if t<499455 then 19 else 3) else (if t<522867 then 5 else (if t<524191 then 3 else 19))) else (if t<544567 then (if t<544321 then 3 else 113) else (if t<544573 then 131 else (if t<544575 then 227 else 3)))) else (if t<573023 then (if t<548847 then (if t<548845 then 2 else 5) else (if t<548863 then 3 else (if t<550415 then 7 else 5))) else (if t<597951 then (if t<577535 then 11 else (if t<593311 then 5 else 29)) else (if t<604595 then 3 else (if t<604607 then 5 else 157)))))
def w440 (t : ℕ) : ℕ := (if t<749180 then (if t<733528 then (if t<627851 then (if t<625983 then 2 else 3) else (if t<627863 then 7 else (if t<632783 then 139 else 191))) else (if t<733575 then (if t<733573 then 2 else 53) else (if t<743330 then 3 else (if t<749135 then 2 else 5)))) else (if t<786332 then (if t<769906 then (if t<764031 then 2 else 3) else (if t<769953 then 2 else (if t<786287 then 3 else 37))) else (if t<806125 then (if t<786335 then 2 else (if t<799845 then 5 else 3)) else (if t<806127 then 5 else (if t<806143 then 3 else 13)))))
def w461 (t : ℕ) : ℕ := (if t<871426 then (if t<823268 then (if t<816860 then (if t<816851 then 2 else 7) else (if t<816863 then 2 else (if t<822911 then 499 else 41))) else (if t<837135 then (if t<823295 then 2 else 5) else (if t<837151 then 3 else (if t<843711 then 7 else 3)))) else (if t<938975 then (if t<883260 then (if t<878241 then 2 else 3) else (if t<889967 then 2 else (if t<919413 then 13 else 3))) else (if t<998847 then (if t<991107 then 5 else (if t<998845 then 3 else 5)) else (if t<998911 then 3 else (if t<1040256 then 967 else 2)))))
def w482 (t : ℕ) : ℕ := (if t<1097691 then (if t<1048567 then (if t<1048383 then (if t<1045668 then 17 else 2) else (if t<1048441 then 3 else (if t<1048443 then 17 else 3))) else (if t<1089151 then (if t<1048575 then 13 else 3) else (if t<1097215 then 7 else (if t<1097526 then 5 else 2)))) else (if t<1146047 then (if t<1097727 then (if t<1097695 then 3 else 5) else (if t<1100360 then 3 else (if t<1100363 then 2 else 11))) else (if t<1199768 then (if t<1186560 then 7 else (if t<1195903 then 2 else 331)) else (if t<1209215 then 2 else (if t<1229566 then 5 else 2)))))
def w503 (t : ℕ) : ℕ := (if t<1498268 then (if t<1265567 then (if t<1251967 then (if t<1242186 then 3 else 2) else (if t<1255703 then 19 else (if t<1255727 then 509 else 11))) else (if t<1317407 then (if t<1317362 then 61 else 2) else (if t<1379120 then 7 else (if t<1467057 then 2 else 3)))) else (if t<1540095 then (if t<1528063 then (if t<1498271 then 2 else 199) else (if t<1539813 then 37 else (if t<1540093 then 3 else 271))) else (if t<1572860 then (if t<1560575 then 3 else (if t<1572851 then 5 else 7)) else (if t<1572863 then 2 else (if t<1612240 then 71 else 2)))))
def w524 (t : ℕ) : ℕ := (if t<1742820 then (if t<1646537 then (if t<1612287 then (if t<1612255 then 3 else 5) else (if t<1633721 then 3 else (if t<1633727 then 197 else 41))) else (if t<1674240 then (if t<1646591 then 37 else 29) else (if t<1674303 then 2 else (if t<1687423 then 3 else 29)))) else (if t<1858802 then (if t<1766521 then (if t<1756543 then 2 else 139) else (if t<1793855 then 17 else (if t<1838827 then 5 else 23))) else (if t<2080386 then (if t<1997691 then 2 else (if t<1997695 then 3 else 5)) else (if t<2080767 then 2 else (if t<2096767 then 3 else 233)))))
def w545 (t : ℕ) : ℕ := (if t<2292095 then (if t<2178303 then (if t<2097147 then (if t<2097145 then 3 else 5) else (if t<2097151 then 3 else (if t<2178295 then 7 else 5))) else (if t<2195391 then (if t<2195053 then 3 else 7) else (if t<2195455 then 3 else (if t<2200586 then 5 else 2)))) else (if t<2399537 then (if t<2310143 then (if t<2309720 then 5 else 2) else (if t<2373121 then 11 else (if t<2391807 then 41 else 3))) else (if t<2418431 then (if t<2418377 then 7 else (if t<2418383 then 13 else 11)) else (if t<2459086 then 37 else (if t<2503921 then 2 else 7)))))
def w566 (t : ℕ) : ℕ := (if t<3145703 then (if t<3056127 then (if t<2649782 then (if t<2511455 then 3 else 5) else (if t<2934115 then 2 else (if t<2996543 then 5 else 11))) else (if t<3121151 then (if t<3080191 then 3 else 31) else (if t<3137006 then 11 else (if t<3145151 then 2 else 41)))) else (if t<3199383 then (if t<3145727 then (if t<3145718 then 11 else 2) else (if t<3199336 then 13 else (if t<3199381 then 2 else 223))) else (if t<3224575 then (if t<3224503 then 3 else (if t<3224511 then 269 else 3)) else (if t<3267407 then 5 else (if t<3267455 then 11 else 5)))))
def w587 (t : ℕ) : ℕ := (if t<3755882 then (if t<3374847 then (if t<3293087 then (if t<3293075 then 2 else 5) else (if t<3348543 then 7 else (if t<3348607 then 3 else 709))) else (if t<3512967 then (if t<3512965 then 3 else 5) else (if t<3559682 then 3 else (if t<3717605 then 2 else 5)))) else (if t<4161535 then (if t<3964177 then (if t<3755885 then 2 else 5) else (if t<3995391 then 7 else (if t<4160773 then 3 else 113))) else (if t<4194295 then (if t<4182673 then 5 else (if t<4182675 then 11 else 3)) else (if t<4194303 then 5 else (if t<4356541 then 3 else 7)))))
def w608 (t : ℕ) : ℕ := (if t<4836722 then (if t<4390783 then (if t<4390107 then (if t<4356607 then 3 else 17) else (if t<4390765 then 3 else (if t<4390767 then 5 else 3))) else (if t<4401173 then (if t<4390911 then 83 else 3) else (if t<4746243 then 7 else (if t<4783615 then 3 else 5)))) else (if t<5007847 then (if t<4918173 then (if t<4836755 then 2 else 5) else (if t<4956805 then 3 else (if t<4956807 then 5 else 3))) else (if t<5062271 then (if t<5022722 then 13 else (if t<5022815 then 2 else 5)) else (if t<5269448 then 167 else (if t<5269451 then 2 else 11)))))
def w629 (t : ℕ) : ℕ := (if t<6242303 then (if t<6159255 then (if t<5993075 then (if t<5868231 then 5 else 3) else (if t<5993087 then 5 else (if t<6159253 then 23 else 17))) else (if t<6160375 then (if t<6160336 then 3 else 2) else (if t<6160383 then 5 else (if t<6241160 then 3 else 2)))) else (if t<6398673 then (if t<6291407 then (if t<6290303 then 73 else 29) else (if t<6291443 then 1873 else (if t<6291455 then 23 else 5))) else (if t<6534812 then (if t<6448963 then 3 else (if t<6449007 then 503 else 3)) else (if t<6534815 then 2 else (if t<6534887 then 5 else 73)))))
def w650 (t : ℕ) : ℕ := (if t<7025935 then (if t<6586367 then (if t<6586148 then (if t<6585161 then 71 else 11) else (if t<6586151 then 2 else (if t<6586175 then 11 else 5))) else (if t<6696963 then (if t<6696961 then 1091 else 31) else (if t<6749695 then 3 else (if t<7025931 then 5 else 3)))) else (if t<7435211 then (if t<7119365 then (if t<7066087 then 5 else 7) else (if t<7175423 then 5 else (if t<7377260 then 163 else 2))) else (if t<7990767 then (if t<7511765 then 7 else (if t<7511771 then 5 else 1663)) else (if t<7990783 then 3 else (if t<8321547 then 59 else 3)))))
def w671 (t : ℕ) : ℕ := (if t<8781535 then (if t<8713083 then (if t<8388583 then (if t<8388543 then 7 else 3) else (if t<8388591 then 7 else (if t<8388607 then 3 else 47))) else (if t<8713215 then (if t<8713183 then 3 else 179) else (if t<8780215 then 3 else (if t<8781531 then 5 else 3)))) else (if t<9238883 then (if t<8781823 then (if t<8781567 then 5 else 3) else (if t<8802347 then 1973 else (if t<9238880 then 263 else 2))) else (if t<9240575 then (if t<9240563 then 19 else 1709) else (if t<9567231 then 5 else (if t<9598010 then 3 else 2)))))
def w691 (t : ℕ) : ℕ := (if t<12318511 then (if t<10124543 then (if t<9913611 then (if t<9836347 then 5 else 1303) else (if t<9913615 then 3 else (if t<10045631 then 5 else 2671))) else (if t<11736463 then (if t<10538897 then 11 else 1699) else (if t<11986175 then 23 else (if t<12318507 then 5 else 3)))) else (if t<12582815 then (if t<12320767 then (if t<12320673 then 43 else 3) else (if t<12580607 then 17 else (if t<12582812 then 13 else 2))) else (if t<12897880 then (if t<12582887 then 5 else (if t<12582911 then 47 else 11)) else (if t<12897927 then 2 else (if t<12898015 then 3 else 5)))))
def w712 (t : ℕ) : ℕ := (if t<14350847 then (if t<13394167 then (if t<13172297 then (if t<13069775 then 31 else 5) else (if t<13172303 then 17 else (if t<13172351 then 31 else 29))) else (if t<13394175 then (if t<13394173 then 41 else 13) else (if t<14051863 then 3 else (if t<14051871 then 7 else 3)))) else (if t<15981567 then (if t<14870417 then (if t<14754521 then 7 else 17) else (if t<14870423 then 29 else (if t<15981535 then 241 else 5))) else (if t<17426167 then (if t<16777087 then 3 else (if t<16777167 then 71 else 3)) else (if t<17426173 then 11 else (if t<17426175 then 17 else 3)))))
def w733 (t : ℕ) : ℕ := (if t<19672695 then (if t<18481010 then (if t<17563135 then (if t<17563071 then 7 else 3) else (if t<18477761 then 5 else (if t<18477767 then 53 else 7))) else (if t<18481151 then (if t<18481127 then 2 else 7) else (if t<19134463 then 13 else (if t<19196021 then 19 else 13)))) else (if t<20249087 then (if t<19827231 then (if t<19827223 then 3 else 13) else (if t<20091260 then 3 else (if t<20091263 then 2 else 17))) else (if t<23472880 then (if t<21077795 then 43 else (if t<21077807 then 5 else 17)) else (if t<23472927 then 2 else (if t<23972303 then 3 else 47)))))
def w754 (t : ℕ) : ℕ := (if t<25165775 then (if t<24641503 then (if t<24637023 then (if t<24637015 then 13 else 5) else (if t<24641347 then 3 else (if t<24641488 then 17 else 2))) else (if t<25161215 then (if t<24641535 then 29 else 3) else (if t<25165631 then 5 else (if t<25165751 then 233 else 13)))) else (if t<26139260 then (if t<25594695 then (if t<25165823 then 5 else 19) else (if t<25795855 then 3 else (if t<26139251 then 5 else 17))) else (if t<26344607 then (if t<26139263 then 2 else (if t<26344595 then 41 else 5)) else (if t<26344703 then 2767 else (if t<26788335 then 7 else 3)))))
def w775 (t : ℕ) : ℕ := (if t<33554335 then (if t<29740835 then (if t<28103743 then (if t<28103727 then 7 else 3) else (if t<28701695 then 2111 else (if t<29509043 then 5 else 751))) else (if t<31963071 then (if t<29740847 then 5 else 149) else (if t<31963135 then 3 else (if t<33554175 then 5 else 3)))) else (if t<35126127 then (if t<33554431 then (if t<33554367 then 5 else 3) else (if t<34852335 then 31 else (if t<34852351 then 3 else 79))) else (if t<35209391 then (if t<35126143 then 3 else (if t<35126271 then 13 else 3)) else (if t<36955523 then 7 else (if t<36955535 then 11 else 5)))))
def w796 (t : ℕ) : ℕ := (if t<40498175 then (if t<39345391 then (if t<36962303 then (if t<36962255 then 743 else 5) else (if t<38268927 then 7 else (if t<38693642 then 3 else 2))) else (if t<39654463 then (if t<39654447 then 409 else 3) else (if t<40182521 then 19 else (if t<40182527 then 71 else 7)))) else (if t<47944607 then (if t<42155615 then (if t<42155591 then 5 else 743) else (if t<46945761 then 5 else (if t<46945855 then 3 else 5))) else (if t<49274047 then (if t<47944703 then 17 else (if t<49274031 then 41 else 3)) else (if t<49282695 then 37 else (if t<49282930 then 3 else 2)))))
def w817 (t : ℕ) : ℕ := (if t<51591711 then (if t<50331503 then (if t<50322431 then (if t<49283071 then 3 else 3659) else (if t<50331251 then 17 else (if t<50331263 then 2707 else 97))) else (if t<50331551 then (if t<50331548 then 53 else 2) else (if t<50331647 then 19 else (if t<51591523 then 6563 else 5821)))) else (if t<53576671 then (if t<52278521 then (if t<52278503 then 3 else 29) else (if t<52278527 then 37 else (if t<52689215 then 7 else 5))) else (if t<53576703 then (if t<53576695 then 71 else (if t<53576701 then 5 else 3389)) else (if t<56207455 then 3 else (if t<56207487 then 5 else 3)))))
def w838 (t : ℕ) : ℕ := (if t<69704695 then (if t<67108333 then (if t<63926271 then (if t<59481695 then 37 else 5) else (if t<67096573 then 3 else (if t<67096575 then 397 else 3))) else (if t<67108735 then (if t<67108335 then 17 else 3) else (if t<67108863 then 5 else (if t<69704671 then 3 else 223)))) else (if t<70418642 then (if t<70252255 then (if t<69704703 then 5 else 3) else (if t<70252287 then 5 else (if t<70252543 then 3 else 2609))) else (if t<73911071 then (if t<70418783 then 2 else (if t<73911047 then 79 else 7)) else (if t<73924466 then 13 else (if t<73924607 then 2 else 641)))))
def w859 (t : ℕ) : ℕ := (if t<80996351 then (if t<79308927 then (if t<78690736 then (if t<77387567 then 5 else 251) else (if t<78690783 then 2 else (if t<79308895 then 3 else 5))) else (if t<80365043 then (if t<80365007 then 3 else 193) else (if t<80365052 then 11 else (if t<80365055 then 2 else 5)))) else (if t<98548063 then (if t<93891711 then (if t<84311183 then 173 else 11) else (if t<95889215 then 3 else (if t<95889407 then 5 else 419))) else (if t<98566143 then (if t<98548095 then 127 else (if t<98565955 then 3 else 5)) else (if t<100644860 then 3 else (if t<100644863 then 2 else 11)))))
def w880 (t : ℕ) : ℕ := (if t<104557055 then (if t<100663295 then (if t<100662527 then (if t<100662503 then 2 else 41) else (if t<100663007 then 7 else (if t<100663103 then 19 else 17))) else (if t<103183047 then (if t<102378736 then 5 else 2) else (if t<103183423 then 3 else (if t<104557007 then 7 else 4079)))) else (if t<107153407 then (if t<105378431 then (if t<105378383 then 5 else 11) else (if t<105378815 then 29 else (if t<107153343 then 5 else 3))) else (if t<112414975 then (if t<107995135 then 19 else (if t<112414911 then 5 else 3)) else (if t<114806783 then 5 else (if t<118036175 then 7 else 5)))))
def w901 (t : ℕ) : ℕ := (if t<134216703 then (if t<134193147 then (if t<127852285 then (if t<123168768 then 67 else 2) else (if t<127852287 then 5 else (if t<127852543 then 3 else 7))) else (if t<134216667 then (if t<134193151 then 3 else 1381) else (if t<134216671 then 3 else (if t<134216701 then 229 else 31)))) else (if t<139409343 then (if t<134217463 then (if t<134217343 then 3 else 13) else (if t<134217471 then 19 else (if t<134217727 then 3 else 7))) else (if t<140837285 then (if t<140504575 then 3 else (if t<140505087 then 5 else 3)) else (if t<140837567 then 5 else (if t<145816200 then 13 else 2)))))
def w922 (t : ℕ) : ℕ := (if t<160730087 then (if t<153047682 then (if t<147848933 then (if t<147848792 then 7 else 2) else (if t<147849023 then 61 else (if t<147849215 then 7 else 5))) else (if t<154774571 then (if t<153075711 then 2 else 3) else (if t<157381473 then 7 else (if t<160730015 then 3 else 5)))) else (if t<187783047 then (if t<160730111 then (if t<160730105 then 7 else 5) else (if t<161992703 then 199 else (if t<168622463 then 23 else 41))) else (if t<191778815 then (if t<191778428 then 3 else (if t<191778431 then 2 else 13)) else (if t<197131723 then 5 else (if t<197131911 then 83 else 3)))))
def w943 (t : ℕ) : ℕ := (if t<209114087 then (if t<201326207 then (if t<201289727 then (if t<201289721 then 11 else 23) else (if t<201325007 then 31 else (if t<201326015 then 13 else 5))) else (if t<205747080 then (if t<201326591 then 29 else 1223) else (if t<206366001 then 2 else (if t<206366095 then 3 else 5)))) else (if t<215950722 then (if t<210757631 then (if t<210756767 then 7 else 13) else (if t<214306807 then 7 else (if t<214306815 then 11 else 3))) else (if t<224829951 then (if t<215990271 then 2 else (if t<224829823 then 3 else 67)) else (if t<229613567 then 3 else (if t<236072210 then 2711 else 2)))))
def w964 (t : ℕ) : ℕ := (if t<268434943 then (if t<255705087 then (if t<255658266 then (if t<246337537 then 37 else 593) else (if t<255704571 then 2 else (if t<255704575 then 3 else 5))) else (if t<268386303 then (if t<268386295 then 3 else 5) else (if t<268433335 then 3 else (if t<268433343 then 5 else 3)))) else (if t<278818815 then (if t<278818687 then (if t<268435455 then 7 else 3) else (if t<278818783 then 7 else (if t<278818813 then 149 else 7))) else (if t<281010175 then (if t<281009023 then 3 else (if t<281009151 then 1051 else 3)) else (if t<291632401 then 5 else (if t<295697585 then 3917 else 5)))))
def w985 (t : ℕ) : ℕ := (if t<321460211 then (if t<309549143 then (if t<295698431 then (if t<295698047 then 23 else 131) else (if t<306095365 then 7 else (if t<309549002 then 5 else 2))) else (if t<314763088 then (if t<314762947 then 101 else 149) else (if t<321460031 then 2 else (if t<321460175 then 19 else 5)))) else (if t<369506306 then (if t<323985407 then (if t<321460223 then 53 else 7) else (if t<337244735 then 107 else (if t<337244927 then 5 else 19))) else (if t<383556863 then (if t<375566095 then 2 else (if t<383556857 then 5 else 19)) else (if t<383557631 then 4621 else (if t<394192381 then 349 else 11)))))
def w1006 (t : ℕ) : ℕ := (if t<402653183 then (if t<402579455 then (if t<394264063 then (if t<394263823 then 3 else 37) else (if t<394264575 then 367 else (if t<402579443 then 3 else 7))) else (if t<402652031 then (if t<402650003 then 5 else 7) else (if t<402652391 then 967 else (if t<402652415 then 2551 else 5)))) else (if t<418228175 then (if t<412732003 then (if t<411494161 then 47 else 13) else (if t<412732191 then 19 else (if t<418228031 then 3 else 13))) else (if t<428613375 then (if t<421513727 then 5 else (if t<421515263 then 19 else 13)) else (if t<428613565 then 3 else (if t<428613567 then 5 else 3)))))
def w1027 (t : ℕ) : ℕ := (if t<511316533 then (if t<449659903 then (if t<431980543 then (if t<431901445 then 41 else 5) else (if t<437448602 then 71 else (if t<449659647 then 2 else 3))) else (if t<459227135 then (if t<459143048 then 7 else 2) else (if t<472144421 then 5 else (if t<492675075 then 7 else 3)))) else (if t<536772607 then (if t<511410175 then (if t<511409151 then 7 else 3) else (if t<535366920 then 5 else (if t<536772591 then 2 else 3))) else (if t<536869887 then (if t<536866671 then 7 else (if t<536869375 then 3 else 5)) else (if t<536870911 then 3 else (if t<557637375 then 233 else 3)))))
def w1048 (t : ℕ) : ℕ := (if t<617241242 then (if t<591288575 then (if t<563349143 then (if t<562020351 then 7 else 3) else (if t<583264803 then 7 else (if t<591288572 then 3 else 2))) else (if t<612190731 then (if t<591396863 then 5 else 37) else (if t<612302845 then 3 else (if t<612302847 then 5 else 3)))) else (if t<642920348 then (if t<619098287 then (if t<619098005 then 2 else 5) else (if t<629525895 then 163 else (if t<642920063 then 3 else 317))) else (if t<642920447 then (if t<642920351 then 2 else (if t<642920423 then 601 else 19)) else (if t<647852168 then 13 else (if t<647970815 then 2 else 5)))))
def w1069 (t : ℕ) : ℕ := (if t<788527600 then (if t<767113727 then (if t<739012613 then (if t<674489855 then 7151 else 5) else (if t<751132191 then 67 else (if t<767113715 then 3 else 5))) else (if t<788384763 then (if t<767115263 then 1129 else 103) else (if t<788384767 then 3 else (if t<788526895 then 2521 else 5)))) else (if t<805304063 then (if t<788529151 then (if t<788528127 then 2 else 3) else (if t<805158887 then 1171 else (if t<805158911 then 13 else 109))) else (if t<822988323 then (if t<805304783 then 47 else (if t<805306367 then 113 else 15683)) else (if t<825464383 then 3 else (if t<843027071 then 61 else 29)))))
def w1090 (t : ℕ) : ℕ := (if t<918454271 then (if t<857227263 then (if t<857227131 then (if t<857226751 then 5 else 17) else (if t<857227135 then 3 else (if t<857227231 then 5 else 7))) else (if t<899319807 then (if t<874897205 then 3 else 5) else (if t<918286097 then 3 else (if t<918454268 then 71 else 2)))) else (if t<1022818303 then (if t<944289266 then (if t<944288843 then 7 else 89) else (if t<985350151 then 2 else (if t<1022818287 then 6529 else 3))) else (if t<1073545215 then (if t<1022820351 then 13 else (if t<1073545183 then 3 else 1483)) else (if t<1073739775 then 3 else (if t<1073741823 then 5 else 3)))))
def w1111 (t : ℕ) : ℕ := (if t<1259051791 then (if t<1182793727 then (if t<1124036607 then (if t<1115275135 then 20047 else 5) else (if t<1126698287 then 3 else (if t<1182790343 then 11 else 7))) else (if t<1224605695 then (if t<1224605691 then 1697 else 3) else (if t<1238196011 then 5 else (if t<1238196575 then 13 else 5)))) else (if t<1285840847 then (if t<1285840127 then (if t<1259052355 then 29 else 5) else (if t<1285840697 then 11 else (if t<1285840703 then 433 else 7))) else (if t<1348978943 then (if t<1295704337 then 31 else (if t<1295941631 then 43 else 97)) else (if t<1348979711 then 13 else (if t<1478025227 then 191 else 7)))))
def w1132 (t : ℕ) : ℕ := (if t<1610608127 then (if t<1577053791 then (if t<1534227455 then (if t<1534227431 then 43 else 11) else (if t<1534230527 then 5 else (if t<1576769488 then 6547 else 2))) else (if t<1577058303 then (if t<1577056255 then 3 else 5) else (if t<1610317775 then 3 else (if t<1610317823 then 5 else 1663)))) else (if t<1650928767 then (if t<1610612735 then (if t<1610609567 then 349 else 7) else (if t<1645976647 then 5 else (if t<1650928015 then 7 else 5))) else (if t<1714453503 then (if t<1672912703 then 3 else (if t<1686054143 then 7 else 293)) else (if t<1714454263 then 3 else (if t<1714454271 then 181 else 3)))))
def w1153 (t : ℕ) : ℕ := (if t<2045636575 then (if t<1836908537 then (if t<1749794411 then (if t<1727922175 then 457 else 5) else (if t<1798638591 then 17 else (if t<1798639615 then 3 else 5))) else (if t<1888577687 then (if t<1836908543 then 59 else 19) else (if t<1888578533 then 151 else (if t<1970700303 then 43 else 3)))) else (if t<2147479423 then (if t<2045640703 then (if t<2045636607 then 5 else 3) else (if t<2147090367 then 89 else (if t<2147090431 then 3 else 7247))) else (if t<2333059213 then (if t<2230549503 then 17 else (if t<2248073215 then 3 else 5)) else (if t<2333059215 then 43 else (if t<2365582802 then 3 else 2)))))
def w1174 (t : ℕ) : ℕ := (if t<2571681407 then (if t<2476392023 then (if t<2449211383 then (if t<2365587455 then 8243 else 5) else (if t<2449211391 then 41 else (if t<2468964971 then 3 else 11))) else (if t<2518103583 then (if t<2476393151 then 7 else 15443) else (if t<2563934088 then 3 else (if t<2571680255 then 2 else 5)))) else (if t<3004528720 then (if t<2591883263 then (if t<2571681695 then 19 else 5) else (if t<2697959423 then 37 else (if t<2956050455 then 61 else 5))) else (if t<3068461055 then (if t<3068454863 then 2 else (if t<3068454911 then 23 else 659)) else (if t<3153538977 then 5 else (if t<3154107583 then 3 else 11)))))
def w1195 (t : ℕ) : ℕ := (if t<3372109823 then (if t<3221225471 then (if t<3220635551 then (if t<3154116607 then 3 else 17) else (if t<3220635647 then 7 else (if t<3221216255 then 2141 else 5))) else (if t<3301857535 then (if t<3291953295 then 431 else 3) else (if t<3345825407 then 5 else (if t<3372108287 then 199 else 17)))) else (if t<3499588820 then (if t<3428908527 then (if t<3428907007 then 7057 else 359) else (if t<3428908543 then 3 else (if t<3455211567 then 31 else 3))) else (if t<3597279231 then (if t<3499588823 then 2 else (if t<3597277183 then 67 else 467)) else (if t<3673817075 then 3 else (if t<3673817087 then 5 else 47)))))
def w1216 (t : ℕ) : ℕ := (if t<4294967295 then (if t<4294180735 then (if t<4091273151 then (if t<3777157067 then 5 else 5309) else (if t<4091273215 then 3 else (if t<4091281407 then 5 else 3))) else (if t<4294955005 then (if t<4294180863 then 5 else 3) else (if t<4294955007 then 5 else (if t<4294967293 then 3 else 9241)))) else (if t<4731161375 then (if t<4496144383 then (if t<4461100543 then 3 else 17) else (if t<4496146431 then 59 else (if t<4730308466 then 3 else 2))) else (if t<4898422783 then (if t<4731174911 then 5 else (if t<4898422767 then 23 else 3)) else (if t<4952784047 then 1129 else (if t<4952786303 then 2707 else 7589)))))
def w1237 (t : ℕ) : ℕ := (if t<6442432508 then (if t<6136909727 then (if t<5143362791 then (if t<5143360511 then 23 else 29) else (if t<5395918847 then 7 else (if t<6009057441 then 11 else 3))) else (if t<6308215167 then (if t<6307077955 then 13 else 5) else (if t<6308220805 then 3 else (if t<6308220807 then 5 else 3)))) else (if t<6603715071 then (if t<6442450940 then (if t<6442438271 then 2 else 59) else (if t<6442450943 then 2 else (if t<6603712063 then 101 else 13))) else (if t<6857814015 then (if t<6744216575 then 3 else (if t<6744219647 then 5 else 11)) else (if t<6857817055 then 3 else (if t<7194558463 then 5 else 10103)))))
def w1258 (t : ℕ) : ℕ := (if t<9460616933 then (if t<8589934587 then (if t<7554310751 then (if t<7347634175 then 11 else 5) else (if t<8588361471 then 13 else (if t<8589910015 then 3 else 5))) else (if t<8992288767 then (if t<8589934591 then 3 else 7) else (if t<8992292863 then 3 else (if t<9013586162 then 193 else 2)))) else (if t<9796845567 then (if t<9462331211 then (if t<9462331208 then 19 else 2) else (if t<9462349823 then 2861 else (if t<9796845535 then 797 else 5))) else (if t<10072414335 then (if t<9905568095 then 3 else (if t<9905572607 then 5 else 7)) else (if t<10072418800 then 3 else (if t<10286721023 then 2 else 101)))))
def w1279 (t : ℕ) : ℕ := (if t<12884901881 then (if t<12616441615 then (if t<12018114883 then (if t<10791837695 then 1087 else 5) else (if t<12273819455 then 67 else (if t<12614155911 then 5 else 3))) else (if t<12882542207 then (if t<12616466431 then 5 else 19) else (if t<12884865017 then 59 else (if t<12884876543 then 31 else 7)))) else (if t<13715634111 then (if t<13207424127 then (if t<12884901887 then 109 else 11) else (if t<13488439295 then 3 else (if t<13715628031 then 5 else 7))) else (if t<14695268303 then (if t<14389116880 then 3 else (if t<14389116927 then 2 else 3)) else (if t<14695268351 then 31 else (if t<15108621503 then 131 else 1693)))))
def w1300 (t : ℕ) : ℕ := (if t<18027172325 then (if t<17179835391 then (if t<16365092607 then (if t<16365092605 then 2 else 5) else (if t<17176722943 then 3 else (if t<17179820023 then 23 else 29))) else (if t<17179869183 then (if t<17179869175 then 3 else 5) else (if t<17984577535 then 3 else (if t<17984585727 then 5 else 3)))) else (if t<19811136191 then (if t<18924662423 then (if t<18921233867 then 5 else 5237) else (if t<18924699647 then 73 else (if t<19593691135 then 7 else 5))) else (if t<21583675391 then (if t<20144828671 then 7 else (if t<20511463368 then 11 else 2)) else (if t<24036229767 then 1093 else (if t<24547638908 then 3 else 2)))))
def w1321 (t : ℕ) : ℕ := (if t<29390536703 then (if t<25769803763 then (if t<25232883231 then (if t<25232883223 then 11 else 8089) else (if t<25765084415 then 3 else (if t<25769753087 then 5 else 13))) else (if t<26976866303 then (if t<25769803775 then 11 else 5) else (if t<27431256063 then 467 else (if t<28778233855 then 3 else 5)))) else (if t<34353445887 then (if t<31285427905 then (if t<30217243007 then 11 else 7) else (if t<32730185211 then 5 else (if t<32730185215 then 3 else 5))) else (if t<34359738367 then (if t<34359670783 then 3 else (if t<34359738351 then 33773 else 3)) else (if t<35969155071 then 31 else (if t<36054344651 then 3 else 13)))))
def w (t : ℕ) : ℕ := (if t<8387071 then (if t<185915 then (if t<23240 then (if t<3148 then (if t<1183 then (if t<812 then w0 t else w20 t) else (if t<1981 then w41 t else w62 t)) else (if t<8571 then (if t<4671 then w83 t else w104 t) else (if t<14522 then w125 t else w146 t))) else (if t<68801 then (if t<39242 then (if t<30075 then w167 t else w188 t) else (if t<54895 then w209 t else w230 t)) else (if t<109791 then (if t<93647 then w251 t else w272 t) else (if t<137215 then w293 t else w314 t)))) else (if t<1239201 then (if t<499453 then (if t<274431 then (if t<220831 then w335 t else w356 t) else (if t<393167 then w377 t else w398 t)) else (if t<816482 then (if t<619600 then w419 t else w440 t) else (if t<1040383 then w461 t else w482 t))) else (if t<3292580 then (if t<2097135 then (if t<1612251 then w503 t else w524 t) else (if t<2503923 then w545 t else w566 t)) else (if t<5299565 then (if t<4356543 then w587 t else w608 t) else (if t<6534911 then w629 t else w650 t))))) else (if t<394192383 then (if t<57403391 then (if t<23972351 then (if t<13069631 then (if t<9673445 then w671 t else w691 t) else (if t<17563063 then w712 t else w733 t)) else (if t<36962021 then (if t<26998783 then w754 t else w775 t) else (if t<49282977 then w796 t else w817 t))) else (if t<147822143 then (if t<100662500 then (if t<76537855 then w838 t else w859 t) else (if t<118963391 then w880 t else w901 t)) else (if t<237926687 then (if t<197132287 then w922 t else w943 t) else (if t<295697867 then w964 t else w985 t)))) else (if t<2365584383 then (if t<843027455 then (if t<562018303 then (if t<428613631 then w1006 t else w1027 t) else (if t<674489471 then w1048 t else w1069 t)) else (if t<1502264383 then (if t<1115274751 then w1090 t else w1111 t) else (if t<1727605783 then w1132 t else w1153 t))) else (if t<7347634151 then (if t<3777155375 then (if t<3154112511 then w1174 t else w1195 t) else (if t<5036207167 then w1216 t else w1237 t)) else (if t<15642713952 then (if t<10286725583 then w1258 t else w1279 t) else (if t<25228311823 then w1300 t else w1321 t))))))
def l0 : List ℕ := [563, 617, 743, 751, 761, 823, 883, 887, 991, 1087]
def l1 : List ℕ := [1487, 1523, 1531, 1597, 1607, 1663, 1741, 1951, 2143]
def l2 : List ℕ := [2927, 3251, 3301, 4327]
def l3 : List ℕ := [4943, 6143, 8191]
def l4 : List ℕ := [9343, 9781, 9887, 11467, 13183, 13723, 15493, 15607, 16381]
def l5 : List ℕ := [18047, 18541, 26161, 26717, 28031, 31231, 34303, 34403]
def l6 : List ℕ := [39551, 48767, 50263, 50383, 51431, 52321, 55207, 68071]
def l7 : List ℕ := [74167, 79103, 82811, 90227, 92957, 102107, 102911, 106871, 117371, 131071]
def l8 : List ℕ := [144383, 149503, 156511, 156971, 183487, 195071, 196583, 205817, 205823, 210943, 232367, 234743, 249727, 261433, 262111, 272287, 274423, 275207]
def l9 : List ℕ := [288767, 302297, 309823, 313931, 316391, 331241, 366787, 371831, 393143, 403063, 408431, 469487, 499423, 524221, 524287, 550181]
def l10 : List ℕ := [658703, 749183, 770047, 780287, 786431, 823271, 896927, 1048447, 1048573, 1100831]
def l11 : List ℕ := [1155071, 1209191, 1251961, 1599691, 1633703, 1646543, 1674271, 1756483, 1877951, 2091337, 2178271, 2195383]
def l12 : List ℕ := [2478403, 2511407, 2996537, 3079627, 3145721, 3267443, 3293183, 3348481, 3485641, 3587711, 4194271]
def l13 : List ℕ := [4619441, 4620281, 6291437, 6697087, 8713087]
def l14 : List ℕ := [9673511, 10538903, 12797347, 16777183]
def l15 : List ℕ := [19346891, 20091251, 25594693, 26788351, 33548287, 33554167]
def l16 : List ℕ := [38693783, 40182503, 52689191, 52689407, 59018087, 59481671, 63926143, 67108351]
def l17 : List ℕ := [73924511, 84311231, 100663097, 104557043, 118963343, 139409407]
def l18 : List ℕ := [168622367, 197096191, 201325001, 209114111, 210756863, 214306783, 281674571]
def l19 : List ℕ := [295644287, 306151423]
def l20 : List ℕ := [591395171, 805304831, 836456063, 836456351]
def l21 : List ℕ := [1166529607, 1672912127, 1686054911, 2147477503, 2147483647]
def l22 : List ℕ := [2365580687, 2697957887, 3154110403, 3428908927, 3941400607, 4461099007]
def l23 : List ℕ := [6441271103, 6442432511, 8182546303]
def l24 : List ℕ := [13207430143, 13488433151]
def l25 : List ℕ := [18924662417, 20573442047, 24547638911]
end OzanSearch.ReplayData

namespace OzanSearch.Table
open ReplayData
def ids0 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97]
def r0b0 : List Row := [(0,[0]),(1,[1, 98, 99, 100]),(2,[2, 101, 102, 103]),(3,[3, 104]),(4,[4, 105]),(5,[])]
def r0b1 : List Row := [(6,[]),(7,[7, 106, 107, 108]),(8,[8, 109, 110, 111]),(9,[]),(10,[]),(11,[])]
def r0b2 : List Row := [(12,[]),(13,[13, 112, 113, 114]),(14,[14, 115, 116, 117]),(15,[15, 118, 119, 120]),(16,[16, 121, 122, 123]),(17,[17, 124, 125, 126, 127, 128, 129, 130])]
def r0b3 : List Row := [(18,[18, 131, 132, 133, 134, 135, 136, 137]),(19,[138, 139, 140]),(20,[]),(21,[]),(22,[]),(23,[])]
def r0b4 : List Row := [(24,[]),(25,[141]),(26,[]),(27,[]),(28,[]),(29,[])]
def r0b5 : List Row := [(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[])]
def r0b6 : List Row := [(36,[]),(37,[]),(38,[]),(39,[]),(40,[]),(41,[])]
def r0b7 : List Row := [(42,[]),(43,[]),(44,[142, 143, 144, 145, 146, 147, 148]),(45,[]),(46,[]),(47,[])]
def r0b8 : List Row := [(48,[]),(49,[]),(50,[]),(51,[51, 149]),(52,[150]),(53,[151])]
def r0b9 : List Row := [(54,[]),(55,[]),(56,[]),(57,[]),(58,[]),(59,[])]
def r0b10 : List Row := [(60,[]),(61,[]),(62,[]),(63,[]),(64,[]),(65,[])]
def r0b11 : List Row := [(66,[]),(67,[]),(68,[]),(69,[]),(70,[]),(71,[])]
def r0b12 : List Row := [(72,[]),(73,[]),(74,[]),(75,[]),(76,[]),(77,[])]
def r0b13 : List Row := [(78,[]),(79,[]),(80,[]),(81,[]),(82,[]),(83,[])]
def r0b14 : List Row := [(84,[]),(85,[]),(86,[]),(87,[]),(88,[]),(89,[])]
def r0b15 : List Row := [(90,[]),(91,[]),(92,[]),(93,[]),(94,[]),(95,[])]
def r0b16 : List Row := [(96,[]),(97,[])]
def rows0 := r0b0 ++ r0b1 ++ r0b2 ++ r0b3 ++ r0b4 ++ r0b5 ++ r0b6 ++ r0b7 ++ r0b8 ++ r0b9 ++ r0b10 ++ r0b11 ++ r0b12 ++ r0b13 ++ r0b14 ++ r0b15 ++ r0b16
end OzanSearch.Table
namespace OzanSearch.Table
open ReplayData
def ids1 : List ℕ := [0, 1, 98, 99, 100, 2, 101, 102, 103, 3, 104, 4, 105, 7, 106, 107, 108, 8, 109, 110, 111, 13, 112, 113, 114, 14, 115, 116, 117, 15, 118, 119, 120, 16, 121, 122, 123, 17, 124, 125, 126, 127, 128, 129, 130, 18, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 51, 149, 150, 151]
def r1b0 : List Row := [(0,[0, 152, 153]),(1,[1, 157]),(98,[98, 155]),(99,[99, 154]),(100,[100, 156]),(2,[])]
def r1b1 : List Row := [(101,[161, 162, 163]),(102,[102, 158, 159, 160]),(103,[164, 165, 166]),(3,[171, 172, 173]),(104,[104, 167, 168, 169, 170]),(4,[])]
def r1b2 : List Row := [(105,[174, 175, 176, 177]),(7,[]),(106,[]),(107,[]),(108,[]),(8,[])]
def r1b3 : List Row := [(109,[]),(110,[]),(111,[]),(13,[13]),(112,[112]),(113,[113])]
def r1b4 : List Row := [(114,[114]),(14,[]),(115,[]),(116,[116]),(117,[]),(15,[])]
def r1b5 : List Row := [(118,[]),(119,[119, 178]),(120,[]),(16,[]),(121,[]),(122,[])]
def r1b6 : List Row := [(123,[]),(17,[]),(124,[]),(125,[]),(126,[]),(127,[])]
def r1b7 : List Row := [(128,[]),(129,[]),(130,[]),(18,[]),(131,[]),(132,[])]
def r1b8 : List Row := [(133,[]),(134,[]),(135,[]),(136,[]),(137,[]),(138,[])]
def r1b9 : List Row := [(139,[]),(140,[]),(141,[]),(142,[]),(143,[]),(144,[])]
def r1b10 : List Row := [(145,[]),(146,[]),(147,[]),(148,[]),(51,[]),(149,[])]
def r1b11 : List Row := [(150,[]),(151,[])]
def rows1 := r1b0 ++ r1b1 ++ r1b2 ++ r1b3 ++ r1b4 ++ r1b5 ++ r1b6 ++ r1b7 ++ r1b8 ++ r1b9 ++ r1b10 ++ r1b11
end OzanSearch.Table
namespace OzanSearch.Table
open ReplayData
def ids2 : List ℕ := [0, 152, 153, 1, 98, 99, 154, 155, 100, 156, 157, 102, 158, 159, 160, 161, 162, 163, 164, 165, 166, 104, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 13, 112, 113, 114, 116, 119, 178]
def r2b0 : List Row := [(0,[0]),(152,[152]),(153,[153]),(1,[]),(98,[]),(99,[])]
def r2b1 : List Row := [(154,[]),(155,[]),(100,[]),(156,[]),(157,[]),(102,[])]
def r2b2 : List Row := [(158,[]),(159,[]),(160,[]),(161,[]),(162,[]),(163,[])]
def r2b3 : List Row := [(164,[]),(165,[]),(166,[]),(104,[]),(167,[]),(168,[])]
def r2b4 : List Row := [(169,[]),(170,[]),(171,[]),(172,[]),(173,[]),(174,[])]
def r2b5 : List Row := [(175,[]),(176,[]),(177,[]),(13,[]),(112,[]),(113,[])]
def r2b6 : List Row := [(114,[]),(116,[]),(119,[]),(178,[])]
def rows2 := r2b0 ++ r2b1 ++ r2b2 ++ r2b3 ++ r2b4 ++ r2b5 ++ r2b6
end OzanSearch.Table
namespace OzanSearch.Table
open ReplayData
def ids3 : List ℕ := [0, 152, 153]
def r3b0 : List Row := [(0,[0, 181]),(152,[152, 179]),(153,[153, 180])]
def rows3 := r3b0
end OzanSearch.Table
namespace OzanSearch.Table
open ReplayData
def ids4 : List ℕ := [0, 152, 179, 153, 180, 181]
def r4b0 : List Row := [(0,[0, 317, 318, 319, 320, 321, 322, 323, 324, 325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336]),(152,[152, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227]),(179,[179, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212]),(153,[153, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273]),(180,[180, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258]),(181,[181, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 302, 303, 304, 305, 306, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316])]
def rows4 := r4b0
end OzanSearch.Table
namespace OzanSearch.Table
open ReplayData
def ids5 : List ℕ := [0, 152, 179, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 153, 180, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 181, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 302, 303, 304, 305, 306, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 323, 324, 325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336]
def r5b0 : List Row := [(0,[]),(152,[152, 433, 434, 435, 436, 437]),(179,[179, 399, 400, 401, 402, 403]),(182,[182, 349, 350, 351]),(183,[183, 339]),(184,[184, 337])]
def r5b1 : List Row := [(185,[185]),(186,[186, 338]),(187,[187, 343, 344, 345]),(188,[188, 340, 341, 342]),(189,[189, 346, 347, 348]),(190,[190, 355])]
def r5b2 : List Row := [(191,[191]),(192,[192]),(193,[193]),(194,[194]),(195,[195, 353]),(196,[196, 352])]
def r5b3 : List Row := [(197,[197, 354]),(198,[198, 369, 370, 371]),(199,[199, 359]),(200,[200, 357]),(201,[201, 356]),(202,[202, 358])]
def r5b4 : List Row := [(203,[203, 363, 364, 365]),(204,[204, 360, 361, 362]),(205,[205, 366, 367, 368]),(206,[206, 381, 382, 383]),(207,[207, 375, 376, 377]),(208,[208, 372, 373, 374])]
def r5b5 : List Row := [(209,[209, 378, 379, 380]),(210,[210, 389, 390, 391, 392, 393]),(211,[211, 384, 385, 386, 387, 388]),(212,[212, 394, 395, 396, 397, 398]),(213,[213, 409, 410, 411]),(214,[214, 405])]
def r5b6 : List Row := [(215,[215, 404]),(216,[216, 406, 407, 408]),(217,[217, 413]),(218,[218]),(219,[219]),(220,[220, 412])]
def r5b7 : List Row := [(221,[221, 419, 420, 421]),(222,[222, 415]),(223,[223, 414]),(224,[224, 416, 417, 418]),(225,[225, 425, 426, 427]),(226,[226, 422, 423, 424])]
def r5b8 : List Row := [(227,[227, 428, 429, 430, 431, 432]),(153,[153, 493, 494, 495, 496, 497]),(180,[180, 473, 474, 475, 476, 477]),(228,[228, 445, 446, 447]),(229,[229, 439]),(230,[230])]
def r5b9 : List Row := [(231,[231]),(232,[232, 438]),(233,[233, 441]),(234,[234]),(235,[235]),(236,[236, 440])]
def r5b10 : List Row := [(237,[237]),(238,[238]),(239,[239, 442, 443, 444]),(240,[240, 452, 453]),(241,[241, 449]),(242,[242, 448])]
def r5b11 : List Row := [(243,[243, 450, 451]),(244,[244, 459, 460, 461]),(245,[245, 455]),(246,[246]),(247,[247]),(248,[248, 454])]
def r5b12 : List Row := [(249,[249]),(250,[250]),(251,[251, 456, 457, 458]),(252,[252, 465, 466, 467]),(253,[253]),(254,[254])]
def r5b13 : List Row := [(255,[255, 462, 463, 464]),(256,[256]),(257,[257]),(258,[258, 468, 469, 470, 471, 472]),(259,[259, 480, 481, 482]),(260,[260, 478])]
def r5b14 : List Row := [(261,[261]),(262,[262, 479]),(263,[263]),(264,[264]),(265,[265, 484, 485]),(266,[266, 483])]
def r5b15 : List Row := [(267,[267, 487, 488, 489]),(268,[268, 486]),(269,[269]),(270,[270]),(271,[271, 490, 491, 492]),(272,[272])]
def r5b16 : List Row := [(273,[273]),(181,[]),(274,[]),(275,[]),(276,[]),(277,[277, 498])]
def r5b17 : List Row := [(278,[]),(279,[]),(280,[]),(281,[499]),(282,[500, 501, 502]),(283,[])]
def r5b18 : List Row := [(284,[]),(285,[]),(286,[]),(287,[]),(288,[]),(289,[])]
def r5b19 : List Row := [(290,[]),(291,[]),(292,[]),(293,[]),(294,[]),(295,[])]
def r5b20 : List Row := [(296,[]),(297,[]),(298,[]),(299,[]),(300,[]),(301,[])]
def r5b21 : List Row := [(302,[]),(303,[]),(304,[]),(305,[]),(306,[]),(307,[])]
def r5b22 : List Row := [(308,[]),(309,[]),(310,[]),(311,[]),(312,[]),(313,[])]
def r5b23 : List Row := [(314,[]),(315,[]),(316,[]),(317,[]),(318,[]),(319,[])]
def r5b24 : List Row := [(320,[]),(321,[]),(322,[]),(323,[]),(324,[]),(325,[])]
def r5b25 : List Row := [(326,[]),(327,[]),(328,[]),(329,[]),(330,[]),(331,[])]
def r5b26 : List Row := [(332,[]),(333,[]),(334,[]),(335,[]),(336,[])]
def rows5 := r5b0 ++ r5b1 ++ r5b2 ++ r5b3 ++ r5b4 ++ r5b5 ++ r5b6 ++ r5b7 ++ r5b8 ++ r5b9 ++ r5b10 ++ r5b11 ++ r5b12 ++ r5b13 ++ r5b14 ++ r5b15 ++ r5b16 ++ r5b17 ++ r5b18 ++ r5b19 ++ r5b20 ++ r5b21 ++ r5b22 ++ r5b23 ++ r5b24 ++ r5b25 ++ r5b26
end OzanSearch.Table
namespace OzanSearch.Table
open ReplayData
def ids6 : List ℕ := [152, 179, 182, 183, 184, 185, 337, 186, 338, 339, 187, 188, 340, 341, 342, 343, 344, 345, 189, 346, 347, 348, 349, 350, 351, 190, 191, 192, 193, 194, 195, 196, 352, 353, 197, 354, 355, 198, 199, 200, 201, 356, 357, 202, 358, 359, 203, 204, 360, 361, 362, 363, 364, 365, 205, 366, 367, 368, 369, 370, 371, 206, 207, 208, 372, 373, 374, 375, 376, 377, 209, 378, 379, 380, 381, 382, 383, 210, 211, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 212, 394, 395, 396, 397, 398, 399, 400, 401, 402, 403, 213, 214, 215, 404, 405, 216, 406, 407, 408, 409, 410, 411, 217, 218, 219, 220, 412, 413, 221, 222, 223, 414, 415, 224, 416, 417, 418, 419, 420, 421, 225, 226, 422, 423, 424, 425, 426, 427, 227, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 153, 180, 228, 229, 230, 231, 232, 438, 439, 233, 234, 235, 236, 440, 441, 237, 238, 239, 442, 443, 444, 445, 446, 447, 240, 241, 242, 448, 449, 243, 450, 451, 452, 453, 244, 245, 246, 247, 248, 454, 455, 249, 250, 251, 456, 457, 458, 459, 460, 461, 252, 253, 254, 255, 462, 463, 464, 465, 466, 467, 256, 257, 258, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 259, 260, 261, 478, 262, 263, 479, 264, 480, 481, 482, 265, 266, 483, 484, 485, 267, 268, 269, 486, 270, 487, 488, 489, 271, 272, 490, 491, 492, 273, 493, 494, 495, 496, 497, 277, 498, 499, 500, 501, 502]
def r6b0 : List Row := [(152,[]),(179,[]),(182,[182, 535, 536, 537]),(183,[183, 508, 509]),(184,[184, 504, 505]),(185,[185, 503])]
def r6b1 : List Row := [(337,[337]),(186,[186, 506, 507]),(338,[338]),(339,[339]),(187,[187, 521, 522, 523]),(188,[188, 514, 515, 516])]
def r6b2 : List Row := [(340,[340, 511, 512, 513]),(341,[341, 510]),(342,[342]),(343,[343, 518, 519, 520]),(344,[344, 517]),(345,[345])]
def r6b3 : List Row := [(189,[189, 528, 529, 530]),(346,[346, 525, 526, 527]),(347,[347, 524]),(348,[348]),(349,[349, 532, 533, 534]),(350,[350, 531])]
def r6b4 : List Row := [(351,[351]),(190,[190]),(191,[191]),(192,[192]),(193,[193]),(194,[194])]
def r6b5 : List Row := [(195,[195]),(196,[196]),(352,[352, 538]),(353,[353, 539]),(197,[197]),(354,[354, 540])]
def r6b6 : List Row := [(355,[355, 541]),(198,[198, 556, 557]),(199,[199, 545]),(200,[200, 543]),(201,[201, 542]),(356,[356])]
def r6b7 : List Row := [(357,[357]),(202,[202, 544]),(358,[358]),(359,[359]),(203,[203, 550, 551]),(204,[204, 547, 548])]
def r6b8 : List Row := [(360,[360, 546]),(361,[361]),(362,[362]),(363,[363, 549]),(364,[364]),(365,[365])]
def r6b9 : List Row := [(205,[205, 553, 554]),(366,[366, 552]),(367,[367]),(368,[368]),(369,[369, 555]),(370,[370])]
def r6b10 : List Row := [(371,[371]),(206,[206]),(207,[207, 564, 565]),(208,[208, 560, 561]),(372,[372, 559]),(373,[373, 558])]
def r6b11 : List Row := [(374,[374]),(375,[375, 563]),(376,[376, 562]),(377,[377]),(209,[209, 568, 569]),(378,[378, 567])]
def r6b12 : List Row := [(379,[379, 566]),(380,[380]),(381,[381, 571]),(382,[382, 570]),(383,[383]),(210,[210, 587, 588, 589])]
def r6b13 : List Row := [(211,[211, 578, 579, 580]),(384,[384, 572, 573]),(385,[385]),(386,[386, 575, 576, 577]),(387,[387, 574]),(388,[388])]
def r6b14 : List Row := [(389,[389, 581, 582]),(390,[390]),(391,[391, 584, 585, 586]),(392,[392, 583]),(393,[393]),(212,[212, 596, 597, 598])]
def r6b15 : List Row := [(394,[394, 590, 591]),(395,[395]),(396,[396, 593, 594, 595]),(397,[397, 592]),(398,[398]),(399,[])]
def r6b16 : List Row := [(400,[400]),(401,[]),(402,[402, 599]),(403,[]),(213,[]),(214,[])]
def r6b17 : List Row := [(215,[215, 600, 601]),(404,[404]),(405,[405]),(216,[]),(406,[603, 604]),(407,[407, 602])]
def r6b18 : List Row := [(408,[408]),(409,[]),(410,[]),(411,[]),(217,[]),(218,[])]
def r6b19 : List Row := [(219,[219]),(220,[]),(412,[]),(413,[]),(221,[]),(222,[])]
def r6b20 : List Row := [(223,[]),(414,[414]),(415,[]),(224,[]),(416,[]),(417,[417])]
def r6b21 : List Row := [(418,[]),(419,[]),(420,[]),(421,[]),(225,[]),(226,[])]
def r6b22 : List Row := [(422,[]),(423,[]),(424,[]),(425,[]),(426,[]),(427,[])]
def r6b23 : List Row := [(227,[]),(428,[]),(429,[]),(430,[]),(431,[]),(432,[])]
def r6b24 : List Row := [(433,[]),(434,[]),(435,[]),(436,[]),(437,[]),(153,[])]
def r6b25 : List Row := [(180,[]),(228,[228, 612]),(229,[229]),(230,[230]),(231,[231]),(232,[232])]
def r6b26 : List Row := [(438,[438, 605]),(439,[439, 606]),(233,[233]),(234,[234]),(235,[235]),(236,[236])]
def r6b27 : List Row := [(440,[440]),(441,[441]),(237,[237]),(238,[238]),(239,[239, 609]),(442,[442, 608])]
def r6b28 : List Row := [(443,[443, 607]),(444,[444]),(445,[445, 611]),(446,[446, 610]),(447,[447]),(240,[])]
def r6b29 : List Row := [(241,[241]),(242,[242]),(448,[448]),(449,[449]),(243,[243]),(450,[450])]
def r6b30 : List Row := [(451,[451, 613]),(452,[452]),(453,[614]),(244,[]),(245,[245]),(246,[246])]
def r6b31 : List Row := [(247,[247]),(248,[248]),(454,[454]),(455,[455]),(249,[249]),(250,[250])]
def r6b32 : List Row := [(251,[251]),(456,[456]),(457,[457]),(458,[458]),(459,[459]),(460,[460])]
def r6b33 : List Row := [(461,[461]),(252,[]),(253,[]),(254,[254]),(255,[255, 617]),(462,[462, 616])]
def r6b34 : List Row := [(463,[463, 615]),(464,[464]),(465,[]),(466,[466, 618]),(467,[]),(256,[])]
def r6b35 : List Row := [(257,[257]),(258,[]),(468,[468]),(469,[469]),(470,[620]),(471,[471, 619])]
def r6b36 : List Row := [(472,[472]),(473,[]),(474,[]),(475,[]),(476,[]),(477,[])]
def r6b37 : List Row := [(259,[]),(260,[]),(261,[261]),(478,[]),(262,[]),(263,[])]
def r6b38 : List Row := [(479,[]),(264,[]),(480,[]),(481,[]),(482,[]),(265,[])]
def r6b39 : List Row := [(266,[]),(483,[]),(484,[]),(485,[]),(267,[]),(268,[])]
def r6b40 : List Row := [(269,[]),(486,[]),(270,[]),(487,[]),(488,[]),(489,[])]
def r6b41 : List Row := [(271,[]),(272,[]),(490,[]),(491,[]),(492,[]),(273,[])]
def r6b42 : List Row := [(493,[]),(494,[]),(495,[]),(496,[]),(497,[]),(277,[])]
def r6b43 : List Row := [(498,[]),(499,[]),(500,[]),(501,[]),(502,[])]
def rows6 := r6b0 ++ r6b1 ++ r6b2 ++ r6b3 ++ r6b4 ++ r6b5 ++ r6b6 ++ r6b7 ++ r6b8 ++ r6b9 ++ r6b10 ++ r6b11 ++ r6b12 ++ r6b13 ++ r6b14 ++ r6b15 ++ r6b16 ++ r6b17 ++ r6b18 ++ r6b19 ++ r6b20 ++ r6b21 ++ r6b22 ++ r6b23 ++ r6b24 ++ r6b25 ++ r6b26 ++ r6b27 ++ r6b28 ++ r6b29 ++ r6b30 ++ r6b31 ++ r6b32 ++ r6b33 ++ r6b34 ++ r6b35 ++ r6b36 ++ r6b37 ++ r6b38 ++ r6b39 ++ r6b40 ++ r6b41 ++ r6b42 ++ r6b43
end OzanSearch.Table
namespace OzanSearch.Table
open ReplayData
def ids7 : List ℕ := [182, 183, 184, 185, 503, 337, 504, 505, 186, 338, 506, 507, 339, 508, 509, 187, 188, 340, 341, 510, 511, 512, 513, 342, 514, 515, 516, 343, 344, 517, 518, 519, 520, 345, 521, 522, 523, 189, 346, 347, 524, 525, 526, 527, 348, 528, 529, 530, 349, 350, 531, 532, 533, 534, 351, 535, 536, 537, 190, 191, 192, 193, 194, 195, 196, 352, 538, 353, 539, 197, 354, 540, 355, 541, 198, 199, 200, 201, 356, 542, 357, 543, 202, 358, 544, 359, 545, 203, 204, 360, 361, 546, 362, 547, 548, 363, 364, 549, 365, 550, 551, 205, 366, 367, 552, 368, 553, 554, 369, 370, 555, 371, 556, 557, 206, 207, 208, 372, 373, 558, 559, 374, 560, 561, 375, 376, 562, 563, 377, 564, 565, 209, 378, 379, 566, 567, 380, 568, 569, 381, 382, 570, 571, 383, 210, 211, 384, 385, 572, 573, 386, 387, 574, 575, 576, 577, 388, 578, 579, 580, 389, 390, 581, 582, 391, 392, 583, 584, 585, 586, 393, 587, 588, 589, 212, 394, 395, 590, 591, 396, 397, 592, 593, 594, 595, 398, 596, 597, 598, 400, 402, 599, 215, 404, 600, 601, 405, 407, 602, 603, 604, 408, 219, 414, 417, 228, 229, 230, 231, 232, 438, 605, 439, 606, 233, 234, 235, 236, 440, 441, 237, 238, 239, 442, 443, 607, 608, 444, 609, 445, 446, 610, 611, 447, 612, 241, 242, 448, 449, 243, 450, 451, 613, 452, 614, 245, 246, 247, 248, 454, 455, 249, 250, 251, 456, 457, 458, 459, 460, 461, 254, 255, 462, 463, 615, 616, 464, 617, 466, 618, 257, 468, 469, 471, 619, 620, 472, 261]
def r7b0 : List Row := [(182,[]),(183,[183, 633]),(184,[184, 625]),(185,[185, 621]),(503,[503]),(337,[337, 622])]
def r7b1 : List Row := [(504,[504, 623]),(505,[505, 624]),(186,[186, 629]),(338,[338, 626]),(506,[506, 627]),(507,[507, 628])]
def r7b2 : List Row := [(339,[339, 630]),(508,[508, 631]),(509,[509, 632]),(187,[655]),(188,[188, 644]),(340,[340, 639])]
def r7b3 : List Row := [(341,[341, 635]),(510,[510, 634]),(511,[511, 637]),(512,[512, 636]),(513,[513, 638]),(342,[342, 640])]
def r7b4 : List Row := [(514,[514, 641]),(515,[515, 642]),(516,[516, 643]),(343,[343, 650]),(344,[344, 646]),(517,[517, 645])]
def r7b5 : List Row := [(518,[518, 648]),(519,[519, 647]),(520,[520, 649]),(345,[345, 651]),(521,[652]),(522,[653])]
def r7b6 : List Row := [(523,[654]),(189,[666]),(346,[346, 661]),(347,[347, 657]),(524,[524, 656]),(525,[525, 659])]
def r7b7 : List Row := [(526,[526, 658]),(527,[527, 660]),(348,[348, 662]),(528,[663]),(529,[664]),(530,[665])]
def r7b8 : List Row := [(349,[]),(350,[]),(531,[667]),(532,[]),(533,[]),(534,[])]
def r7b9 : List Row := [(351,[]),(535,[]),(536,[]),(537,[]),(190,[]),(191,[671])]
def r7b10 : List Row := [(192,[192, 669]),(193,[193, 668]),(194,[194, 670]),(195,[]),(196,[196, 674]),(352,[352, 673])]
def r7b11 : List Row := [(538,[538, 672]),(353,[676]),(539,[539, 675]),(197,[]),(354,[678]),(540,[540, 677])]
def r7b12 : List Row := [(355,[]),(541,[]),(198,[]),(199,[]),(200,[200, 684]),(201,[201, 681])]
def r7b13 : List Row := [(356,[356, 679]),(542,[542, 680]),(357,[357, 682]),(543,[543, 683]),(202,[202, 687]),(358,[358, 685])]
def r7b14 : List Row := [(544,[544, 686]),(359,[688]),(545,[]),(203,[]),(204,[204, 699, 700, 701]),(360,[360, 691])]
def r7b15 : List Row := [(361,[361, 689]),(546,[546, 690]),(362,[362, 692, 693, 694]),(547,[547, 695, 696, 697]),(548,[548, 698]),(363,[704])]
def r7b16 : List Row := [(364,[364, 702]),(549,[549, 703]),(365,[705, 706]),(550,[]),(551,[]),(205,[])]
def r7b17 : List Row := [(366,[709]),(367,[367, 707]),(552,[708]),(368,[710, 711]),(553,[]),(554,[])]
def r7b18 : List Row := [(369,[]),(370,[]),(555,[]),(371,[]),(556,[]),(557,[])]
def r7b19 : List Row := [(206,[]),(207,[]),(208,[208, 719]),(372,[372, 715]),(373,[373, 713]),(558,[558, 712])]
def r7b20 : List Row := [(559,[559, 714]),(374,[374, 716]),(560,[560, 717]),(561,[561, 718]),(375,[]),(376,[721])]
def r7b21 : List Row := [(562,[562, 720]),(563,[722]),(377,[]),(564,[]),(565,[]),(209,[])]
def r7b22 : List Row := [(378,[]),(379,[724]),(566,[566, 723]),(567,[725]),(380,[]),(568,[])]
def r7b23 : List Row := [(569,[]),(381,[]),(382,[]),(570,[]),(571,[]),(383,[])]
def r7b24 : List Row := [(210,[]),(211,[]),(384,[729]),(385,[385, 726]),(572,[727]),(573,[728])]
def r7b25 : List Row := [(386,[]),(387,[731]),(574,[574, 730]),(575,[]),(576,[732]),(577,[733])]
def r7b26 : List Row := [(388,[]),(578,[]),(579,[]),(580,[]),(389,[]),(390,[])]
def r7b27 : List Row := [(581,[]),(582,[]),(391,[]),(392,[]),(583,[]),(584,[])]
def r7b28 : List Row := [(585,[]),(586,[]),(393,[]),(587,[]),(588,[]),(589,[])]
def r7b29 : List Row := [(212,[]),(394,[]),(395,[]),(590,[]),(591,[]),(396,[])]
def r7b30 : List Row := [(397,[]),(592,[]),(593,[]),(594,[]),(595,[]),(398,[])]
def r7b31 : List Row := [(596,[]),(597,[]),(598,[]),(400,[]),(402,[]),(599,[])]
def r7b32 : List Row := [(215,[]),(404,[]),(600,[]),(601,[]),(405,[]),(407,[])]
def r7b33 : List Row := [(602,[]),(603,[]),(604,[]),(408,[]),(219,[]),(414,[])]
def r7b34 : List Row := [(417,[]),(228,[]),(229,[]),(230,[230, 735]),(231,[231, 734]),(232,[232, 738])]
def r7b35 : List Row := [(438,[438, 737]),(605,[605, 736]),(439,[]),(606,[739]),(233,[]),(234,[234, 741])]
def r7b36 : List Row := [(235,[235, 740]),(236,[236, 743]),(440,[440, 742]),(441,[744]),(237,[]),(238,[745])]
def r7b37 : List Row := [(239,[]),(442,[]),(443,[747]),(607,[607, 746]),(608,[748]),(444,[])]
def r7b38 : List Row := [(609,[]),(445,[]),(446,[]),(610,[]),(611,[]),(447,[])]
def r7b39 : List Row := [(612,[]),(241,[]),(242,[750, 751]),(448,[448, 749]),(449,[]),(243,[])]
def r7b40 : List Row := [(450,[]),(451,[]),(613,[]),(452,[]),(614,[]),(245,[])]
def r7b41 : List Row := [(246,[]),(247,[247, 752]),(248,[]),(454,[753]),(455,[]),(249,[])]
def r7b42 : List Row := [(250,[]),(251,[]),(456,[]),(457,[754]),(458,[]),(459,[])]
def r7b43 : List Row := [(460,[]),(461,[]),(254,[]),(255,[]),(462,[]),(463,[])]
def r7b44 : List Row := [(615,[]),(616,[]),(464,[]),(617,[]),(466,[]),(618,[])]
def r7b45 : List Row := [(257,[]),(468,[]),(469,[]),(471,[]),(619,[]),(620,[])]
def r7b46 : List Row := [(472,[]),(261,[])]
def rows7 := r7b0 ++ r7b1 ++ r7b2 ++ r7b3 ++ r7b4 ++ r7b5 ++ r7b6 ++ r7b7 ++ r7b8 ++ r7b9 ++ r7b10 ++ r7b11 ++ r7b12 ++ r7b13 ++ r7b14 ++ r7b15 ++ r7b16 ++ r7b17 ++ r7b18 ++ r7b19 ++ r7b20 ++ r7b21 ++ r7b22 ++ r7b23 ++ r7b24 ++ r7b25 ++ r7b26 ++ r7b27 ++ r7b28 ++ r7b29 ++ r7b30 ++ r7b31 ++ r7b32 ++ r7b33 ++ r7b34 ++ r7b35 ++ r7b36 ++ r7b37 ++ r7b38 ++ r7b39 ++ r7b40 ++ r7b41 ++ r7b42 ++ r7b43 ++ r7b44 ++ r7b45 ++ r7b46
end OzanSearch.Table
namespace OzanSearch.Table
open ReplayData
def ids8 : List ℕ := [183, 184, 185, 503, 621, 337, 622, 504, 623, 505, 624, 625, 186, 338, 626, 506, 627, 507, 628, 629, 339, 630, 508, 631, 509, 632, 633, 188, 340, 341, 510, 634, 635, 511, 512, 636, 637, 513, 638, 639, 342, 640, 514, 641, 515, 642, 516, 643, 644, 343, 344, 517, 645, 646, 518, 519, 647, 648, 520, 649, 650, 345, 651, 652, 653, 654, 655, 346, 347, 524, 656, 657, 525, 526, 658, 659, 527, 660, 661, 348, 662, 663, 664, 665, 666, 667, 192, 193, 668, 669, 194, 670, 671, 196, 352, 538, 672, 673, 674, 539, 675, 676, 540, 677, 678, 200, 201, 356, 679, 542, 680, 681, 357, 682, 543, 683, 684, 202, 358, 685, 544, 686, 687, 688, 204, 360, 361, 689, 546, 690, 691, 362, 692, 693, 694, 547, 695, 696, 697, 548, 698, 699, 700, 701, 364, 702, 549, 703, 704, 705, 706, 367, 707, 708, 709, 710, 711, 208, 372, 373, 558, 712, 713, 559, 714, 715, 374, 716, 560, 717, 561, 718, 719, 562, 720, 721, 722, 566, 723, 724, 725, 385, 726, 727, 728, 729, 574, 730, 731, 732, 733, 230, 231, 734, 735, 232, 438, 605, 736, 737, 738, 739, 234, 235, 740, 741, 236, 440, 742, 743, 744, 745, 607, 746, 747, 748, 448, 749, 750, 751, 247, 752, 753, 754]
def r8b0 : List Row := [(183,[]),(184,[]),(185,[185, 756]),(503,[503]),(621,[621, 755]),(337,[337, 760, 761, 762])]
def r8b1 : List Row := [(622,[622, 757, 758, 759]),(504,[504, 764]),(623,[623, 763]),(505,[766]),(624,[624, 765]),(625,[625, 767, 768, 769])]
def r8b2 : List Row := [(186,[]),(338,[338, 773, 774, 775]),(626,[626, 770, 771, 772]),(506,[506, 777]),(627,[627, 776]),(507,[779])]
def r8b3 : List Row := [(628,[628, 778]),(629,[629, 780, 781, 782, 783]),(339,[]),(630,[]),(508,[]),(631,[])]
def r8b4 : List Row := [(509,[]),(632,[]),(633,[]),(188,[]),(340,[340]),(341,[341, 786])]
def r8b5 : List Row := [(510,[510, 784]),(634,[634]),(635,[635, 785]),(511,[511]),(512,[512]),(636,[636])]
def r8b6 : List Row := [(637,[637]),(513,[513]),(638,[638]),(639,[639]),(342,[342, 790, 791, 792]),(640,[640, 787, 788, 789])]
def r8b7 : List Row := [(514,[]),(641,[641, 793]),(515,[]),(642,[642]),(516,[]),(643,[794])]
def r8b8 : List Row := [(644,[]),(343,[]),(344,[]),(517,[798]),(645,[645, 795, 796, 797]),(646,[])]
def r8b9 : List Row := [(518,[]),(519,[]),(647,[]),(648,[]),(520,[]),(649,[])]
def r8b10 : List Row := [(650,[]),(345,[]),(651,[]),(652,[]),(653,[]),(654,[])]
def r8b11 : List Row := [(655,[]),(346,[]),(347,[]),(524,[802]),(656,[656, 799, 800, 801]),(657,[])]
def r8b12 : List Row := [(525,[]),(526,[]),(658,[]),(659,[]),(527,[]),(660,[])]
def r8b13 : List Row := [(661,[]),(348,[]),(662,[]),(663,[]),(664,[]),(665,[])]
def r8b14 : List Row := [(666,[]),(667,[]),(192,[]),(193,[193]),(668,[668]),(669,[])]
def r8b15 : List Row := [(194,[]),(670,[]),(671,[]),(196,[]),(352,[]),(538,[538])]
def r8b16 : List Row := [(672,[672]),(673,[673]),(674,[]),(539,[]),(675,[]),(676,[])]
def r8b17 : List Row := [(540,[]),(677,[]),(678,[]),(200,[]),(201,[201, 806]),(356,[356, 804])]
def r8b18 : List Row := [(679,[679, 803]),(542,[542]),(680,[680]),(681,[681, 805]),(357,[]),(682,[807])]
def r8b19 : List Row := [(543,[]),(683,[]),(684,[]),(202,[]),(358,[]),(685,[])]
def r8b20 : List Row := [(544,[]),(686,[]),(687,[]),(688,[]),(204,[]),(360,[])]
def r8b21 : List Row := [(361,[361, 809]),(689,[689, 808]),(546,[546]),(690,[690]),(691,[691]),(362,[])]
def r8b22 : List Row := [(692,[]),(693,[]),(694,[810]),(547,[]),(695,[]),(696,[])]
def r8b23 : List Row := [(697,[]),(548,[]),(698,[]),(699,[]),(700,[]),(701,[])]
def r8b24 : List Row := [(364,[]),(702,[]),(549,[]),(703,[]),(704,[]),(705,[])]
def r8b25 : List Row := [(706,[]),(367,[]),(707,[]),(708,[]),(709,[]),(710,[])]
def r8b26 : List Row := [(711,[]),(208,[]),(372,[]),(373,[]),(558,[558, 812]),(712,[712, 811])]
def r8b27 : List Row := [(713,[713, 813]),(559,[]),(714,[714]),(715,[]),(374,[]),(716,[])]
def r8b28 : List Row := [(560,[]),(717,[]),(561,[]),(718,[]),(719,[]),(562,[])]
def r8b29 : List Row := [(720,[]),(721,[]),(722,[]),(566,[]),(723,[]),(724,[])]
def r8b30 : List Row := [(725,[]),(385,[]),(726,[]),(727,[]),(728,[]),(729,[])]
def r8b31 : List Row := [(574,[]),(730,[]),(731,[]),(732,[]),(733,[]),(230,[])]
def r8b32 : List Row := [(231,[231]),(734,[734]),(735,[]),(232,[]),(438,[]),(605,[])]
def r8b33 : List Row := [(736,[736]),(737,[]),(738,[]),(739,[]),(234,[]),(235,[235])]
def r8b34 : List Row := [(740,[740]),(741,[]),(236,[]),(440,[]),(742,[]),(743,[])]
def r8b35 : List Row := [(744,[]),(745,[]),(607,[]),(746,[]),(747,[]),(748,[])]
def r8b36 : List Row := [(448,[]),(749,[]),(750,[]),(751,[]),(247,[]),(752,[])]
def r8b37 : List Row := [(753,[]),(754,[])]
def rows8 := r8b0 ++ r8b1 ++ r8b2 ++ r8b3 ++ r8b4 ++ r8b5 ++ r8b6 ++ r8b7 ++ r8b8 ++ r8b9 ++ r8b10 ++ r8b11 ++ r8b12 ++ r8b13 ++ r8b14 ++ r8b15 ++ r8b16 ++ r8b17 ++ r8b18 ++ r8b19 ++ r8b20 ++ r8b21 ++ r8b22 ++ r8b23 ++ r8b24 ++ r8b25 ++ r8b26 ++ r8b27 ++ r8b28 ++ r8b29 ++ r8b30 ++ r8b31 ++ r8b32 ++ r8b33 ++ r8b34 ++ r8b35 ++ r8b36 ++ r8b37
end OzanSearch.Table
namespace OzanSearch.Table
open ReplayData
def ids9 : List ℕ := [185, 503, 621, 755, 756, 337, 622, 757, 758, 759, 760, 761, 762, 504, 623, 763, 764, 624, 765, 766, 625, 767, 768, 769, 338, 626, 770, 771, 772, 773, 774, 775, 506, 627, 776, 777, 628, 778, 779, 629, 780, 781, 782, 783, 340, 341, 510, 634, 784, 635, 785, 786, 511, 512, 636, 637, 513, 638, 639, 342, 640, 787, 788, 789, 790, 791, 792, 641, 793, 642, 794, 645, 795, 796, 797, 798, 656, 799, 800, 801, 802, 193, 668, 538, 672, 673, 201, 356, 679, 803, 804, 542, 680, 681, 805, 806, 807, 361, 689, 808, 809, 546, 690, 691, 810, 558, 712, 811, 812, 713, 813, 714, 231, 734, 736, 235, 740]
def r9b0 : List Row := [(185,[185, 826, 827, 828]),(503,[503, 814, 815, 816]),(621,[621, 820, 821, 822]),(755,[755, 817, 818, 819]),(756,[756, 823, 824, 825]),(337,[])]
def r9b1 : List Row := [(622,[846, 847]),(757,[836, 837, 838, 839, 840, 841, 842]),(758,[758, 829, 830, 831, 832, 833, 834, 835]),(759,[843, 844, 845]),(760,[]),(761,[848])]
def r9b2 : List Row := [(762,[]),(504,[]),(623,[]),(763,[]),(764,[]),(624,[])]
def r9b3 : List Row := [(765,[]),(766,[]),(625,[]),(767,[]),(768,[]),(769,[])]
def r9b4 : List Row := [(338,[]),(626,[]),(770,[850]),(771,[771, 849]),(772,[851, 852]),(773,[])]
def r9b5 : List Row := [(774,[]),(775,[]),(506,[]),(627,[]),(776,[]),(777,[])]
def r9b6 : List Row := [(628,[]),(778,[]),(779,[]),(629,[]),(780,[]),(781,[])]
def r9b7 : List Row := [(782,[]),(783,[]),(340,[]),(341,[341, 868, 869, 870]),(510,[510, 856, 857, 858]),(634,[634])]
def r9b8 : List Row := [(784,[784, 853, 854, 855]),(635,[635, 862, 863, 864]),(785,[785, 859, 860, 861]),(786,[786, 865, 866, 867]),(511,[892]),(512,[512, 878, 879, 880, 881, 882, 883, 884])]
def r9b9 : List Row := [(636,[636, 871, 872, 873, 874, 875, 876, 877]),(637,[637, 885, 886, 887, 888, 889, 890, 891]),(513,[896, 897]),(638,[638, 893, 894, 895]),(639,[]),(342,[])]
def r9b10 : List Row := [(640,[]),(787,[]),(788,[]),(789,[]),(790,[]),(791,[])]
def r9b11 : List Row := [(792,[]),(641,[]),(793,[]),(642,[]),(794,[]),(645,[])]
def r9b12 : List Row := [(795,[]),(796,[]),(797,[]),(798,[]),(656,[]),(799,[])]
def r9b13 : List Row := [(800,[]),(801,[]),(802,[]),(193,[193, 901, 902, 903]),(668,[668, 898, 899, 900]),(538,[])]
def r9b14 : List Row := [(672,[904, 905]),(673,[]),(201,[]),(356,[356, 915, 916, 917]),(679,[679, 909, 910, 911]),(803,[803, 906, 907, 908])]
def r9b15 : List Row := [(804,[804, 912, 913, 914]),(542,[]),(680,[680, 918, 919, 920]),(681,[]),(805,[]),(806,[])]
def r9b16 : List Row := [(807,[]),(361,[]),(689,[689, 924, 925, 926]),(808,[808, 921, 922, 923]),(809,[927]),(546,[])]
def r9b17 : List Row := [(690,[]),(691,[]),(810,[]),(558,[]),(712,[931, 932]),(811,[811, 928, 929, 930])]
def r9b18 : List Row := [(812,[]),(713,[]),(813,[]),(714,[]),(231,[]),(734,[734, 933])]
def r9b19 : List Row := [(736,[]),(235,[]),(740,[])]
def rows9 := r9b0 ++ r9b1 ++ r9b2 ++ r9b3 ++ r9b4 ++ r9b5 ++ r9b6 ++ r9b7 ++ r9b8 ++ r9b9 ++ r9b10 ++ r9b11 ++ r9b12 ++ r9b13 ++ r9b14 ++ r9b15 ++ r9b16 ++ r9b17 ++ r9b18 ++ r9b19
end OzanSearch.Table
namespace OzanSearch.Table
open ReplayData
def ids10 : List ℕ := [185, 503, 814, 815, 816, 621, 755, 817, 818, 819, 820, 821, 822, 756, 823, 824, 825, 826, 827, 828, 758, 829, 830, 831, 832, 833, 834, 835, 836, 837, 838, 839, 840, 841, 842, 843, 844, 845, 846, 847, 848, 771, 849, 850, 851, 852, 341, 510, 634, 784, 853, 854, 855, 856, 857, 858, 635, 785, 859, 860, 861, 862, 863, 864, 786, 865, 866, 867, 868, 869, 870, 512, 636, 871, 872, 873, 874, 875, 876, 877, 878, 879, 880, 881, 882, 883, 884, 637, 885, 886, 887, 888, 889, 890, 891, 892, 638, 893, 894, 895, 896, 897, 193, 668, 898, 899, 900, 901, 902, 903, 904, 905, 356, 679, 803, 906, 907, 908, 909, 910, 911, 804, 912, 913, 914, 915, 916, 917, 680, 918, 919, 920, 689, 808, 921, 922, 923, 924, 925, 926, 927, 811, 928, 929, 930, 931, 932, 734, 933]
def r10b0 : List Row := [(185,[970]),(503,[503, 938]),(814,[814, 934]),(815,[815]),(816,[816, 935, 936, 937]),(621,[621, 954])]
def r10b1 : List Row := [(755,[755, 946]),(817,[817, 942]),(818,[818, 939, 940, 941]),(819,[819, 943, 944, 945]),(820,[820, 950]),(821,[821, 947, 948, 949])]
def r10b2 : List Row := [(822,[822, 951, 952, 953]),(756,[756, 962]),(823,[823, 958]),(824,[824, 955, 956, 957]),(825,[825, 959, 960, 961]),(826,[826, 966])]
def r10b3 : List Row := [(827,[827, 963, 964, 965]),(828,[828, 967, 968, 969]),(758,[]),(829,[]),(830,[]),(831,[])]
def r10b4 : List Row := [(832,[]),(833,[]),(834,[]),(835,[]),(836,[]),(837,[])]
def r10b5 : List Row := [(838,[]),(839,[]),(840,[]),(841,[]),(842,[]),(843,[])]
def r10b6 : List Row := [(844,[]),(845,[]),(846,[]),(847,[]),(848,[]),(771,[])]
def r10b7 : List Row := [(849,[]),(850,[]),(851,[]),(852,[]),(341,[]),(510,[510, 984])]
def r10b8 : List Row := [(634,[634]),(784,[784, 976]),(853,[853, 972]),(854,[854, 971]),(855,[855, 973, 974, 975]),(856,[856, 980])]
def r10b9 : List Row := [(857,[857, 977, 978, 979]),(858,[858, 981, 982, 983]),(635,[]),(785,[785, 992]),(859,[859, 988]),(860,[860, 985, 986, 987])]
def r10b10 : List Row := [(861,[861, 989, 990, 991]),(862,[996]),(863,[863, 993, 994, 995]),(864,[864, 997, 998, 999]),(786,[]),(865,[])]
def r10b11 : List Row := [(866,[1000]),(867,[]),(868,[]),(869,[]),(870,[]),(512,[])]
def r10b12 : List Row := [(636,[636]),(871,[871]),(872,[872]),(873,[873, 1001]),(874,[874, 1002]),(875,[875])]
def r10b13 : List Row := [(876,[876, 1003]),(877,[877, 1004]),(878,[]),(879,[879]),(880,[880, 1005]),(881,[881, 1006])]
def r10b14 : List Row := [(882,[]),(883,[883, 1007]),(884,[884, 1008]),(637,[]),(885,[]),(886,[])]
def r10b15 : List Row := [(887,[]),(888,[]),(889,[]),(890,[]),(891,[]),(892,[])]
def r10b16 : List Row := [(638,[]),(893,[]),(894,[]),(895,[]),(896,[]),(897,[])]
def r10b17 : List Row := [(193,[]),(668,[668, 1016]),(898,[898, 1012]),(899,[899, 1009, 1010, 1011]),(900,[900, 1013, 1014, 1015]),(901,[])]
def r10b18 : List Row := [(902,[1017]),(903,[]),(904,[]),(905,[]),(356,[]),(679,[679])]
def r10b19 : List Row := [(803,[803]),(906,[906]),(907,[907, 1018]),(908,[908, 1019]),(909,[909]),(910,[910, 1020])]
def r10b20 : List Row := [(911,[911, 1021]),(804,[]),(912,[]),(913,[913, 1022]),(914,[1023]),(915,[])]
def r10b21 : List Row := [(916,[]),(917,[]),(680,[]),(918,[]),(919,[]),(920,[])]
def r10b22 : List Row := [(689,[]),(808,[]),(921,[]),(922,[]),(923,[]),(924,[])]
def r10b23 : List Row := [(925,[]),(926,[]),(927,[]),(811,[]),(928,[]),(929,[])]
def r10b24 : List Row := [(930,[]),(931,[]),(932,[]),(734,[]),(933,[])]
def rows10 := r10b0 ++ r10b1 ++ r10b2 ++ r10b3 ++ r10b4 ++ r10b5 ++ r10b6 ++ r10b7 ++ r10b8 ++ r10b9 ++ r10b10 ++ r10b11 ++ r10b12 ++ r10b13 ++ r10b14 ++ r10b15 ++ r10b16 ++ r10b17 ++ r10b18 ++ r10b19 ++ r10b20 ++ r10b21 ++ r10b22 ++ r10b23 ++ r10b24
end OzanSearch.Table
namespace OzanSearch.Table
open ReplayData
def ids11 : List ℕ := [503, 814, 815, 934, 816, 935, 936, 937, 938, 621, 755, 817, 818, 939, 940, 941, 942, 819, 943, 944, 945, 946, 820, 821, 947, 948, 949, 950, 822, 951, 952, 953, 954, 756, 823, 824, 955, 956, 957, 958, 825, 959, 960, 961, 962, 826, 827, 963, 964, 965, 966, 828, 967, 968, 969, 970, 510, 634, 784, 853, 854, 971, 972, 855, 973, 974, 975, 976, 856, 857, 977, 978, 979, 980, 858, 981, 982, 983, 984, 785, 859, 860, 985, 986, 987, 988, 861, 989, 990, 991, 992, 863, 993, 994, 995, 996, 864, 997, 998, 999, 1000, 636, 871, 872, 873, 1001, 874, 1002, 875, 876, 1003, 877, 1004, 879, 880, 1005, 881, 1006, 883, 1007, 884, 1008, 668, 898, 899, 1009, 1010, 1011, 1012, 900, 1013, 1014, 1015, 1016, 1017, 679, 803, 906, 907, 1018, 908, 1019, 909, 910, 1020, 911, 1021, 913, 1022, 1023]
def r11b0 : List Row := [(503,[503, 1039, 1040, 1041]),(814,[814, 1027, 1028, 1029]),(815,[815, 1024, 1025]),(934,[934, 1026]),(816,[816, 1035, 1036, 1037]),(935,[935, 1031])]
def r11b1 : List Row := [(936,[936, 1030]),(937,[937, 1032, 1033, 1034]),(938,[938, 1038]),(621,[]),(755,[755, 1047]),(817,[817, 1044])]
def r11b2 : List Row := [(818,[818, 1043]),(939,[939]),(940,[940]),(941,[941, 1042]),(942,[942]),(819,[819, 1046])]
def r11b3 : List Row := [(943,[943]),(944,[944]),(945,[945, 1045]),(946,[946]),(820,[820, 1057]),(821,[821, 1053, 1054, 1055])]
def r11b4 : List Row := [(947,[947, 1049]),(948,[948, 1048]),(949,[949, 1050, 1051, 1052]),(950,[950, 1056]),(822,[822, 1067, 1068, 1069, 1070]),(951,[951, 1060, 1061])]
def r11b5 : List Row := [(952,[952, 1058, 1059]),(953,[953, 1062, 1063, 1064, 1065, 1066]),(954,[]),(756,[]),(823,[]),(824,[])]
def r11b6 : List Row := [(955,[]),(956,[]),(957,[]),(958,[]),(825,[]),(959,[])]
def r11b7 : List Row := [(960,[]),(961,[]),(962,[]),(826,[]),(827,[]),(963,[])]
def r11b8 : List Row := [(964,[]),(965,[]),(966,[]),(828,[]),(967,[]),(968,[])]
def r11b9 : List Row := [(969,[]),(970,[]),(510,[1138]),(634,[634, 1071, 1072]),(784,[784, 1110, 1111, 1112, 1113, 1114, 1115, 1116]),(853,[853, 1081, 1082, 1083, 1084, 1085, 1086, 1087])]
def r11b10 : List Row := [(854,[854, 1073, 1074, 1075, 1076, 1077]),(971,[971]),(972,[972, 1078, 1079, 1080]),(855,[855, 1100, 1101, 1102, 1103, 1104, 1105, 1106]),(973,[973, 1090, 1091, 1092]),(974,[974, 1088, 1089])]
def r11b11 : List Row := [(975,[975, 1093, 1094, 1095, 1096, 1097, 1098, 1099]),(976,[976, 1107, 1108, 1109]),(856,[856, 1126, 1127, 1128]),(857,[857, 1122, 1123, 1124]),(977,[977, 1118]),(978,[978, 1117])]
def r11b12 : List Row := [(979,[979, 1119, 1120, 1121]),(980,[980, 1125]),(858,[858, 1134, 1135, 1136]),(981,[981, 1130]),(982,[982, 1129]),(983,[983, 1131, 1132, 1133])]
def r11b13 : List Row := [(984,[984, 1137]),(785,[]),(859,[]),(860,[]),(985,[]),(986,[1139])]
def r11b14 : List Row := [(987,[]),(988,[]),(861,[]),(989,[]),(990,[]),(991,[])]
def r11b15 : List Row := [(992,[]),(863,[]),(993,[]),(994,[]),(995,[]),(996,[])]
def r11b16 : List Row := [(864,[]),(997,[]),(998,[]),(999,[]),(1000,[]),(636,[])]
def r11b17 : List Row := [(871,[871, 1145]),(872,[872, 1142]),(873,[873, 1141]),(1001,[1001, 1140]),(874,[874, 1144]),(1002,[1002, 1143])]
def r11b18 : List Row := [(875,[1148]),(876,[876, 1147]),(1003,[1003, 1146]),(877,[877, 1150]),(1004,[1004, 1149]),(879,[])]
def r11b19 : List Row := [(880,[]),(1005,[]),(881,[]),(1006,[]),(883,[]),(1007,[])]
def r11b20 : List Row := [(884,[]),(1008,[]),(668,[]),(898,[]),(899,[]),(1009,[])]
def r11b21 : List Row := [(1010,[]),(1011,[]),(1012,[]),(900,[]),(1013,[]),(1014,[])]
def r11b22 : List Row := [(1015,[]),(1016,[]),(1017,[]),(679,[]),(803,[]),(906,[])]
def r11b23 : List Row := [(907,[907, 1152]),(1018,[1018, 1151]),(908,[]),(1019,[1153]),(909,[]),(910,[])]
def r11b24 : List Row := [(1020,[]),(911,[]),(1021,[]),(913,[]),(1022,[]),(1023,[])]
def rows11 := r11b0 ++ r11b1 ++ r11b2 ++ r11b3 ++ r11b4 ++ r11b5 ++ r11b6 ++ r11b7 ++ r11b8 ++ r11b9 ++ r11b10 ++ r11b11 ++ r11b12 ++ r11b13 ++ r11b14 ++ r11b15 ++ r11b16 ++ r11b17 ++ r11b18 ++ r11b19 ++ r11b20 ++ r11b21 ++ r11b22 ++ r11b23 ++ r11b24
end OzanSearch.Table
namespace OzanSearch.Table
open ReplayData
def ids12 : List ℕ := [503, 814, 815, 1024, 1025, 934, 1026, 1027, 1028, 1029, 816, 935, 936, 1030, 1031, 937, 1032, 1033, 1034, 1035, 1036, 1037, 938, 1038, 1039, 1040, 1041, 755, 817, 818, 939, 940, 941, 1042, 1043, 942, 1044, 819, 943, 944, 945, 1045, 1046, 946, 1047, 820, 821, 947, 948, 1048, 1049, 949, 1050, 1051, 1052, 1053, 1054, 1055, 950, 1056, 1057, 822, 951, 952, 1058, 1059, 1060, 1061, 953, 1062, 1063, 1064, 1065, 1066, 1067, 1068, 1069, 1070, 634, 1071, 1072, 784, 853, 854, 971, 1073, 1074, 1075, 1076, 1077, 972, 1078, 1079, 1080, 1081, 1082, 1083, 1084, 1085, 1086, 1087, 855, 973, 974, 1088, 1089, 1090, 1091, 1092, 975, 1093, 1094, 1095, 1096, 1097, 1098, 1099, 1100, 1101, 1102, 1103, 1104, 1105, 1106, 976, 1107, 1108, 1109, 1110, 1111, 1112, 1113, 1114, 1115, 1116, 856, 857, 977, 978, 1117, 1118, 979, 1119, 1120, 1121, 1122, 1123, 1124, 980, 1125, 1126, 1127, 1128, 858, 981, 982, 1129, 1130, 983, 1131, 1132, 1133, 1134, 1135, 1136, 984, 1137, 1138, 1139, 871, 872, 873, 1001, 1140, 1141, 1142, 874, 1002, 1143, 1144, 1145, 876, 1003, 1146, 1147, 1148, 877, 1004, 1149, 1150, 907, 1018, 1151, 1152, 1153]
def r12b0 : List Row := [(503,[]),(814,[814, 1158, 1159]),(815,[815, 1154, 1155]),(1024,[1024]),(1025,[1025]),(934,[934])]
def r12b1 : List Row := [(1026,[1026]),(1027,[1027]),(1028,[1028]),(1029,[1029, 1156, 1157]),(816,[816, 1166, 1167]),(935,[935])]
def r12b2 : List Row := [(936,[936]),(1030,[1030]),(1031,[1031]),(937,[937, 1162, 1163]),(1032,[1032]),(1033,[1033])]
def r12b3 : List Row := [(1034,[1034, 1160, 1161]),(1035,[1035]),(1036,[1036]),(1037,[1037, 1164, 1165]),(938,[938]),(1038,[1038])]
def r12b4 : List Row := [(1039,[]),(1040,[1040]),(1041,[]),(755,[]),(817,[]),(818,[818, 1177, 1178, 1179, 1180, 1181])]
def r12b5 : List Row := [(939,[939, 1169]),(940,[940, 1168]),(941,[941, 1171, 1172, 1173, 1174, 1175]),(1042,[1042, 1170]),(1043,[1043, 1176]),(942,[1182])]
def r12b6 : List Row := [(1044,[]),(819,[]),(943,[943, 1184]),(944,[944, 1183]),(945,[1186]),(1045,[1185])]
def r12b7 : List Row := [(1046,[]),(946,[]),(1047,[]),(820,[]),(821,[]),(947,[])]
def r12b8 : List Row := [(948,[1190]),(1048,[1048, 1187, 1188, 1189]),(1049,[]),(949,[]),(1050,[]),(1051,[])]
def r12b9 : List Row := [(1052,[]),(1053,[]),(1054,[]),(1055,[]),(950,[]),(1056,[])]
def r12b10 : List Row := [(1057,[]),(822,[]),(951,[]),(952,[]),(1058,[]),(1059,[])]
def r12b11 : List Row := [(1060,[]),(1061,[]),(953,[]),(1062,[]),(1063,[]),(1064,[])]
def r12b12 : List Row := [(1065,[]),(1066,[]),(1067,[]),(1068,[]),(1069,[]),(1070,[])]
def r12b13 : List Row := [(634,[634, 1194, 1195, 1196]),(1071,[1071, 1191, 1192]),(1072,[1072, 1193]),(784,[]),(853,[853, 1203]),(854,[854, 1199])]
def r12b14 : List Row := [(971,[971]),(1073,[1073, 1197]),(1074,[1074]),(1075,[1075]),(1076,[1076]),(1077,[1077, 1198])]
def r12b15 : List Row := [(972,[972]),(1078,[1078]),(1079,[1079]),(1080,[1080]),(1081,[1081, 1201]),(1082,[1082])]
def r12b16 : List Row := [(1083,[1083]),(1084,[1084, 1200]),(1085,[1085]),(1086,[1086]),(1087,[1087, 1202]),(855,[855, 1211])]
def r12b17 : List Row := [(973,[973]),(974,[974]),(1088,[1088]),(1089,[1089]),(1090,[1090]),(1091,[1091])]
def r12b18 : List Row := [(1092,[1092]),(975,[975, 1207]),(1093,[1093, 1205]),(1094,[1094]),(1095,[1095]),(1096,[1096, 1204])]
def r12b19 : List Row := [(1097,[1097]),(1098,[1098]),(1099,[1099, 1206]),(1100,[1100, 1209]),(1101,[1101]),(1102,[1102])]
def r12b20 : List Row := [(1103,[1103, 1208]),(1104,[1104]),(1105,[1105]),(1106,[1106, 1210]),(976,[976]),(1107,[1107])]
def r12b21 : List Row := [(1108,[1108]),(1109,[1109]),(1110,[]),(1111,[]),(1112,[1112]),(1113,[1113])]
def r12b22 : List Row := [(1114,[]),(1115,[]),(1116,[]),(856,[]),(857,[]),(977,[977])]
def r12b23 : List Row := [(978,[978]),(1117,[1117]),(1118,[1118]),(979,[979, 1213]),(1119,[1119, 1212]),(1120,[1120])]
def r12b24 : List Row := [(1121,[1121]),(1122,[1122, 1214]),(1123,[1123]),(1124,[]),(980,[]),(1125,[])]
def r12b25 : List Row := [(1126,[]),(1127,[]),(1128,[]),(858,[]),(981,[]),(982,[])]
def r12b26 : List Row := [(1129,[1129]),(1130,[]),(983,[]),(1131,[]),(1132,[]),(1133,[])]
def r12b27 : List Row := [(1134,[]),(1135,[]),(1136,[]),(984,[]),(1137,[]),(1138,[])]
def r12b28 : List Row := [(1139,[]),(871,[]),(872,[]),(873,[873, 1218]),(1001,[1001, 1216]),(1140,[1140, 1215])]
def r12b29 : List Row := [(1141,[1141, 1217]),(1142,[]),(874,[]),(1002,[]),(1143,[1143, 1219]),(1144,[])]
def r12b30 : List Row := [(1145,[]),(876,[]),(1003,[]),(1146,[]),(1147,[]),(1148,[])]
def r12b31 : List Row := [(877,[]),(1004,[]),(1149,[]),(1150,[]),(907,[]),(1018,[])]
def r12b32 : List Row := [(1151,[]),(1152,[]),(1153,[])]
def rows12 := r12b0 ++ r12b1 ++ r12b2 ++ r12b3 ++ r12b4 ++ r12b5 ++ r12b6 ++ r12b7 ++ r12b8 ++ r12b9 ++ r12b10 ++ r12b11 ++ r12b12 ++ r12b13 ++ r12b14 ++ r12b15 ++ r12b16 ++ r12b17 ++ r12b18 ++ r12b19 ++ r12b20 ++ r12b21 ++ r12b22 ++ r12b23 ++ r12b24 ++ r12b25 ++ r12b26 ++ r12b27 ++ r12b28 ++ r12b29 ++ r12b30 ++ r12b31 ++ r12b32
end OzanSearch.Table
namespace OzanSearch.Table
open ReplayData
def ids13 : List ℕ := [814, 815, 1024, 1025, 1154, 1155, 934, 1026, 1027, 1028, 1029, 1156, 1157, 1158, 1159, 816, 935, 936, 1030, 1031, 937, 1032, 1033, 1034, 1160, 1161, 1162, 1163, 1035, 1036, 1037, 1164, 1165, 1166, 1167, 938, 1038, 1040, 818, 939, 940, 1168, 1169, 941, 1042, 1170, 1171, 1172, 1173, 1174, 1175, 1043, 1176, 1177, 1178, 1179, 1180, 1181, 1182, 943, 944, 1183, 1184, 1185, 1186, 1048, 1187, 1188, 1189, 1190, 634, 1071, 1191, 1192, 1072, 1193, 1194, 1195, 1196, 853, 854, 971, 1073, 1074, 1197, 1075, 1076, 1077, 1198, 1199, 972, 1078, 1079, 1080, 1081, 1082, 1083, 1084, 1200, 1201, 1085, 1086, 1087, 1202, 1203, 855, 973, 974, 1088, 1089, 1090, 1091, 1092, 975, 1093, 1094, 1095, 1096, 1204, 1205, 1097, 1098, 1099, 1206, 1207, 1100, 1101, 1102, 1103, 1208, 1209, 1104, 1105, 1106, 1210, 1211, 976, 1107, 1108, 1109, 1112, 1113, 977, 978, 1117, 1118, 979, 1119, 1120, 1212, 1121, 1213, 1122, 1123, 1214, 1129, 873, 1001, 1140, 1215, 1216, 1141, 1217, 1218, 1143, 1219]
def r13b0 : List Row := [(814,[]),(815,[815, 1223]),(1024,[1024, 1220]),(1025,[1025]),(1154,[1154, 1221]),(1155,[1155, 1222])]
def r13b1 : List Row := [(934,[934, 1224]),(1026,[1026]),(1027,[]),(1028,[1028]),(1029,[]),(1156,[1156])]
def r13b2 : List Row := [(1157,[]),(1158,[]),(1159,[]),(816,[]),(935,[935, 1226]),(936,[936, 1225])]
def r13b3 : List Row := [(1030,[1030]),(1031,[1031]),(937,[937, 1230]),(1032,[1032, 1227]),(1033,[1033]),(1034,[1034])]
def r13b4 : List Row := [(1160,[1160]),(1161,[1161]),(1162,[1162, 1228]),(1163,[1163, 1229]),(1035,[]),(1036,[1036])]
def r13b5 : List Row := [(1037,[]),(1164,[1164]),(1165,[1165]),(1166,[]),(1167,[]),(938,[])]
def r13b6 : List Row := [(1038,[]),(1040,[]),(818,[]),(939,[]),(940,[940]),(1168,[1168])]
def r13b7 : List Row := [(1169,[]),(941,[]),(1042,[]),(1170,[]),(1171,[]),(1172,[])]
def r13b8 : List Row := [(1173,[]),(1174,[]),(1175,[]),(1043,[]),(1176,[]),(1177,[])]
def r13b9 : List Row := [(1178,[]),(1179,[]),(1180,[]),(1181,[]),(1182,[]),(943,[])]
def r13b10 : List Row := [(944,[]),(1183,[]),(1184,[]),(1185,[]),(1186,[]),(1048,[])]
def r13b11 : List Row := [(1187,[]),(1188,[]),(1189,[]),(1190,[]),(634,[634, 1236]),(1071,[1071])]
def r13b12 : List Row := [(1191,[1191]),(1192,[1192]),(1072,[1072, 1232]),(1193,[1193, 1231]),(1194,[1194, 1234]),(1195,[1195, 1233])]
def r13b13 : List Row := [(1196,[1196, 1235]),(853,[]),(854,[854, 1242]),(971,[971, 1237]),(1073,[1073]),(1074,[1074])]
def r13b14 : List Row := [(1197,[1197]),(1075,[1075, 1238]),(1076,[1076]),(1077,[1077, 1240]),(1198,[1198, 1239]),(1199,[1199, 1241])]
def r13b15 : List Row := [(972,[972, 1244]),(1078,[1078]),(1079,[1079]),(1080,[1080, 1243]),(1081,[]),(1082,[])]
def r13b16 : List Row := [(1083,[1083]),(1084,[1084]),(1200,[1200]),(1201,[]),(1085,[]),(1086,[])]
def r13b17 : List Row := [(1087,[]),(1202,[]),(1203,[]),(855,[]),(973,[973, 1248]),(974,[974, 1246])]
def r13b18 : List Row := [(1088,[1088]),(1089,[1089, 1245]),(1090,[1090]),(1091,[1091]),(1092,[1092, 1247]),(975,[975, 1254])]
def r13b19 : List Row := [(1093,[1093]),(1094,[1094]),(1095,[1095]),(1096,[1096]),(1204,[1204]),(1205,[1205])]
def r13b20 : List Row := [(1097,[1097, 1250]),(1098,[1098, 1249]),(1099,[1099, 1252]),(1206,[1206, 1251]),(1207,[1207, 1253]),(1100,[])]
def r13b21 : List Row := [(1101,[1101]),(1102,[1102]),(1103,[1103]),(1208,[1208]),(1209,[]),(1104,[])]
def r13b22 : List Row := [(1105,[1255]),(1106,[]),(1210,[]),(1211,[]),(976,[]),(1107,[])]
def r13b23 : List Row := [(1108,[]),(1109,[]),(1112,[]),(1113,[]),(977,[]),(978,[])]
def r13b24 : List Row := [(1117,[1117]),(1118,[]),(979,[]),(1119,[]),(1120,[]),(1212,[])]
def r13b25 : List Row := [(1121,[]),(1213,[]),(1122,[]),(1123,[]),(1214,[]),(1129,[])]
def r13b26 : List Row := [(873,[]),(1001,[]),(1140,[]),(1215,[1215]),(1216,[]),(1141,[])]
def r13b27 : List Row := [(1217,[]),(1218,[]),(1143,[]),(1219,[])]
def rows13 := r13b0 ++ r13b1 ++ r13b2 ++ r13b3 ++ r13b4 ++ r13b5 ++ r13b6 ++ r13b7 ++ r13b8 ++ r13b9 ++ r13b10 ++ r13b11 ++ r13b12 ++ r13b13 ++ r13b14 ++ r13b15 ++ r13b16 ++ r13b17 ++ r13b18 ++ r13b19 ++ r13b20 ++ r13b21 ++ r13b22 ++ r13b23 ++ r13b24 ++ r13b25 ++ r13b26 ++ r13b27
end OzanSearch.Table
namespace OzanSearch.Table
open ReplayData
def ids14 : List ℕ := [815, 1024, 1220, 1025, 1154, 1221, 1155, 1222, 1223, 934, 1026, 1224, 1028, 1156, 935, 936, 1030, 1225, 1031, 1226, 937, 1032, 1033, 1227, 1034, 1160, 1161, 1162, 1228, 1163, 1229, 1230, 1036, 1164, 1165, 940, 1168, 634, 1071, 1191, 1192, 1072, 1193, 1231, 1232, 1194, 1195, 1233, 1234, 1196, 1235, 1236, 854, 971, 1237, 1073, 1074, 1197, 1075, 1076, 1238, 1077, 1198, 1239, 1240, 1199, 1241, 1242, 972, 1078, 1079, 1080, 1243, 1244, 1083, 1084, 1200, 973, 974, 1088, 1089, 1245, 1246, 1090, 1091, 1092, 1247, 1248, 975, 1093, 1094, 1095, 1096, 1204, 1205, 1097, 1098, 1249, 1250, 1099, 1206, 1251, 1252, 1207, 1253, 1254, 1101, 1102, 1103, 1208, 1255, 1117, 1215]
def r14b0 : List Row := [(815,[815, 1264, 1265, 1266]),(1024,[1024, 1257]),(1220,[1220, 1256]),(1025,[1025, 1258]),(1154,[1154, 1260]),(1221,[1221, 1259])]
def r14b1 : List Row := [(1155,[1155, 1262]),(1222,[1222, 1261]),(1223,[1223, 1263]),(934,[]),(1026,[1026]),(1224,[])]
def r14b2 : List Row := [(1028,[]),(1156,[]),(935,[]),(936,[936]),(1030,[1030]),(1225,[1225])]
def r14b3 : List Row := [(1031,[1031, 1267]),(1226,[]),(937,[]),(1032,[]),(1033,[1033]),(1227,[])]
def r14b4 : List Row := [(1034,[]),(1160,[1160]),(1161,[1161]),(1162,[]),(1228,[]),(1163,[])]
def r14b5 : List Row := [(1229,[]),(1230,[]),(1036,[]),(1164,[]),(1165,[]),(940,[])]
def r14b6 : List Row := [(1168,[]),(634,[634]),(1071,[1071]),(1191,[1191]),(1192,[1192]),(1072,[1072])]
def r14b7 : List Row := [(1193,[1193]),(1231,[1231]),(1232,[1232]),(1194,[1194]),(1195,[1195]),(1233,[1233])]
def r14b8 : List Row := [(1234,[1234]),(1196,[1196]),(1235,[1235]),(1236,[1236]),(854,[1281]),(971,[971])]
def r14b9 : List Row := [(1237,[1237]),(1073,[1073, 1270]),(1074,[1074, 1268]),(1197,[1197, 1269]),(1075,[1075, 1273]),(1076,[1076, 1271])]
def r14b10 : List Row := [(1238,[1238, 1272]),(1077,[1077, 1277]),(1198,[1198, 1275]),(1239,[1239, 1274]),(1240,[1240, 1276]),(1199,[1199, 1279])]
def r14b11 : List Row := [(1241,[1241, 1278]),(1242,[1242, 1280]),(972,[]),(1078,[]),(1079,[1079]),(1080,[])]
def r14b12 : List Row := [(1243,[]),(1244,[]),(1083,[]),(1084,[]),(1200,[]),(973,[])]
def r14b13 : List Row := [(974,[974]),(1088,[1088]),(1089,[1089]),(1245,[1245]),(1246,[1246]),(1090,[])]
def r14b14 : List Row := [(1091,[1091, 1282]),(1092,[]),(1247,[]),(1248,[]),(975,[]),(1093,[])]
def r14b15 : List Row := [(1094,[]),(1095,[1095]),(1096,[]),(1204,[1204]),(1205,[]),(1097,[])]
def r14b16 : List Row := [(1098,[]),(1249,[]),(1250,[]),(1099,[]),(1206,[]),(1251,[])]
def r14b17 : List Row := [(1252,[]),(1207,[]),(1253,[]),(1254,[]),(1101,[]),(1102,[])]
def r14b18 : List Row := [(1103,[]),(1208,[]),(1255,[]),(1117,[]),(1215,[])]
def rows14 := r14b0 ++ r14b1 ++ r14b2 ++ r14b3 ++ r14b4 ++ r14b5 ++ r14b6 ++ r14b7 ++ r14b8 ++ r14b9 ++ r14b10 ++ r14b11 ++ r14b12 ++ r14b13 ++ r14b14 ++ r14b15 ++ r14b16 ++ r14b17 ++ r14b18
end OzanSearch.Table
namespace OzanSearch.Table
open ReplayData
def ids15 : List ℕ := [815, 1024, 1220, 1256, 1257, 1025, 1258, 1154, 1221, 1259, 1260, 1155, 1222, 1261, 1262, 1223, 1263, 1264, 1265, 1266, 1026, 936, 1030, 1225, 1031, 1267, 1033, 1160, 1161, 634, 1071, 1191, 1192, 1072, 1193, 1231, 1232, 1194, 1195, 1233, 1234, 1196, 1235, 1236, 971, 1237, 1073, 1074, 1268, 1197, 1269, 1270, 1075, 1076, 1271, 1238, 1272, 1273, 1077, 1198, 1239, 1274, 1275, 1240, 1276, 1277, 1199, 1241, 1278, 1279, 1242, 1280, 1281, 1079, 974, 1088, 1089, 1245, 1246, 1091, 1282, 1095, 1204]
def r15b0 : List Row := [(815,[]),(1024,[1024, 1285]),(1220,[1220, 1283]),(1256,[1256]),(1257,[1257, 1284]),(1025,[1025, 1287])]
def r15b1 : List Row := [(1258,[1258, 1286]),(1154,[1154, 1291]),(1221,[1221, 1289]),(1259,[1259, 1288]),(1260,[1260, 1290]),(1155,[1155])]
def r15b2 : List Row := [(1222,[1222]),(1261,[1261]),(1262,[1262]),(1223,[]),(1263,[1292]),(1264,[])]
def r15b3 : List Row := [(1265,[]),(1266,[]),(1026,[]),(936,[936, 1295]),(1030,[1030, 1293]),(1225,[1225, 1294])]
def r15b4 : List Row := [(1031,[]),(1267,[]),(1033,[]),(1160,[]),(1161,[]),(634,[])]
def r15b5 : List Row := [(1071,[1071, 1299]),(1191,[1191]),(1192,[1192, 1296, 1297, 1298]),(1072,[1311, 1312, 1313]),(1193,[1193, 1303, 1304, 1305, 1306, 1307, 1308, 1309]),(1231,[1231, 1300, 1301, 1302])]
def r15b6 : List Row := [(1232,[1232, 1310]),(1194,[]),(1195,[1315, 1316, 1317]),(1233,[1233, 1314]),(1234,[]),(1196,[])]
def r15b7 : List Row := [(1235,[]),(1236,[]),(971,[971, 1319, 1320, 1321]),(1237,[1237, 1318]),(1073,[1073, 1325]),(1074,[1074, 1323])]
def r15b8 : List Row := [(1268,[1268, 1322]),(1197,[1197]),(1269,[1269]),(1270,[1270, 1324]),(1075,[]),(1076,[1076, 1329, 1330, 1331])]
def r15b9 : List Row := [(1271,[1271, 1326, 1327, 1328]),(1238,[1238, 1333]),(1272,[1272, 1332]),(1273,[1334, 1335, 1336]),(1077,[]),(1198,[1198, 1338])]
def r15b10 : List Row := [(1239,[1239]),(1274,[1274]),(1275,[1275, 1337]),(1240,[1240, 1340]),(1276,[1276, 1339]),(1277,[])]
def r15b11 : List Row := [(1199,[]),(1241,[]),(1278,[]),(1279,[]),(1242,[]),(1280,[])]
def r15b12 : List Row := [(1281,[]),(1079,[]),(974,[]),(1088,[1088, 1341]),(1089,[1089, 1343, 1344, 1345]),(1245,[1245, 1342])]
def r15b13 : List Row := [(1246,[]),(1091,[]),(1282,[]),(1095,[]),(1204,[])]
def rows15 := r15b0 ++ r15b1 ++ r15b2 ++ r15b3 ++ r15b4 ++ r15b5 ++ r15b6 ++ r15b7 ++ r15b8 ++ r15b9 ++ r15b10 ++ r15b11 ++ r15b12 ++ r15b13
end OzanSearch.Table
namespace OzanSearch.Table
open ReplayData
def ids16 : List ℕ := [1024, 1220, 1256, 1283, 1257, 1284, 1285, 1025, 1258, 1286, 1287, 1154, 1221, 1259, 1288, 1289, 1260, 1290, 1291, 1155, 1222, 1261, 1262, 1292, 936, 1030, 1293, 1225, 1294, 1295, 1071, 1191, 1192, 1296, 1297, 1298, 1299, 1193, 1231, 1300, 1301, 1302, 1303, 1304, 1305, 1306, 1307, 1308, 1309, 1232, 1310, 1311, 1312, 1313, 1233, 1314, 1315, 1316, 1317, 971, 1237, 1318, 1319, 1320, 1321, 1073, 1074, 1268, 1322, 1323, 1197, 1269, 1270, 1324, 1325, 1076, 1271, 1326, 1327, 1328, 1329, 1330, 1331, 1238, 1272, 1332, 1333, 1334, 1335, 1336, 1198, 1239, 1274, 1275, 1337, 1338, 1240, 1276, 1339, 1340, 1088, 1341, 1089, 1245, 1342, 1343, 1344, 1345]
def r16b0 : List Row := [(1024,[1024, 1351]),(1220,[1220, 1347]),(1256,[1256]),(1283,[1283, 1346]),(1257,[1257, 1349]),(1284,[1284, 1348])]
def r16b1 : List Row := [(1285,[1285, 1350]),(1025,[1355]),(1258,[1258, 1353]),(1286,[1286, 1352]),(1287,[1287, 1354]),(1154,[])]
def r16b2 : List Row := [(1221,[1221, 1359]),(1259,[1259, 1357]),(1288,[1288, 1356]),(1289,[1289, 1358]),(1260,[]),(1290,[1360])]
def r16b3 : List Row := [(1291,[]),(1155,[]),(1222,[]),(1261,[1261, 1361]),(1262,[]),(1292,[])]
def r16b4 : List Row := [(936,[]),(1030,[1030]),(1293,[1293]),(1225,[]),(1294,[]),(1295,[])]
def r16b5 : List Row := [(1071,[]),(1191,[1191, 1362]),(1192,[1192]),(1296,[1296]),(1297,[1297]),(1298,[1298])]
def r16b6 : List Row := [(1299,[]),(1193,[]),(1231,[1231]),(1300,[1300]),(1301,[1301]),(1302,[1302])]
def r16b7 : List Row := [(1303,[1303]),(1304,[1304]),(1305,[1305]),(1306,[1306]),(1307,[1307]),(1308,[1308])]
def r16b8 : List Row := [(1309,[1309]),(1232,[]),(1310,[]),(1311,[]),(1312,[]),(1313,[])]
def r16b9 : List Row := [(1233,[]),(1314,[]),(1315,[]),(1316,[]),(1317,[]),(971,[971, 1368])]
def r16b10 : List Row := [(1237,[1237, 1364]),(1318,[1318, 1363]),(1319,[1319, 1366]),(1320,[1320, 1365]),(1321,[1321, 1367]),(1073,[])]
def r16b11 : List Row := [(1074,[1074, 1372]),(1268,[1268, 1370]),(1322,[1322, 1369]),(1323,[1323, 1371]),(1197,[1197, 1374]),(1269,[1269, 1373])]
def r16b12 : List Row := [(1270,[]),(1324,[]),(1325,[]),(1076,[1076, 1381]),(1271,[1271, 1377]),(1326,[1326, 1375])]
def r16b13 : List Row := [(1327,[1327]),(1328,[1328, 1376]),(1329,[1329, 1379]),(1330,[1330, 1378]),(1331,[1331, 1380]),(1238,[])]
def r16b14 : List Row := [(1272,[]),(1332,[]),(1333,[]),(1334,[]),(1335,[]),(1336,[])]
def r16b15 : List Row := [(1198,[]),(1239,[1239, 1383]),(1274,[1274, 1382]),(1275,[]),(1337,[]),(1338,[])]
def r16b16 : List Row := [(1240,[]),(1276,[]),(1339,[]),(1340,[]),(1088,[]),(1341,[1341])]
def r16b17 : List Row := [(1089,[]),(1245,[]),(1342,[1342]),(1343,[]),(1344,[]),(1345,[])]
def rows16 := r16b0 ++ r16b1 ++ r16b2 ++ r16b3 ++ r16b4 ++ r16b5 ++ r16b6 ++ r16b7 ++ r16b8 ++ r16b9 ++ r16b10 ++ r16b11 ++ r16b12 ++ r16b13 ++ r16b14 ++ r16b15 ++ r16b16 ++ r16b17
end OzanSearch.Table
namespace OzanSearch.Table
open ReplayData
def ids17 : List ℕ := [1024, 1220, 1256, 1283, 1346, 1347, 1257, 1284, 1348, 1349, 1285, 1350, 1351, 1258, 1286, 1352, 1353, 1287, 1354, 1355, 1221, 1259, 1288, 1356, 1357, 1289, 1358, 1359, 1360, 1261, 1361, 1030, 1293, 1191, 1362, 1192, 1296, 1297, 1298, 1231, 1300, 1301, 1302, 1303, 1304, 1305, 1306, 1307, 1308, 1309, 971, 1237, 1318, 1363, 1364, 1319, 1320, 1365, 1366, 1321, 1367, 1368, 1074, 1268, 1322, 1369, 1370, 1323, 1371, 1372, 1197, 1269, 1373, 1374, 1076, 1271, 1326, 1327, 1375, 1328, 1376, 1377, 1329, 1330, 1378, 1379, 1331, 1380, 1381, 1239, 1274, 1382, 1383, 1341, 1342]
def r17b0 : List Row := [(1024,[]),(1220,[1220]),(1256,[1256]),(1283,[1283]),(1346,[1346]),(1347,[1347])]
def r17b1 : List Row := [(1257,[1257, 1387]),(1284,[1284, 1385]),(1348,[1348, 1384]),(1349,[1349, 1386]),(1285,[]),(1350,[1388])]
def r17b2 : List Row := [(1351,[]),(1258,[]),(1286,[]),(1352,[]),(1353,[]),(1287,[])]
def r17b3 : List Row := [(1354,[]),(1355,[]),(1221,[]),(1259,[]),(1288,[]),(1356,[1356])]
def r17b4 : List Row := [(1357,[]),(1289,[]),(1358,[]),(1359,[]),(1360,[]),(1261,[])]
def r17b5 : List Row := [(1361,[]),(1030,[1030]),(1293,[1293]),(1191,[]),(1362,[]),(1192,[])]
def r17b6 : List Row := [(1296,[]),(1297,[]),(1298,[]),(1231,[1231]),(1300,[1300]),(1301,[1301])]
def r17b7 : List Row := [(1302,[1302]),(1303,[]),(1304,[]),(1305,[]),(1306,[]),(1307,[])]
def r17b8 : List Row := [(1308,[]),(1309,[]),(971,[]),(1237,[1237]),(1318,[1318]),(1363,[1363])]
def r17b9 : List Row := [(1364,[1364]),(1319,[]),(1320,[1320]),(1365,[1365]),(1366,[]),(1321,[])]
def r17b10 : List Row := [(1367,[]),(1368,[]),(1074,[1074]),(1268,[1268]),(1322,[1322]),(1369,[1369])]
def r17b11 : List Row := [(1370,[1370]),(1323,[1323]),(1371,[1371]),(1372,[1372]),(1197,[]),(1269,[])]
def r17b12 : List Row := [(1373,[]),(1374,[]),(1076,[]),(1271,[1271]),(1326,[1326]),(1327,[1327])]
def r17b13 : List Row := [(1375,[1375]),(1328,[1328]),(1376,[1376]),(1377,[1377]),(1329,[1329]),(1330,[1330])]
def r17b14 : List Row := [(1378,[1378]),(1379,[1379]),(1331,[1331]),(1380,[1380]),(1381,[1381]),(1239,[])]
def r17b15 : List Row := [(1274,[]),(1382,[]),(1383,[]),(1341,[]),(1342,[])]
def rows17 := r17b0 ++ r17b1 ++ r17b2 ++ r17b3 ++ r17b4 ++ r17b5 ++ r17b6 ++ r17b7 ++ r17b8 ++ r17b9 ++ r17b10 ++ r17b11 ++ r17b12 ++ r17b13 ++ r17b14 ++ r17b15
end OzanSearch.Table
namespace OzanSearch.Table
open ReplayData
def ids18 : List ℕ := [1220, 1256, 1283, 1346, 1347, 1257, 1284, 1348, 1384, 1385, 1349, 1386, 1387, 1388, 1356, 1030, 1293, 1231, 1300, 1301, 1302, 1237, 1318, 1363, 1364, 1320, 1365, 1074, 1268, 1322, 1369, 1370, 1323, 1371, 1372, 1271, 1326, 1327, 1375, 1328, 1376, 1377, 1329, 1330, 1378, 1379, 1331, 1380, 1381]
def r18b0 : List Row := [(1220,[]),(1256,[1256]),(1283,[1283]),(1346,[1346]),(1347,[1347]),(1257,[])]
def r18b1 : List Row := [(1284,[]),(1348,[]),(1384,[]),(1385,[]),(1349,[]),(1386,[])]
def r18b2 : List Row := [(1387,[]),(1388,[]),(1356,[]),(1030,[1030]),(1293,[1293]),(1231,[])]
def r18b3 : List Row := [(1300,[]),(1301,[1389]),(1302,[]),(1237,[1237, 1395, 1396, 1397]),(1318,[1318, 1391]),(1363,[1363, 1390])]
def r18b4 : List Row := [(1364,[1364, 1392, 1393, 1394]),(1320,[]),(1365,[]),(1074,[]),(1268,[1268, 1399]),(1322,[1322])]
def r18b5 : List Row := [(1369,[1369]),(1370,[1370, 1398]),(1323,[]),(1371,[1371]),(1372,[]),(1271,[])]
def r18b6 : List Row := [(1326,[1326]),(1327,[1327]),(1375,[1375]),(1328,[1328]),(1376,[1376]),(1377,[1377])]
def r18b7 : List Row := [(1329,[]),(1330,[]),(1378,[1378]),(1379,[]),(1331,[]),(1380,[])]
def r18b8 : List Row := [(1381,[])]
def rows18 := r18b0 ++ r18b1 ++ r18b2 ++ r18b3 ++ r18b4 ++ r18b5 ++ r18b6 ++ r18b7 ++ r18b8
end OzanSearch.Table
namespace OzanSearch.Table
open ReplayData
def ids19 : List ℕ := [1256, 1283, 1346, 1347, 1030, 1293, 1389, 1237, 1318, 1363, 1390, 1391, 1364, 1392, 1393, 1394, 1395, 1396, 1397, 1268, 1322, 1369, 1370, 1398, 1399, 1371, 1326, 1327, 1375, 1328, 1376, 1377, 1378]
def r19b0 : List Row := [(1256,[1256]),(1283,[]),(1346,[1346]),(1347,[]),(1030,[]),(1293,[1293, 1400])]
def r19b1 : List Row := [(1389,[]),(1237,[]),(1318,[1318, 1404]),(1363,[1363, 1402]),(1390,[1390, 1401]),(1391,[1391, 1403])]
def r19b2 : List Row := [(1364,[]),(1392,[]),(1393,[1393, 1405]),(1394,[1406]),(1395,[]),(1396,[])]
def r19b3 : List Row := [(1397,[]),(1268,[]),(1322,[1322, 1407]),(1369,[1369]),(1370,[1370, 1409]),(1398,[1398, 1408])]
def r19b4 : List Row := [(1399,[]),(1371,[]),(1326,[]),(1327,[1327]),(1375,[1375]),(1328,[])]
def r19b5 : List Row := [(1376,[1376]),(1377,[]),(1378,[])]
def rows19 := r19b0 ++ r19b1 ++ r19b2 ++ r19b3 ++ r19b4 ++ r19b5
end OzanSearch.Table
namespace OzanSearch.Table
open ReplayData
def ids20 : List ℕ := [1256, 1346, 1293, 1400, 1318, 1363, 1390, 1401, 1402, 1391, 1403, 1404, 1393, 1405, 1406, 1322, 1369, 1407, 1370, 1398, 1408, 1409, 1327, 1375, 1376]
def r20b0 : List Row := [(1256,[1256]),(1346,[]),(1293,[1293]),(1400,[1400]),(1318,[]),(1363,[1363])]
def r20b1 : List Row := [(1390,[1390]),(1401,[1401]),(1402,[1402]),(1391,[]),(1403,[]),(1404,[])]
def r20b2 : List Row := [(1393,[]),(1405,[]),(1406,[]),(1322,[1322]),(1369,[1369]),(1407,[1407])]
def r20b3 : List Row := [(1370,[]),(1398,[]),(1408,[]),(1409,[]),(1327,[1327]),(1375,[])]
def r20b4 : List Row := [(1376,[])]
def rows20 := r20b0 ++ r20b1 ++ r20b2 ++ r20b3 ++ r20b4
end OzanSearch.Table
namespace OzanSearch.Table
open ReplayData
def ids21 : List ℕ := [1256, 1293, 1400, 1363, 1390, 1401, 1402, 1322, 1369, 1407, 1327]
def r21b0 : List Row := [(1256,[1256, 1410]),(1293,[1414, 1415, 1416, 1417]),(1400,[1400, 1411, 1412, 1413]),(1363,[]),(1390,[1390, 1421, 1422, 1423]),(1401,[1401, 1418, 1419, 1420])]
def r21b1 : List Row := [(1402,[1402, 1424, 1425, 1426]),(1322,[]),(1369,[1369, 1427]),(1407,[]),(1327,[1327, 1428])]
def rows21 := r21b0 ++ r21b1
end OzanSearch.Table
namespace OzanSearch.Table
open ReplayData
def ids22 : List ℕ := [1256, 1410, 1400, 1411, 1412, 1413, 1414, 1415, 1416, 1417, 1390, 1401, 1418, 1419, 1420, 1421, 1422, 1423, 1402, 1424, 1425, 1426, 1369, 1427, 1327, 1428]
def r22b0 : List Row := [(1256,[]),(1410,[]),(1400,[]),(1411,[]),(1412,[]),(1413,[])]
def r22b1 : List Row := [(1414,[]),(1415,[]),(1416,[]),(1417,[]),(1390,[]),(1401,[1401])]
def r22b2 : List Row := [(1418,[1418]),(1419,[1419]),(1420,[1420]),(1421,[]),(1422,[]),(1423,[])]
def r22b3 : List Row := [(1402,[]),(1424,[]),(1425,[]),(1426,[]),(1369,[1369, 1430]),(1427,[1427, 1429])]
def r22b4 : List Row := [(1327,[]),(1428,[])]
def rows22 := r22b0 ++ r22b1 ++ r22b2 ++ r22b3 ++ r22b4
end OzanSearch.Table
namespace OzanSearch.Table
open ReplayData
def ids23 : List ℕ := [1401, 1418, 1419, 1420, 1369, 1427, 1429, 1430]
def r23b0 : List Row := [(1401,[]),(1418,[]),(1419,[1419, 1431]),(1420,[]),(1369,[1369, 1435]),(1427,[1427, 1433])]
def r23b1 : List Row := [(1429,[1429, 1432]),(1430,[1430, 1434])]
def rows23 := r23b0 ++ r23b1
end OzanSearch.Table
namespace OzanSearch.Table
open ReplayData
def ids24 : List ℕ := [1419, 1431, 1369, 1427, 1429, 1432, 1433, 1430, 1434, 1435]
def r24b0 : List Row := [(1419,[]),(1431,[]),(1369,[]),(1427,[1427]),(1429,[1429]),(1432,[1432])]
def r24b1 : List Row := [(1433,[1433]),(1430,[]),(1434,[]),(1435,[])]
def rows24 := r24b0 ++ r24b1
end OzanSearch.Table
namespace OzanSearch.Table
open ReplayData
def ids25 : List ℕ := [1427, 1429, 1432, 1433]
def r25b0 : List Row := [(1427,[]),(1429,[]),(1432,[]),(1433,[])]
def rows25 := r25b0
end OzanSearch.Table

namespace OzanSearch.Table
open Finset
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem start_bound : visit547 coreFixed options547 ⊆ (ids0.map f).toFinset := by
  have h := InitTable.eqroot
  change visit547 coreFixed options547 = _ at h
  rw [h]
  decide +kernel
end OzanSearch.Table

namespace OzanSearch.Table
open Finset ReplayData
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem move25 (c : rows25.all (rowCheck f w l25 18354274304) = true) (h : ∀ k∈([] : List ℕ), ¬feasible 36708548608 (f k)) : ∀ k∈ids25, ¬feasible 18354274304 (f k) := by
  have en : rows25.map Prod.fst = ids25 := by decide +kernel
  rw [← en]
  exact rows_sound (by decide) (by decide +kernel) c (by decide +kernel) h
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem move24 (c : rows24.all (rowCheck f w l24 9177137152) = true) (h : ∀ k∈ids25, ¬feasible 18354274304 (f k)) : ∀ k∈ids24, ¬feasible 9177137152 (f k) := by
  have en : rows24.map Prod.fst = ids24 := by decide +kernel
  rw [← en]
  exact rows_sound (by decide) (by decide +kernel) c (by decide +kernel) h
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem move23 (c : rows23.all (rowCheck f w l23 4588568576) = true) (h : ∀ k∈ids24, ¬feasible 9177137152 (f k)) : ∀ k∈ids23, ¬feasible 4588568576 (f k) := by
  have en : rows23.map Prod.fst = ids23 := by decide +kernel
  rw [← en]
  exact rows_sound (by decide) (by decide +kernel) c (by decide +kernel) h
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem move22 (c : rows22.all (rowCheck f w l22 2294284288) = true) (h : ∀ k∈ids23, ¬feasible 4588568576 (f k)) : ∀ k∈ids22, ¬feasible 2294284288 (f k) := by
  have en : rows22.map Prod.fst = ids22 := by decide +kernel
  rw [← en]
  exact rows_sound (by decide) (by decide +kernel) c (by decide +kernel) h
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem move21 (c : rows21.all (rowCheck f w l21 1147142144) = true) (h : ∀ k∈ids22, ¬feasible 2294284288 (f k)) : ∀ k∈ids21, ¬feasible 1147142144 (f k) := by
  have en : rows21.map Prod.fst = ids21 := by decide +kernel
  rw [← en]
  exact rows_sound (by decide) (by decide +kernel) c (by decide +kernel) h
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem move20 (c : rows20.all (rowCheck f w l20 573571072) = true) (h : ∀ k∈ids21, ¬feasible 1147142144 (f k)) : ∀ k∈ids20, ¬feasible 573571072 (f k) := by
  have en : rows20.map Prod.fst = ids20 := by decide +kernel
  rw [← en]
  exact rows_sound (by decide) (by decide +kernel) c (by decide +kernel) h
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem move19 (c : rows19.all (rowCheck f w l19 286785536) = true) (h : ∀ k∈ids20, ¬feasible 573571072 (f k)) : ∀ k∈ids19, ¬feasible 286785536 (f k) := by
  have en : rows19.map Prod.fst = ids19 := by decide +kernel
  rw [← en]
  exact rows_sound (by decide) (by decide +kernel) c (by decide +kernel) h
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem move18 (c : rows18.all (rowCheck f w l18 143392768) = true) (h : ∀ k∈ids19, ¬feasible 286785536 (f k)) : ∀ k∈ids18, ¬feasible 143392768 (f k) := by
  have en : rows18.map Prod.fst = ids18 := by decide +kernel
  rw [← en]
  exact rows_sound (by decide) (by decide +kernel) c (by decide +kernel) h
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem move17 (c : rows17.all (rowCheck f w l17 71696384) = true) (h : ∀ k∈ids18, ¬feasible 143392768 (f k)) : ∀ k∈ids17, ¬feasible 71696384 (f k) := by
  have en : rows17.map Prod.fst = ids17 := by decide +kernel
  rw [← en]
  exact rows_sound (by decide) (by decide +kernel) c (by decide +kernel) h
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem move16 (c : rows16.all (rowCheck f w l16 35848192) = true) (h : ∀ k∈ids17, ¬feasible 71696384 (f k)) : ∀ k∈ids16, ¬feasible 35848192 (f k) := by
  have en : rows16.map Prod.fst = ids16 := by decide +kernel
  rw [← en]
  exact rows_sound (by decide) (by decide +kernel) c (by decide +kernel) h
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem move15 (c : rows15.all (rowCheck f w l15 17924096) = true) (h : ∀ k∈ids16, ¬feasible 35848192 (f k)) : ∀ k∈ids15, ¬feasible 17924096 (f k) := by
  have en : rows15.map Prod.fst = ids15 := by decide +kernel
  rw [← en]
  exact rows_sound (by decide) (by decide +kernel) c (by decide +kernel) h
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem move14 (c : rows14.all (rowCheck f w l14 8962048) = true) (h : ∀ k∈ids15, ¬feasible 17924096 (f k)) : ∀ k∈ids14, ¬feasible 8962048 (f k) := by
  have en : rows14.map Prod.fst = ids14 := by decide +kernel
  rw [← en]
  exact rows_sound (by decide) (by decide +kernel) c (by decide +kernel) h
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem move13 (c : rows13.all (rowCheck f w l13 4481024) = true) (h : ∀ k∈ids14, ¬feasible 8962048 (f k)) : ∀ k∈ids13, ¬feasible 4481024 (f k) := by
  have en : rows13.map Prod.fst = ids13 := by decide +kernel
  rw [← en]
  exact rows_sound (by decide) (by decide +kernel) c (by decide +kernel) h
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem move12 (c : rows12.all (rowCheck f w l12 2240512) = true) (h : ∀ k∈ids13, ¬feasible 4481024 (f k)) : ∀ k∈ids12, ¬feasible 2240512 (f k) := by
  have en : rows12.map Prod.fst = ids12 := by decide +kernel
  rw [← en]
  exact rows_sound (by decide) (by decide +kernel) c (by decide +kernel) h
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem move11 (c : rows11.all (rowCheck f w l11 1120256) = true) (h : ∀ k∈ids12, ¬feasible 2240512 (f k)) : ∀ k∈ids11, ¬feasible 1120256 (f k) := by
  have en : rows11.map Prod.fst = ids11 := by decide +kernel
  rw [← en]
  exact rows_sound (by decide) (by decide +kernel) c (by decide +kernel) h
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem move10 (c : rows10.all (rowCheck f w l10 560128) = true) (h : ∀ k∈ids11, ¬feasible 1120256 (f k)) : ∀ k∈ids10, ¬feasible 560128 (f k) := by
  have en : rows10.map Prod.fst = ids10 := by decide +kernel
  rw [← en]
  exact rows_sound (by decide) (by decide +kernel) c (by decide +kernel) h
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem move9 (c : rows9.all (rowCheck f w l9 280064) = true) (h : ∀ k∈ids10, ¬feasible 560128 (f k)) : ∀ k∈ids9, ¬feasible 280064 (f k) := by
  have en : rows9.map Prod.fst = ids9 := by decide +kernel
  rw [← en]
  exact rows_sound (by decide) (by decide +kernel) c (by decide +kernel) h
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem move8 (c : rows8.all (rowCheck f w l8 140032) = true) (h : ∀ k∈ids9, ¬feasible 280064 (f k)) : ∀ k∈ids8, ¬feasible 140032 (f k) := by
  have en : rows8.map Prod.fst = ids8 := by decide +kernel
  rw [← en]
  exact rows_sound (by decide) (by decide +kernel) c (by decide +kernel) h
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem move7 (c : rows7.all (rowCheck f w l7 70016) = true) (h : ∀ k∈ids8, ¬feasible 140032 (f k)) : ∀ k∈ids7, ¬feasible 70016 (f k) := by
  have en : rows7.map Prod.fst = ids7 := by decide +kernel
  rw [← en]
  exact rows_sound (by decide) (by decide +kernel) c (by decide +kernel) h
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem move6 (c : rows6.all (rowCheck f w l6 35008) = true) (h : ∀ k∈ids7, ¬feasible 70016 (f k)) : ∀ k∈ids6, ¬feasible 35008 (f k) := by
  have en : rows6.map Prod.fst = ids6 := by decide +kernel
  rw [← en]
  exact rows_sound (by decide) (by decide +kernel) c (by decide +kernel) h
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem move5 (c : rows5.all (rowCheck f w l5 17504) = true) (h : ∀ k∈ids6, ¬feasible 35008 (f k)) : ∀ k∈ids5, ¬feasible 17504 (f k) := by
  have en : rows5.map Prod.fst = ids5 := by decide +kernel
  rw [← en]
  exact rows_sound (by decide) (by decide +kernel) c (by decide +kernel) h
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem move4 (c : rows4.all (rowCheck f w l4 8752) = true) (h : ∀ k∈ids5, ¬feasible 17504 (f k)) : ∀ k∈ids4, ¬feasible 8752 (f k) := by
  have en : rows4.map Prod.fst = ids4 := by decide +kernel
  rw [← en]
  exact rows_sound (by decide) (by decide +kernel) c (by decide +kernel) h
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem move3 (c : rows3.all (rowCheck f w l3 4376) = true) (h : ∀ k∈ids4, ¬feasible 8752 (f k)) : ∀ k∈ids3, ¬feasible 4376 (f k) := by
  have en : rows3.map Prod.fst = ids3 := by decide +kernel
  rw [← en]
  exact rows_sound (by decide) (by decide +kernel) c (by decide +kernel) h
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem move2 (c : rows2.all (rowCheck f w l2 2188) = true) (h : ∀ k∈ids3, ¬feasible 4376 (f k)) : ∀ k∈ids2, ¬feasible 2188 (f k) := by
  have en : rows2.map Prod.fst = ids2 := by decide +kernel
  rw [← en]
  exact rows_sound (by decide) (by decide +kernel) c (by decide +kernel) h
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem move1 (c : rows1.all (rowCheck f w l1 1094) = true) (h : ∀ k∈ids2, ¬feasible 2188 (f k)) : ∀ k∈ids1, ¬feasible 1094 (f k) := by
  have en : rows1.map Prod.fst = ids1 := by decide +kernel
  rw [← en]
  exact rows_sound (by decide) (by decide +kernel) c (by decide +kernel) h
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem move0 (c : rows0.all (rowCheck f w l0 547) = true) (h : ∀ k∈ids1, ¬feasible 1094 (f k)) : ∀ k∈ids0, ¬feasible 547 (f k) := by
  have en : rows0.map Prod.fst = ids0 := by decide +kernel
  rw [← en]
  exact rows_sound (by decide) (by decide +kernel) c (by decide +kernel) h
theorem finish
    (c0 : rows0.all (rowCheck f w l0 547) = true)
    (c1 : rows1.all (rowCheck f w l1 1094) = true)
    (c2 : rows2.all (rowCheck f w l2 2188) = true)
    (c3 : rows3.all (rowCheck f w l3 4376) = true)
    (c4 : rows4.all (rowCheck f w l4 8752) = true)
    (c5 : rows5.all (rowCheck f w l5 17504) = true)
    (c6 : rows6.all (rowCheck f w l6 35008) = true)
    (c7 : rows7.all (rowCheck f w l7 70016) = true)
    (c8 : rows8.all (rowCheck f w l8 140032) = true)
    (c9 : rows9.all (rowCheck f w l9 280064) = true)
    (c10 : rows10.all (rowCheck f w l10 560128) = true)
    (c11 : rows11.all (rowCheck f w l11 1120256) = true)
    (c12 : rows12.all (rowCheck f w l12 2240512) = true)
    (c13 : rows13.all (rowCheck f w l13 4481024) = true)
    (c14 : rows14.all (rowCheck f w l14 8962048) = true)
    (c15 : rows15.all (rowCheck f w l15 17924096) = true)
    (c16 : rows16.all (rowCheck f w l16 35848192) = true)
    (c17 : rows17.all (rowCheck f w l17 71696384) = true)
    (c18 : rows18.all (rowCheck f w l18 143392768) = true)
    (c19 : rows19.all (rowCheck f w l19 286785536) = true)
    (c20 : rows20.all (rowCheck f w l20 573571072) = true)
    (c21 : rows21.all (rowCheck f w l21 1147142144) = true)
    (c22 : rows22.all (rowCheck f w l22 2294284288) = true)
    (c23 : rows23.all (rowCheck f w l23 4588568576) = true)
    (c24 : rows24.all (rowCheck f w l24 9177137152) = true)
    (c25 : rows25.all (rowCheck f w l25 18354274304) = true)
    (start : visit547 coreFixed options547 ⊆ (ids0.map f).toFinset) : ∀ P : Finset ℕ,
  (∀ p ∈ P, p.Prime ∧ 3 < p) →
  ({5,7,23,137,547} : Finset ℕ) ⊆ P →
  (∃ a : ℕ, (∏ p ∈ P, (p+1)) ∣ 2^a * 3^7 * ∏ p ∈ P.erase 547, p) →
  (∃ q ∈ P, q < 2^258 ∧ q % 3 = 2 ∧ q % 2097152 = 1 ∧
    ∃ t : ℕ, 20 ≤ t ∧ t ≤ 256 ∧ q ∣ 2^(2^t)+1) →
  11 ∉ P → 13 ∈ P → 19 ∈ P → 17 ∈ P →
  2^255 ∣ (∏ p ∈ P, (p+1)) →
  2188 * (∏ p ∈ P, (p+1)) < 4374 * ∏ p ∈ P, p →
  (2^256+1)*2188*(∏ p ∈ P, (p+1)) < 2^256*4374*∏ p ∈ P, p := by
  intro P hp hbase hd hq h11 h13 h19 h17 _ hi
  obtain ⟨a,hd⟩ := hd
  obtain ⟨q,hq,_,h3,h2,_⟩ := hq
  by_contra! hf
  have hF : coreFixed ⊆ P := by
    intro t ht
    simp only [coreFixed,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | assumption | exact hbase (by decide +kernel)
  have h := start (initial_cover hp hd hF h11 hq h2 h3 hi hf)
  obtain ⟨k,hk,e⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
  have bad := move0 c0 (move1 c1 (move2 c2 (move3 c3 (move4 c4 (move5 c5 (move6 c6 (move7 c7 (move8 c8 (move9 c9 (move10 c10 (move11 c11 (move12 c12 (move13 c13 (move14 c14 (move15 c15 (move16 c16 (move17 c17 (move18 c18 (move19 c19 (move20 c20 (move21 c21 (move22 c22 (move23 c23 (move24 c24 (move25 c25 (by simp))))))))))))))))))))))))))
  apply bad k hk
  exact ⟨P,a,q,hp,hd,hq,h2,h3,hi,hf,e.symm⟩
end OzanSearch.Table

namespace OzanSearch
open Finset
def smallProducts : List ℕ → ℕ → ℕ → List ℕ
  | [],_,a => [a]
  | r::rs,K,a => smallProducts rs K a ++
      (if a*r≤K then smallProducts rs K (a*r) else [])
theorem products_cover (L : List ℕ) (D : Finset ℕ) (K a : ℕ)
    (hsub : D ⊆ L.toFinset) (hpos : ∀ r∈D,0<r) (hle : a*(∏ r∈D,r)≤K) :
    a*(∏ r∈D,r)∈smallProducts L K a := by
  induction L generalizing D a with
  | nil =>
    have e : D=∅ := by simpa using hsub
    simp [e,smallProducts]
  | cons r rs ih =>
    rw [List.toFinset_cons] at hsub
    rw [smallProducts,List.mem_append]
    by_cases hr : r∈D
    · right
      have sub : D.erase r ⊆ rs.toFinset := by
        intro x hx
        exact (mem_insert.mp (hsub (mem_of_mem_erase hx))).resolve_left (ne_of_mem_erase hx)
      have ps : ∀ x∈D.erase r, 0<x := fun x hx => hpos x (mem_of_mem_erase hx)
      have pos := Finset.prod_pos ps
      have e := mul_prod_erase D (fun r : ℕ => r) hr
      change r*(∏ x∈D.erase r,x) = ∏ x∈D,x at e
      rw [← e,← mul_assoc] at hle ⊢
      rw [if_pos ((Nat.le_mul_of_pos_right (a*r) pos).trans hle)]
      exact ih _ _ sub ps hle
    · left
      apply ih D a _ hpos hle
      intro x hx
      exact (mem_insert.mp (hsub hx)).resolve_left (fun e => hr (e ▸ hx))
def quickWindow (B j : ℕ) (us : List ℕ) (w : ℕ → ℕ) : Finset ℕ :=
  (range (j+1)).biUnion fun i =>
    ((smallProducts us (2*B+1) (3^i)).toFinset).biUnion fun n =>
      let t := 2^((2*B+1)/n).log2*n-1
      if B<t ∧ t≤2*B ∧ ¬(1<w t ∧ w t<t ∧ t%w t=0) then {t} else ∅
theorem quick_covers {U : Finset ℕ} {us : List ℕ} (hsub : U⊆us.toFinset) (B j : ℕ) (w : ℕ → ℕ) :
    trialWindow B j U w ⊆ quickWindow B j us w := by
  intro t ht
  obtain ⟨D,hD,iMem⟩ := mem_biUnion.mp ht
  obtain ⟨i,hi,ht⟩ := mem_biUnion.mp iMem
  let n := 3^i*(∏ x∈D,x)
  let u := 2^((2*B+1)/n).log2*n-1
  change t∈(if B<u ∧ u≤2*B ∧ _ then {_} else ∅) at ht
  split at ht
  next h =>
    have np : 0<n := by
      by_contra! h0
      have hn : n=0 := by omega
      have hh := h.1; simp [u,hn] at hh
    have kp : 0<2^((2*B+1)/n).log2 := by positivity
    have hn : n≤2*B+1 := by
      have ha := Nat.le_mul_of_pos_left n kp
      have hh := h.2.1; change 2^((2*B+1)/n).log2*n-1≤2*B at hh; omega
    have ps : ∀ r∈D, 0<r := by
      intro r hr
      by_contra! hz
      have e : r=0 := by omega
      have hprod := mul_prod_erase D (fun x : ℕ => x) hr
      change r*(∏ x∈D.erase r,x)=∏ x∈D,x at hprod
      rw [e,zero_mul] at hprod
      simp [n,← hprod] at np
    have hd := products_cover us D (2*B+1) (3^i) ((mem_powerset.mp hD).trans hsub) ps hn
    exact mem_biUnion.mpr ⟨i,hi,mem_biUnion.mpr ⟨n,List.mem_toFinset.mpr hd,by change t ∈ (if B<u ∧ u≤2*B ∧ _ then {u} else ∅); rw [if_pos h]; exact ht⟩⟩
  next => simp at ht
end OzanSearch

namespace OzanSearch
open Finset
theorem successors_mono (L : List ℕ) (U W V T : Finset ℕ) (B : ℕ)
    (hn : L.Nodup) (hs : W⊆V) : successors L U W T B ⊆ successors L U V T B := by
  intro R hr
  obtain ⟨hm,hkeep⟩ := mem_filter.mp hr
  obtain ⟨X,hX,rfl⟩ := mem_image.mp hm
  apply mem_filter.mpr; refine ⟨mem_image.mpr ⟨X,?_,rfl⟩,hkeep⟩
  rw [search_exact _ _ (hn.filter _) _ _] at hX ⊢
  refine ⟨hX.1.trans ?_,hX.2⟩
  intro x h
  simp only [List.mem_toFinset,List.mem_filter,decide_eq_true_eq] at h ⊢
  exact ⟨h.1,hs h.2⟩

def quickRow (f : ℕ → Finset ℕ) (d : ℕ → List ℕ) (w : ℕ → ℕ) (L : List ℕ) (B : ℕ) (r : Row) : Bool :=
  let T := f r.1
  let us := d r.1
  let U := us.toFinset
  let V := quickWindow B (fastSpare T) us w
  decide (pool T = U ∧ V ⊆ L.toFinset ∧ ∀ S∈successors L U V T B, S∈r.2.map f)
theorem quickRow_sound {f : ℕ → Finset ℕ} {d : ℕ → List ℕ} {w : ℕ → ℕ} {L : List ℕ} {B : ℕ} {r : Row}
    (hn : L.Nodup) (hc : quickRow f d w L B r = true) : rowCheck f w L B r = true := by
  unfold quickRow at hc
  rw [decide_eq_true_eq] at hc
  obtain ⟨he,hv,hd⟩ := hc
  unfold rowCheck; apply decide_eq_true
  rw [he]
  have h := quick_covers (Subset.rfl (s:=(d r.1).toFinset)) B (fastSpare (f r.1)) w
  exact ⟨h.trans hv,fun S hs => hd S (successors_mono L _ _ _ _ B hn h hs)⟩
theorem quick_all {f : ℕ → Finset ℕ} {d : ℕ → List ℕ} {w : ℕ → ℕ} {L : List ℕ} {B : ℕ} {rows : List Row}
    (hn : L.Nodup) (h : rows.all (quickRow f d w L B) = true) : rows.all (rowCheck f w L B) = true :=
  List.all_eq_true.mpr (fun r hr => quickRow_sound hn (List.all_eq_true.mp h r hr))
end OzanSearch

namespace OzanSearch.Table
def u0 : List (List ℕ) := [[127,103,73,67,61,47],[487,103,73,67,47],[103,73,67,61,47],[487,127,73,67,47,13],[127,73,67,61,47,13],[487,73,67,47,13],[73,67,61,47,13],[487,127,103,67,47,37],[127,103,67,61,47,37],[487,103,67,47,37],[103,67,61,47,37],[487,127,67,47,37,13],[127,67,61,47,37,13],[541,487,127,103,73,47],[487,271,127,103,73,47],[541,127,103,73,61,47],[271,127,103,73,61,47],[487,127,103,73,47,17],[127,103,73,61,47,17],[541,487,103,73,47],[487,271,103,73,47],[541,103,73,61,47],[271,103,73,61,47],[487,103,73,47,17],[103,73,61,47,17],[541,487,127,73,47,13],[487,271,127,73,47,13],[541,127,73,61,47,13],[271,127,73,61,47,13],[487,127,73,47,17,13],[127,73,61,47,17,13],[541,487,73,47,13]]
def u1 : List (List ℕ) := [[487,271,73,47,13],[541,73,61,47,13],[271,73,61,47,13],[541,487,127,103,47,37],[487,271,127,103,47,37],[541,127,103,61,47,37],[271,127,103,61,47,37],[487,127,103,47,37,17],[127,103,61,47,37,17],[541,487,103,47,37],[541,487,127,47,37,13],[487,271,127,47,37,13],[127,103,73,67,47,31],[103,73,67,47,31],[127,73,67,47,31,13],[127,103,67,47,37,31],[541,127,103,73,47,31],[271,127,103,73,47,31],[127,103,73,47,31,17],[487,191,127,103,73,67],[191,127,103,73,67,61],[487,383,127,103,73,67],[383,127,103,73,67,61],[487,401,127,103,73],[401,127,103,73,61],[487,127,103,73,67],[127,103,73,67,61],[487,191,103,73,67],[191,103,73,67,61],[487,383,103,73,67],[383,103,73,67,61],[487,401,103,73]]
def u2 : List (List ℕ) := [[487,103,73,67],[487,191,127,73,67,13],[191,127,73,67,61,13],[487,311,127,73,67],[311,127,73,67,61],[487,383,127,73,67,13],[383,127,73,67,61,13],[487,401,127,73,13],[401,127,73,61,13],[487,127,73,67,13],[127,73,67,61,13],[487,191,127,103,67,37],[191,127,103,67,61,37],[487,383,127,103,67,37],[383,127,103,67,61,37],[487,127,103,101,73],[127,103,101,73,61],[541,487,191,127,103,73],[487,271,191,127,103,73],[541,191,127,103,73,61],[271,191,127,103,73,61],[487,191,127,103,73,17],[191,127,103,73,61,17],[541,487,383,127,103,73],[487,383,271,127,103,73],[541,383,127,103,73,61],[383,271,127,103,73,61],[541,487,127,103,73],[487,271,127,103,73],[541,127,103,73,61],[271,127,103,73,61],[487,383,127,103,73,17]]
def u3 : List (List ℕ) := [[191,127,103,73,67,31],[487,151,127,103,67,47],[751,487,103,73,67],[823,751,487,73,67],[823,487,73,67,47],[751,103,73,67,61],[823,751,73,67,61],[823,73,67,61,47],[751,487,127,73,67,13],[751,127,73,67,61,13],[751,487,127,103,67,37],[823,751,487,127,67,37],[823,487,127,67,47,37],[751,127,103,67,61,37],[823,751,127,67,61,37],[823,127,67,61,47,37],[751,541,487,127,103,73],[823,751,541,487,127,73],[823,541,487,127,73,47],[751,487,271,127,103,73],[823,751,487,271,127,73],[823,487,271,127,73,47],[751,541,127,103,73,61],[823,751,541,127,73,61],[823,541,127,73,61,47],[751,271,127,103,73,61],[823,751,271,127,73,61],[823,271,127,73,61,47],[751,487,127,103,73,17],[823,751,487,127,73,17],[1087,823,751,487,127,73],[1087,751,487,127,103,73]]
def u4 : List (List ℕ) := [[823,487,127,73,47,17],[1087,823,487,127,73,47],[1087,487,127,103,73,47],[751,127,103,73,61,17],[823,751,127,73,61,17],[1087,823,751,127,73,61],[1087,751,127,103,73,61],[823,127,73,61,47,17],[1087,823,127,73,61,47],[1087,127,103,73,61,47],[751,541,487,103,73],[823,751,541,487,73],[823,541,487,73,47],[751,541,487,127,73,13],[751,127,103,73,67,31],[823,751,127,73,67,31],[991,823,751,127,73,67],[991,751,127,103,73,67],[823,127,73,67,47,31],[991,823,127,73,67,47],[991,127,103,73,67,47],[823,487,191,127,73,67],[823,191,127,73,67,61],[823,487,383,127,73,67],[1951,127,103,73,67,47],[2143,127,103,73,61,47],[2143,823,751,487,73],[2143,751,487,103,73],[2143,823,487,73,47],[2143,487,103,73,47],[1951,823,751,73,67],[2143,1951,823,751,73]]
def u5 : List (List ℕ) := [[2143,823,751,73,61],[1951,751,103,73,67],[2143,1951,751,103,73],[2143,751,103,73,61],[1951,823,73,67,47],[2143,1951,823,73,47],[2143,823,73,61,47],[1663,751,487,127,73,67],[2143,1663,751,487,127,73],[1741,751,487,127,73],[2143,751,487,127,73,13],[1663,487,127,73,67,47],[2143,1663,487,127,73,47],[2143,487,127,73,47,13],[1951,1663,751,127,73,67],[2143,1951,1663,751,127,73],[2143,1663,751,127,73,61],[2143,1951,751,127,73,13],[1951,823,751,541,127,73],[8191,1951,127,103,73,67,47],[8191,2143,127,103,73,61,47],[8191,127,103,73,67,61,47],[9343,8191,1951,127,103,67,47],[13183,9343,8191,1951,127,67,47],[15607,13183,9343,8191,127,67,47],[16381,15607,13183,9343,127,67,47],[16381,13183,9343,1951,127,67,47],[15607,9343,8191,127,103,67,47],[16381,15607,9343,127,103,67,47],[16381,9343,1951,127,103,67,47],[9781,8191,1951,127,103,47],[13183,9781,8191,1951,127,47]]
def u6 : List (List ℕ) := [[15607,13183,9781,8191,127,47],[16381,15607,13183,9781,127,47],[16381,13183,9781,1951,127,47],[15607,9781,8191,127,103,47],[16381,15607,9781,127,103,47],[16381,9781,1951,127,103,47],[13183,8191,1951,127,73,67,47],[13723,13183,8191,1951,127,67],[15607,13723,13183,8191,127,67],[16381,15607,13723,13183,127,67],[16381,13723,13183,1951,127,67],[15607,13183,8191,127,73,67,47],[16381,15607,13183,127,73,67,47],[16381,13183,1951,127,73,67,47],[13723,8191,1951,127,103,67],[15607,13723,8191,127,103,67],[16381,15607,13723,127,103,67],[16381,13723,1951,127,103,67],[15607,8191,127,103,73,67,47],[16381,15607,127,103,73,67,47],[16381,1951,127,103,73,67,47],[9343,1951,127,103,67,47],[13183,9343,1951,127,67,47],[15607,13183,9343,127,67,47],[15607,9343,127,103,67,47],[9781,1951,127,103,47],[13183,9781,1951,127,47],[15607,13183,9781,127,47],[15607,9781,127,103,47],[13183,1951,127,73,67,47],[13723,13183,1951,127,67],[15607,13723,13183,127,67]]
def u7 : List (List ℕ) := [[15607,13183,127,73,67,47],[13723,1951,127,103,67],[15607,13723,127,103,67],[15607,127,103,73,67,47],[9343,8191,2143,127,103,61,47],[11467,9343,8191,2143,127,103],[13183,11467,9343,8191,2143,127],[16381,13183,11467,9343,2143,127],[16381,11467,9343,2143,127,103],[13183,9343,8191,2143,127,61,47],[15493,13183,9343,8191,2143,47],[16381,15493,13183,9343,2143,47],[16381,13183,9343,2143,127,61,47],[15493,9343,8191,2143,103,47],[16381,15493,9343,2143,103,47],[16381,9343,2143,127,103,61,47],[11467,8191,2143,127,103,73],[13183,11467,8191,2143,127,73],[16381,13183,11467,2143,127,73],[16381,11467,2143,127,103,73],[13183,8191,2143,127,73,61,47],[13723,13183,8191,2143,127,61],[15493,13723,13183,8191,2143],[16381,15493,13723,13183,2143],[16381,13723,13183,2143,127,61],[15493,13183,8191,2143,73,47],[16381,15493,13183,2143,73,47],[16381,13183,2143,127,73,61,47],[13723,8191,2143,127,103,61],[15493,13723,8191,2143,103],[16381,15493,13723,2143,103],[16381,13723,2143,127,103,61]]
def u8 : List (List ℕ) := [[15493,8191,2143,103,73,47],[16381,15493,2143,103,73,47],[16381,2143,127,103,73,61,47],[9343,2143,127,103,61,47],[11467,9343,2143,127,103],[13183,11467,9343,2143,127],[13183,9343,2143,127,61,47],[15493,13183,9343,2143,47],[15493,9343,2143,103,47],[11467,2143,127,103,73],[13183,11467,2143,127,73],[13183,2143,127,73,61,47],[13723,13183,2143,127,61],[15493,13723,13183,2143],[15493,13183,2143,73,47],[13723,2143,127,103,61],[15493,13723,2143,103],[15493,2143,103,73,47],[9343,8191,127,103,67,61,47],[11467,9343,8191,127,103,67],[13183,11467,9343,8191,127,67],[16381,13183,11467,9343,127,67],[16381,11467,9343,127,103,67],[13183,9343,8191,127,67,61,47],[15493,13183,9343,8191,67,47],[16381,15493,13183,9343,67,47],[16381,13183,9343,127,67,61,47],[15493,9343,8191,103,67,47],[16381,15493,9343,103,67,47],[16381,9343,127,103,67,61,47],[9781,8191,127,103,61,47],[11467,9781,8191,127,103]]
def u9 : List (List ℕ) := [[13183,11467,9781,8191,127],[16381,13183,11467,9781,127],[16381,11467,9781,127,103],[13183,9781,8191,127,61,47],[15493,13183,9781,8191,47],[16381,15493,13183,9781,47],[16381,13183,9781,127,61,47],[15493,9781,8191,103,47],[16381,15493,9781,103,47],[16381,9781,127,103,61,47],[11467,8191,127,103,73,67],[13183,11467,8191,127,73,67],[16381,13183,11467,127,73,67],[16381,11467,127,103,73,67],[13183,8191,127,73,67,61,47],[13723,13183,8191,127,67,61],[15493,13723,13183,8191,67],[16381,15493,13723,13183,67],[16381,13723,13183,127,67,61],[15493,13183,8191,73,67,47],[16381,15493,13183,73,67,47],[16381,13183,127,73,67,61,47],[13723,8191,127,103,67,61],[15493,13723,8191,103,67],[16381,15493,13723,103,67],[16381,13723,127,103,67,61],[15493,8191,103,73,67,47],[16381,15493,103,73,67,47],[16381,127,103,73,67,61,47],[9343,127,103,67,61,47],[11467,9343,127,103,67],[13183,11467,9343,127,67]]
def u10 : List (List ℕ) := [[13183,9343,127,67,61,47],[15493,13183,9343,67,47],[15493,9343,103,67,47],[9781,127,103,61,47],[11467,9781,127,103],[13183,11467,9781,127],[13183,9781,127,61,47],[15493,13183,9781,47],[15493,9781,103,47],[11467,127,103,73,67],[13183,11467,127,73,67],[13183,127,73,67,61,47],[13723,13183,127,67,61],[15493,13723,13183,67],[15493,13183,73,67,47],[13723,127,103,67,61],[15493,103,73,67,47],[34303,15607,13183,9343,8191,127,47],[34303,16381,13183,9343,1951,127,47],[34303,13183,9343,8191,1951,127,47],[26161,16381,15607,9343,67,47],[34303,26161,16381,15607,9343,47],[34303,16381,15607,9343,127,103,47],[26161,15607,9343,8191,67,47],[34303,26161,15607,9343,8191,47],[34303,15607,9343,8191,127,103,47],[26161,16381,9343,1951,67,47],[34303,26161,16381,9343,1951,47],[34303,16381,9343,1951,127,103,47],[26161,9343,8191,1951,67,47],[34303,26161,9343,8191,1951,47],[34303,9343,8191,1951,127,103,47]]
def u11 : List (List ℕ) := [[26161,16381,15607,9781,47],[26161,15607,9781,8191,47],[26161,16381,9781,1951,47],[26161,9781,8191,1951,47],[34303,16381,15607,13723,13183,127],[34303,15607,13723,13183,8191,127],[34303,16381,13723,13183,1951,127],[34303,13723,13183,8191,1951,127],[18541,16381,15607,13183,67,47],[34303,18541,16381,15607,13183,47],[34303,16381,15607,13183,127,73,47],[18541,15607,13183,8191,67,47],[34303,18541,15607,13183,8191,47],[34303,15607,13183,8191,127,73,47],[18541,16381,13183,1951,67,47],[34303,18541,16381,13183,1951,47],[34303,16381,13183,1951,127,73,47],[18541,13183,8191,1951,67,47],[34303,18541,13183,8191,1951,47],[34303,13183,8191,1951,127,73,47],[26161,16381,15607,13723,67],[34303,26161,16381,15607,13723],[34303,16381,15607,13723,127,103],[26161,15607,13723,8191,67],[34303,26161,15607,13723,8191],[34303,15607,13723,8191,127,103],[26161,16381,13723,1951,67],[34303,26161,16381,13723,1951],[34303,16381,13723,1951,127,103],[26161,13723,8191,1951,67],[34303,26161,13723,8191,1951],[34303,13723,8191,1951,127,103]]
def u12 : List (List ℕ) := [[18541,16381,15607,103,67,47],[34303,18541,16381,15607,103,47],[26161,16381,15607,73,67,47],[34303,26161,16381,15607,73,47],[34303,16381,15607,127,103,73,47],[18541,15607,8191,103,67,47],[34303,18541,15607,8191,103,47],[26161,15607,8191,73,67,47],[34303,26161,15607,8191,73,47],[34303,15607,8191,127,103,73,47],[18541,16381,1951,103,67,47],[34303,18541,16381,1951,103,47],[26161,16381,1951,73,67,47],[34303,26161,16381,1951,73,47],[34303,16381,1951,127,103,73,47],[18541,8191,1951,103,67,47],[34303,18541,8191,1951,103,47],[26161,8191,1951,73,67,47],[34303,26161,8191,1951,73,47],[34303,8191,1951,127,103,73,47],[34303,15607,13183,9343,127,47],[34303,13183,9343,1951,127,47],[26161,15607,9343,67,47],[34303,26161,15607,9343,47],[34303,15607,9343,127,103,47],[26161,9343,1951,67,47],[34303,26161,9343,1951,47],[34303,9343,1951,127,103,47],[26161,15607,9781,47],[26161,9781,1951,47],[34303,15607,13723,13183,127],[34303,13723,13183,1951,127]]
def u13 : List (List ℕ) := [[18541,15607,13183,67,47],[34303,18541,15607,13183,47],[34303,15607,13183,127,73,47],[18541,13183,1951,67,47],[34303,18541,13183,1951,47],[34303,13183,1951,127,73,47],[26161,15607,13723,67],[34303,26161,15607,13723],[34303,15607,13723,127,103],[26161,13723,1951,67],[34303,26161,13723,1951],[34303,13723,1951,127,103],[18541,15607,103,67,47],[34303,18541,15607,103,47],[26161,15607,73,67,47],[34303,26161,15607,73,47],[34303,15607,127,103,73,47],[18541,1951,103,67,47],[34303,18541,1951,103,47],[26161,1951,73,67,47],[34303,26161,1951,73,47],[34303,1951,127,103,73,47],[26161,16381,11467,9343,2143],[26161,11467,9343,8191,2143],[31231,16381,13183,9343,2143,127,47],[31231,13183,9343,8191,2143,127,47],[26161,16381,9343,2143,61,47],[31231,26161,16381,9343,2143,47],[31231,16381,9343,2143,127,103,47],[26161,9343,8191,2143,61,47],[31231,26161,9343,8191,2143,47],[31231,9343,8191,2143,127,103,47]]
def u14 : List (List ℕ) := [[18541,16381,13183,11467,2143],[18541,13183,11467,8191,2143],[18541,16381,11467,2143,103],[26161,16381,11467,2143,73],[18541,11467,8191,2143,103],[26161,11467,8191,2143,73],[31231,16381,13723,13183,2143,127],[31231,13723,13183,8191,2143,127],[18541,16381,13183,2143,61,47],[31231,18541,16381,13183,2143,47],[31231,16381,13183,2143,127,73,47],[18541,13183,8191,2143,61,47],[31231,18541,13183,8191,2143,47],[31231,13183,8191,2143,127,73,47],[26161,16381,13723,2143,61],[31231,26161,16381,13723,2143],[31231,16381,13723,2143,127,103],[26161,13723,8191,2143,61],[31231,26161,13723,8191,2143],[31231,13723,8191,2143,127,103],[18541,16381,2143,103,61,47],[31231,18541,16381,2143,103,47],[26161,16381,2143,73,61,47],[31231,26161,16381,2143,73,47],[31231,16381,2143,127,103,73,47],[18541,8191,2143,103,61,47],[31231,18541,8191,2143,103,47],[26161,8191,2143,73,61,47],[31231,26161,8191,2143,73,47],[31231,8191,2143,127,103,73,47],[26161,11467,9343,2143],[31231,13183,9343,2143,127,47]]
def u15 : List (List ℕ) := [[26161,9343,2143,61,47],[31231,26161,9343,2143,47],[31231,9343,2143,127,103,47],[18541,13183,11467,2143],[18541,11467,2143,103],[26161,11467,2143,73],[31231,13723,13183,2143,127],[18541,13183,2143,61,47],[31231,18541,13183,2143,47],[31231,13183,2143,127,73,47],[26161,13723,2143,61],[31231,26161,13723,2143],[31231,13723,2143,127,103],[18541,2143,103,61,47],[31231,18541,2143,103,47],[26161,2143,73,61,47],[31231,26161,2143,73,47],[31231,2143,127,103,73,47],[34303,16381,13183,11467,9343,127],[34303,16381,15493,13183,9343,47],[31231,16381,13183,9343,127,67,47],[34303,31231,16381,13183,9343,127,47],[34303,16381,13183,9343,127,61,47],[68071,16381,15607,13183,9343,47],[50383,15607,13183,9343,8191,127],[68071,15607,13183,9343,8191,47],[50383,16381,13183,9343,1951,127],[68071,16381,13183,9343,1951,47],[50383,13183,9343,8191,1951,127],[68071,13183,9343,8191,1951,47],[52321,34303,16381,15607,9343,47],[50383,26161,16381,15607,9343]]
def u16 : List (List ℕ) := [[52321,50383,16381,15607,9343],[52321,16381,15607,9343,67,47],[50383,16381,15607,9343,127,103],[55207,16381,15607,9343,127,47],[68071,16381,15607,9343,103,47],[52321,34303,15607,9343,8191,47],[50383,26161,15607,9343,8191],[52321,50383,15607,9343,8191],[52321,15607,9343,8191,67,47],[50383,15607,9343,8191,127,103],[55207,15607,9343,8191,127,47],[68071,15607,9343,8191,103,47],[52321,34303,16381,9343,1951,47],[50383,26161,16381,9343,1951],[52321,50383,16381,9343,1951],[52321,16381,9343,1951,67,47],[50383,16381,9343,1951,127,103],[55207,16381,9343,1951,127,47],[68071,16381,9343,1951,103,47],[52321,34303,9343,8191,1951,47],[50383,26161,9343,8191,1951],[52321,50383,9343,8191,1951],[52321,9343,8191,1951,67,47],[50383,9343,8191,1951,127,103],[55207,9343,8191,1951,127,47],[68071,9343,8191,1951,103,47],[52321,16381,15607,9781,47],[52321,15607,9781,8191,47],[52321,16381,9781,1951,47],[52321,9781,8191,1951,47],[68071,16381,15607,13723,13183],[68071,15607,13723,13183,8191]]
def u17 : List (List ℕ) := [[68071,16381,13723,13183,1951],[68071,13723,13183,8191,1951],[50383,18541,16381,15607,13183],[50383,16381,15607,13183,127,73],[68071,16381,15607,13183,73,47],[50383,18541,15607,13183,8191],[50383,15607,13183,8191,127,73],[68071,15607,13183,8191,73,47],[50383,18541,16381,13183,1951],[50383,16381,13183,1951,127,73],[68071,16381,13183,1951,73,47],[50383,18541,13183,8191,1951],[50383,13183,8191,1951,127,73],[68071,13183,8191,1951,73,47],[52321,34303,16381,15607,13723],[52321,16381,15607,13723,67],[55207,16381,15607,13723,127],[68071,16381,15607,13723,103],[52321,34303,15607,13723,8191],[52321,15607,13723,8191,67],[55207,15607,13723,8191,127],[68071,15607,13723,8191,103],[52321,34303,16381,13723,1951],[52321,16381,13723,1951,67],[55207,16381,13723,1951,127],[68071,16381,13723,1951,103],[52321,34303,13723,8191,1951],[52321,13723,8191,1951,67],[50383,18541,16381,15607,103],[55207,18541,16381,15607,47],[52321,34303,16381,15607,73,47],[50383,26161,16381,15607,73]]
def u18 : List (List ℕ) := [[52321,50383,16381,15607,73],[52321,16381,15607,73,67,47],[50383,16381,15607,127,103,73],[55207,16381,15607,127,73,47],[68071,16381,15607,103,73,47],[50383,18541,15607,8191,103],[55207,18541,15607,8191,47],[52321,34303,15607,8191,73,47],[50383,26161,15607,8191,73],[52321,50383,15607,8191,73],[52321,15607,8191,73,67,47],[50383,15607,8191,127,103,73],[55207,15607,8191,127,73,47],[68071,15607,8191,103,73,47],[50383,18541,16381,1951,103],[55207,18541,16381,1951,47],[52321,34303,16381,1951,73,47],[50383,26161,16381,1951,73],[52321,50383,16381,1951,73],[52321,16381,1951,73,67,47],[50383,16381,1951,127,103,73],[55207,16381,1951,127,73,47],[68071,16381,1951,103,73,47],[52321,34303,8191,1951,73,47],[50383,15607,13183,9343,127],[68071,15607,13183,9343,47],[52321,34303,15607,9343,47],[52321,50383,15607,9343],[52321,15607,9343,67,47],[52321,16381,11467,9343,2143],[52321,11467,9343,8191,2143],[52321,31231,16381,9343,2143,47]]
def u19 : List (List ℕ) := [[52321,16381,9343,2143,61,47],[50263,16381,9343,2143,127,47],[52321,31231,9343,8191,2143,47],[52321,9343,8191,2143,61,47],[50263,9343,8191,2143,127,47],[52321,16381,11467,2143,73],[52321,11467,8191,2143,73],[52321,31231,16381,13723,2143],[52321,16381,13723,2143,61],[50263,16381,13723,2143,127],[52321,31231,13723,8191,2143],[52321,31231,16381,2143,73,47],[52321,16381,2143,73,61,47],[131071,16381,15607,13183,9343,127,67,47],[131071,34303,15607,13183,9343,8191,127,47],[131071,50383,15607,13183,9343,8191,127],[131071,68071,15607,13183,9343,8191,47],[131071,15607,13183,9343,8191,127,67,47],[131071,34303,16381,13183,9343,1951,127,47],[131071,50383,16381,13183,9343,1951,127],[131071,68071,16381,13183,9343,1951,47],[131071,16381,13183,9343,1951,127,67,47],[131071,34303,13183,9343,8191,1951,127,47],[131071,50383,13183,9343,8191,1951,127],[131071,68071,13183,9343,8191,1951,47],[131071,13183,9343,8191,1951,127,67,47],[131071,52321,34303,16381,15607,9343,47],[131071,34303,26161,16381,15607,9343,47],[131071,52321,50383,16381,15607,9343],[131071,50383,26161,16381,15607,9343],[131071,52321,16381,15607,9343,67,47],[131071,26161,16381,15607,9343,67,47]]
def u20 : List (List ℕ) := [[131071,34303,16381,15607,9343,127,103,47],[131071,50383,16381,15607,9343,127,103],[131071,55207,16381,15607,9343,127,47],[131071,68071,16381,15607,9343,103,47],[131071,16381,15607,9343,127,103,67,47],[131071,52321,34303,15607,9343,8191,47],[131071,34303,26161,15607,9343,8191,47],[131071,52321,50383,15607,9343,8191],[131071,50383,26161,15607,9343,8191],[131071,52321,15607,9343,8191,67,47],[131071,26161,15607,9343,8191,67,47],[131071,34303,15607,9343,8191,127,103,47],[131071,50383,15607,9343,8191,127,103],[131071,55207,15607,9343,8191,127,47],[131071,68071,15607,9343,8191,103,47],[131071,15607,9343,8191,127,103,67,47],[131071,52321,34303,16381,9343,1951,47],[131071,34303,26161,16381,9343,1951,47],[131071,52321,50383,16381,9343,1951],[131071,50383,26161,16381,9343,1951],[131071,52321,16381,9343,1951,67,47],[131071,26161,16381,9343,1951,67,47],[131071,34303,16381,9343,1951,127,103,47],[131071,50383,16381,9343,1951,127,103],[131071,55207,16381,9343,1951,127,47],[131071,68071,16381,9343,1951,103,47],[131071,16381,9343,1951,127,103,67,47],[131071,52321,34303,9343,8191,1951,47],[131071,16381,15607,13183,9781,127,47],[131071,15607,13183,9781,8191,127,47],[131071,16381,13183,9781,1951,127,47],[131071,13183,9781,8191,1951,127,47]]
def u21 : List (List ℕ) := [[131071,52321,16381,15607,9781,47],[131071,26161,16381,15607,9781,47],[131071,16381,15607,9781,127,103,47],[131071,52321,15607,9781,8191,47],[131071,26161,15607,9781,8191,47],[131071,52321,16381,9781,1951,47],[131071,26161,16381,9781,1951,47],[131071,34303,16381,15607,13723,13183,127],[131071,68071,16381,15607,13723,13183],[131071,16381,15607,13723,13183,127,67],[131071,34303,15607,13723,13183,8191,127],[131071,68071,15607,13723,13183,8191],[131071,15607,13723,13183,8191,127,67],[131071,34303,16381,13723,13183,1951,127],[131071,68071,16381,13723,13183,1951],[131071,16381,13723,13183,1951,127,67],[131071,34303,13723,13183,8191,1951,127],[131071,34303,18541,16381,15607,13183,47],[131071,50383,18541,16381,15607,13183],[131071,18541,16381,15607,13183,67,47],[74167,34303,16381,15607,13183,47],[131071,74167,34303,16381,15607,13183,47],[131071,34303,16381,15607,13183,127,73,47],[74167,50383,16381,15607,13183],[131071,74167,50383,16381,15607,13183],[131071,50383,16381,15607,13183,127,73],[131071,68071,16381,15607,13183,73,47],[74167,16381,15607,13183,67,47],[131071,74167,16381,15607,13183,67,47],[131071,16381,15607,13183,127,73,67,47],[131071,34303,18541,15607,13183,8191,47],[131071,50383,18541,15607,13183,8191]]
def u22 : List (List ℕ) := [[131071,18541,15607,13183,8191,67,47],[131071,74167,34303,15607,13183,8191,47],[131071,34303,15607,13183,8191,127,73,47],[131071,34303,18541,16381,13183,1951,47],[131071,50383,18541,16381,13183,1951],[131071,18541,16381,13183,1951,67,47],[131071,74167,34303,16381,13183,1951,47],[131071,34303,16381,13183,1951,127,73,47],[131071,52321,34303,16381,15607,13723],[131071,34303,26161,16381,15607,13723],[131071,52321,16381,15607,13723,67],[131071,26161,16381,15607,13723,67],[131071,34303,16381,15607,13723,127,103],[131071,55207,16381,15607,13723,127],[131071,68071,16381,15607,13723,103],[131071,16381,15607,13723,127,103,67],[131071,52321,34303,15607,13723,8191],[131071,34303,26161,15607,13723,8191],[131071,52321,15607,13723,8191,67],[131071,52321,34303,16381,13723,1951],[131071,34303,26161,16381,13723,1951],[131071,52321,16381,13723,1951,67],[131071,34303,18541,16381,15607,103,47],[131071,50383,18541,16381,15607,103],[131071,55207,18541,16381,15607,47],[131071,18541,16381,15607,103,67,47],[131071,52321,34303,16381,15607,73,47],[131071,34303,26161,16381,15607,73,47],[131071,52321,50383,16381,15607,73],[131071,52321,16381,15607,73,67,47],[131071,16381,13183,11467,9343,2143,127],[131071,13183,11467,9343,8191,2143,127]]
def u23 : List (List ℕ) := [[131071,52321,16381,11467,9343,2143],[131071,26161,16381,11467,9343,2143],[131071,16381,11467,9343,2143,127,103],[131071,52321,11467,9343,8191,2143],[131071,16381,15493,13183,9343,2143,47],[131071,15493,13183,9343,8191,2143,47],[131071,31231,16381,13183,9343,2143,127,47],[131071,16381,13183,9343,2143,127,61,47],[131071,31231,13183,9343,8191,2143,127,47],[131071,16381,15493,9343,2143,103,47],[131071,52321,31231,16381,9343,2143,47],[131071,31231,26161,16381,9343,2143,47],[131071,52321,16381,9343,2143,61,47],[131071,18541,16381,13183,11467,2143],[131071,74167,16381,13183,11467,2143],[131071,16381,13183,11467,2143,127,73],[131071,16381,15493,13723,13183,2143],[131071,31231,16381,13723,13183,2143,127],[131071,31231,18541,16381,13183,2143,47],[272287,131071,16381,15607,13183,9343,47],[272287,16381,15607,13183,9343,47],[262111,131071,34303,15607,13183,9343,127,47],[274423,262111,131071,15607,13183,9343,127,47],[274423,131071,15607,13183,9343,8191,127,47],[262111,34303,15607,13183,9343,127,47],[274423,262111,15607,13183,9343,127,47],[274423,15607,13183,9343,8191,127,47],[262111,131071,50383,15607,13183,9343,127],[262111,50383,15607,13183,9343,127],[262111,131071,68071,15607,13183,9343,47],[262111,68071,15607,13183,9343,47],[262111,131071,15607,13183,9343,127,67,47]]
def u24 : List (List ℕ) := [[272287,262111,131071,15607,13183,9343,47],[272287,131071,15607,13183,9343,8191,47],[249727,131071,34303,16381,13183,9343,127,47],[274423,249727,131071,16381,13183,9343,127,47],[274423,131071,16381,13183,9343,1951,127,47],[249727,34303,16381,13183,9343,127,47],[274423,249727,16381,13183,9343,127,47],[274423,16381,13183,9343,1951,127,47],[249727,131071,50383,16381,13183,9343,127],[249727,50383,16381,13183,9343,127],[249727,131071,68071,16381,13183,9343,47],[249727,68071,16381,13183,9343,47],[249727,131071,16381,13183,9343,127,67,47],[272287,249727,131071,16381,13183,9343,47],[261433,131071,16381,13183,9343,127,47],[272287,131071,16381,13183,9343,1951,47],[274423,52321,16381,15607,9343,47],[274423,131071,26161,16381,15607,9343,47],[274423,26161,16381,15607,9343,47],[210943,131071,34303,16381,15607,9343,127,47],[274423,210943,131071,16381,15607,9343,127,47],[274423,131071,16381,15607,9343,127,103,47],[210943,34303,16381,15607,9343,127,47],[274423,210943,16381,15607,9343,127,47],[274423,16381,15607,9343,127,103,47],[210943,131071,50383,16381,15607,9343,127],[210943,131071,68071,16381,15607,9343,47],[262111,131071,52321,34303,15607,9343,47],[274423,262111,131071,52321,15607,9343,47],[274423,131071,52321,15607,9343,8191,47],[274423,262111,52321,15607,9343,47],[249727,131071,52321,34303,16381,9343,47]]
def u25 : List (List ℕ) := [[274423,249727,131071,52321,16381,9343,47],[274423,131071,52321,16381,9343,1951,47],[274423,249727,52321,16381,9343,47],[274423,131071,16381,15607,13723,13183,127],[274423,16381,15607,13723,13183,127],[272287,131071,16381,15607,13723,13183],[272287,16381,15607,13723,13183],[274423,262111,131071,15607,13723,13183,127],[274423,131071,18541,16381,15607,13183,47],[274423,18541,16381,15607,13183,47],[274423,149503,131071,16381,15607,13183,127,47],[274423,131071,52321,16381,15607,13723],[274423,52321,16381,15607,13723],[274423,131071,26161,16381,15607,13723],[499423,68071,16381,13183,9343,47],[524287,499423,68071,16381,13183,9343,47],[524287,68071,16381,15607,13183,9343,47],[499423,272287,131071,16381,13183,9343,47],[524287,499423,272287,131071,16381,13183,9343,47],[524287,272287,131071,16381,15607,13183,9343,47],[499423,131071,16381,13183,9343,127,67,47],[524287,499423,131071,16381,13183,9343,127,67,47],[524287,131071,16381,15607,13183,9343,127,67,47],[499423,272287,16381,13183,9343,47],[524287,499423,272287,16381,13183,9343,47],[524287,272287,16381,15607,13183,9343,47],[499423,16381,13183,9343,127,67,47],[524287,499423,16381,13183,9343,127,67,47],[524287,16381,15607,13183,9343,127,67,47],[499423,274423,262111,131071,13183,9343,127,47],[524221,499423,274423,131071,13183,9343,127,47],[524287,524221,499423,274423,131071,13183,9343,127,47]]
def u26 : List (List ℕ) := [[524287,499423,274423,262111,131071,13183,9343,127,47],[524221,274423,131071,15607,13183,9343,127,47],[524287,524221,274423,131071,15607,13183,9343,127,47],[524287,274423,262111,131071,15607,13183,9343,127,47],[499423,262111,131071,34303,13183,9343,127,47],[524221,499423,131071,34303,13183,9343,127,47],[524287,524221,499423,131071,34303,13183,9343,127,47],[524287,499423,262111,131071,34303,13183,9343,127,47],[524221,131071,34303,15607,13183,9343,127,47],[524287,524221,131071,34303,15607,13183,9343,127,47],[524287,262111,131071,34303,15607,13183,9343,127,47],[499423,274423,131071,13183,9343,8191,127,47],[524287,499423,274423,131071,13183,9343,8191,127,47],[524287,274423,131071,15607,13183,9343,8191,127,47],[524287,499423,131071,34303,13183,9343,8191,127,47],[524287,131071,34303,15607,13183,9343,8191,127,47],[524287,524221,499423,274423,13183,9343,127,47],[524287,274423,249727,131071,16381,13183,9343,127,47],[524287,249727,131071,34303,16381,13183,9343,127,47],[524287,366787,274423,131071,16381,13183,9343,127],[524287,274423,131071,16381,13183,9343,1951,127,47],[499423,274423,52321,16381,9343,47],[524287,499423,274423,52321,16381,9343,47],[524287,274423,52321,16381,15607,9343,47],[499423,52321,34303,16381,9343,47],[524287,499423,52321,34303,16381,9343,47],[524287,52321,34303,16381,15607,9343,47],[499423,274423,131071,26161,16381,9343,47],[524287,499423,274423,131071,26161,16381,9343,47],[524287,274423,131071,26161,16381,15607,9343,47],[499423,131071,34303,26161,16381,9343,47],[524287,499423,131071,34303,26161,16381,9343,47]]
def u27 : List (List ℕ) := [[524287,131071,34303,26161,16381,15607,9343,47],[499423,274423,26161,16381,9343,47],[524287,499423,274423,26161,16381,9343,47],[524287,274423,26161,16381,15607,9343,47],[499423,34303,26161,16381,9343,47],[524287,499423,34303,26161,16381,9343,47],[524287,34303,26161,16381,15607,9343,47],[403063,131071,52321,16381,15607,9343],[499423,403063,131071,52321,16381,9343],[524287,499423,403063,131071,52321,16381,9343],[524287,403063,131071,52321,16381,15607,9343],[499423,131071,52321,50383,16381,9343],[524287,499423,131071,52321,50383,16381,9343],[524287,131071,52321,50383,16381,15607,9343],[403063,52321,16381,15607,9343],[499423,403063,52321,16381,9343],[524287,499423,403063,52321,16381,9343],[524287,403063,52321,16381,15607,9343],[499423,52321,50383,16381,9343],[524287,499423,52321,50383,16381,9343],[524287,52321,50383,16381,15607,9343],[403063,131071,26161,16381,15607,9343],[499423,403063,131071,26161,16381,9343],[524287,499423,403063,131071,26161,16381,9343],[524287,403063,131071,26161,16381,15607,9343],[499423,131071,50383,26161,16381,9343],[524287,499423,131071,50383,26161,16381,9343],[524287,131071,50383,26161,16381,15607,9343],[524287,499423,403063,26161,16381,9343],[499423,131071,52321,16381,9343,67,47],[524287,499423,131071,52321,16381,9343,67,47],[524287,131071,52321,16381,15607,9343,67,47]]
def u28 : List (List ℕ) := [[524287,499423,52321,16381,9343,67,47],[524287,52321,16381,15607,9343,67,47],[499423,131071,16381,13183,9781,127,47],[524287,499423,131071,16381,13183,9781,127,47],[524287,131071,16381,15607,13183,9781,127,47],[499423,16381,13183,9781,127,47],[524287,499423,16381,13183,9781,127,47],[524287,16381,15607,13183,9781,127,47],[524287,499423,131071,52321,16381,9781,47],[524287,131071,52321,16381,15607,9781,47],[499423,274423,131071,16381,13723,13183,127],[524287,499423,274423,131071,16381,13723,13183,127],[524287,274423,131071,16381,15607,13723,13183,127],[499423,131071,34303,16381,13723,13183,127],[524287,499423,131071,34303,16381,13723,13183,127],[524287,131071,34303,16381,15607,13723,13183,127],[499423,274423,16381,13723,13183,127],[524287,499423,274423,16381,13723,13183,127],[524287,274423,16381,15607,13723,13183,127],[499423,34303,16381,13723,13183,127],[524287,499423,34303,16381,13723,13183,127],[524287,34303,16381,15607,13723,13183,127],[499423,131071,68071,16381,13723,13183],[524287,499423,131071,68071,16381,13723,13183],[524287,131071,68071,16381,15607,13723,13183],[499423,274423,131071,18541,16381,13183,47],[524287,499423,274423,131071,18541,16381,13183,47],[524287,274423,131071,18541,16381,15607,13183,47],[499423,131071,34303,18541,16381,13183,47],[524287,499423,131071,34303,18541,16381,13183,47],[524287,131071,34303,18541,16381,15607,13183,47],[524287,499423,274423,18541,16381,13183,47]]
def u29 : List (List ℕ) := [[499423,274423,131071,52321,16381,13723],[524287,499423,274423,131071,52321,16381,13723],[524287,274423,131071,52321,16381,15607,13723],[524287,499423,131071,52321,34303,16381,13723],[524287,131071,52321,34303,16381,15607,13723],[524287,131071,16381,13183,11467,9343,2143,127],[770047,499423,68071,16381,13183,9343],[770047,524287,68071,16381,15607,13183,9343],[1048573,770047,68071,16381,15607,13183,9343],[1048573,68071,16381,15607,13183,9343,47],[770047,68071,16381,15607,13183,9343],[770047,524287,499423,272287,131071,16381,13183,9343],[1048573,770047,499423,272287,131071,16381,13183,9343],[1048573,499423,272287,131071,16381,13183,9343,47],[770047,499423,272287,131071,16381,13183,9343],[770047,524287,272287,131071,16381,15607,13183,9343],[1048573,770047,272287,131071,16381,15607,13183,9343],[1048573,272287,131071,16381,15607,13183,9343,47],[770047,272287,131071,16381,15607,13183,9343],[770047,524287,499423,131071,16381,13183,9343,127,67],[1048573,770047,499423,131071,16381,13183,9343,127,67],[1048573,499423,131071,16381,13183,9343,127,67,47],[770047,499423,131071,16381,13183,9343,127,67],[770047,524287,131071,16381,15607,13183,9343,127,67],[1048573,770047,131071,16381,15607,13183,9343,127,67],[1048573,131071,16381,15607,13183,9343,127,67,47],[770047,131071,16381,15607,13183,9343,127,67],[770047,524287,499423,272287,16381,13183,9343],[1048573,770047,499423,272287,16381,13183,9343],[1048573,499423,272287,16381,13183,9343,47],[770047,499423,272287,16381,13183,9343],[770047,524287,272287,16381,15607,13183,9343]]
def u30 : List (List ℕ) := [[1048573,770047,272287,16381,15607,13183,9343],[1048573,272287,16381,15607,13183,9343,47],[770047,272287,16381,15607,13183,9343],[770047,524287,499423,16381,13183,9343,127,67],[1048573,770047,499423,16381,13183,9343,127,67],[1048573,499423,16381,13183,9343,127,67,47],[770047,499423,16381,13183,9343,127,67],[770047,524287,16381,15607,13183,9343,127,67],[1048573,770047,16381,15607,13183,9343,127,67],[1048573,16381,15607,13183,9343,127,67,47],[770047,16381,15607,13183,9343,127,67],[1048573,499423,274423,52321,16381,9343,47],[770047,499423,274423,52321,16381,9343],[770047,524287,274423,52321,16381,15607,9343],[1048573,770047,274423,52321,16381,15607,9343],[1048573,274423,52321,16381,15607,9343,47],[770047,274423,52321,16381,15607,9343],[770047,524287,499423,52321,34303,16381,9343],[1048573,770047,499423,52321,34303,16381,9343],[1048573,499423,52321,34303,16381,9343,47],[770047,499423,52321,34303,16381,9343],[770047,524287,52321,34303,16381,15607,9343],[1048573,770047,52321,34303,16381,15607,9343],[1048573,52321,34303,16381,15607,9343,47],[770047,52321,34303,16381,15607,9343],[770047,524287,499423,274423,131071,26161,16381,9343],[1048573,770047,499423,274423,131071,26161,16381,9343],[1048573,499423,274423,131071,26161,16381,9343,47],[770047,499423,274423,131071,26161,16381,9343],[770047,524287,274423,131071,26161,16381,15607,9343],[1048573,770047,274423,131071,26161,16381,15607,9343],[1048573,274423,131071,26161,16381,15607,9343,47]]
def u31 : List (List ℕ) := [[770047,274423,131071,26161,16381,15607,9343],[770047,524287,499423,131071,34303,26161,16381,9343],[1048573,770047,499423,131071,34303,26161,16381,9343],[1048573,499423,131071,34303,26161,16381,9343,47],[770047,499423,131071,34303,26161,16381,9343],[770047,524287,131071,34303,26161,16381,15607,9343],[1048573,770047,131071,34303,26161,16381,15607,9343],[1048573,131071,34303,26161,16381,15607,9343,47],[1048573,770047,499423,274423,26161,16381,9343],[1048573,499423,403063,131071,52321,16381,9343],[1048573,403063,131071,52321,16381,15607,9343],[1048573,499423,131071,52321,50383,16381,9343],[1048573,131071,52321,50383,16381,15607,9343],[1048573,499423,403063,52321,16381,9343],[1048573,403063,52321,16381,15607,9343],[1048573,499423,52321,50383,16381,9343],[1048573,52321,50383,16381,15607,9343],[770047,524287,499423,131071,16381,13183,9781,127],[1048573,770047,499423,131071,16381,13183,9781,127],[1048573,499423,131071,16381,13183,9781,127,47],[770047,499423,131071,16381,13183,9781,127],[770047,524287,131071,16381,15607,13183,9781,127],[1048573,770047,131071,16381,15607,13183,9781,127],[1048573,131071,16381,15607,13183,9781,127,47],[770047,131071,16381,15607,13183,9781,127],[1048573,770047,499423,16381,13183,9781,127],[1048573,499423,274423,131071,16381,13723,13183,127],[1048573,274423,131071,16381,15607,13723,13183,127],[1048573,499423,131071,34303,16381,13723,13183,127],[1048573,131071,34303,16381,15607,13723,13183,127],[1048573,499423,274423,16381,13723,13183,127],[1048573,274423,16381,15607,13723,13183,127]]
def u32 : List (List ℕ) := [[1756483,524287,499423,68071,16381,13183],[2178271,524287,499423,16381,13183,9343,47],[2178271,770047,499423,16381,13183,9343],[1756483,499423,68071,16381,13183],[2178271,1756483,499423,16381,13183],[2178271,499423,16381,13183,9343,47],[2178271,1048573,770047,16381,15607,13183,9343],[2178271,770047,524287,16381,15607,13183,9343],[1756483,1048573,68071,16381,15607,13183],[2178271,1756483,1048573,16381,15607,13183],[2178271,1048573,16381,15607,13183,9343,47],[1756483,524287,68071,16381,15607,13183],[2178271,1756483,524287,16381,15607,13183],[2178271,524287,16381,15607,13183,9343,47],[2178271,770047,16381,15607,13183,9343],[1756483,68071,16381,15607,13183],[2178271,1756483,16381,15607,13183],[2178271,16381,15607,13183,9343,47],[1756483,1048573,499423,272287,131071,16381,13183],[1756483,524287,499423,272287,131071,16381,13183],[1756483,499423,272287,131071,16381,13183],[1756483,1048573,272287,131071,16381,15607,13183],[1756483,524287,272287,131071,16381,15607,13183],[1756483,272287,131071,16381,15607,13183],[1251961,1048573,770047,499423,131071,16381,13183,127],[1251961,770047,524287,499423,131071,16381,13183,127],[1251961,1048573,499423,131071,16381,13183,127,47],[1599691,1048573,499423,131071,16381,13183,9343],[1756483,1048573,499423,131071,16381,13183,127,67],[1251961,524287,499423,131071,16381,13183,127,47],[1599691,524287,499423,131071,16381,13183,9343],[1756483,524287,499423,131071,16381,13183,127,67]]
def u33 : List (List ℕ) := [[1251961,770047,499423,131071,16381,13183,127],[1251961,499423,131071,16381,13183,127,47],[1251961,1048573,770047,131071,16381,15607,13183,127],[2091337,1048573,770047,131071,16381,13183,9343,127],[1251961,770047,524287,131071,16381,15607,13183,127],[2091337,770047,524287,131071,16381,13183,9343,127],[1251961,1048573,131071,16381,15607,13183,127,47],[1599691,1048573,131071,16381,15607,13183,9343],[1756483,1048573,131071,16381,15607,13183,127,67],[2091337,1756483,1048573,131071,16381,13183,127],[2091337,1048573,131071,16381,13183,9343,127,47],[1251961,524287,131071,16381,15607,13183,127,47],[1756483,524287,131071,16381,15607,13183,127,67],[2091337,1756483,524287,131071,16381,13183,127],[2091337,524287,131071,16381,13183,9343,127,47],[1674271,131071,34303,16381,15607,9343,47],[1756483,131071,52321,34303,16381,15607],[1674271,524287,499423,274423,16381,9343,47],[2195383,1674271,524287,499423,16381,9343,47],[1756483,524287,499423,274423,52321,16381],[2195383,1756483,524287,499423,52321,16381],[2195383,524287,499423,52321,16381,9343,47],[1674271,770047,499423,274423,16381,9343],[2195383,1674271,770047,499423,16381,9343],[2195383,770047,499423,52321,16381,9343],[1674271,499423,274423,16381,9343,47],[1756483,1674271,499423,274423,16381],[2195383,1756483,1674271,499423,16381],[2195383,1674271,499423,16381,9343,47],[1756483,499423,274423,52321,16381],[2195383,1756483,499423,52321,16381],[2195383,499423,52321,16381,9343,47]]
def u34 : List (List ℕ) := [[1674271,1048573,770047,274423,16381,15607,9343],[2195383,1048573,770047,52321,16381,15607,9343],[1674271,770047,524287,274423,16381,15607,9343],[2195383,1674271,770047,524287,16381,15607,9343],[2195383,770047,524287,52321,16381,15607,9343],[1674271,1048573,274423,16381,15607,9343,47],[1756483,1674271,1048573,274423,16381,15607],[2195383,1756483,1674271,1048573,16381,15607],[2195383,1674271,1048573,16381,15607,9343,47],[1756483,1048573,274423,52321,16381,15607],[2195383,1756483,1048573,52321,16381,15607],[2195383,1048573,52321,16381,15607,9343,47],[1674271,524287,274423,16381,15607,9343,47],[1756483,1674271,524287,274423,16381,15607],[2195383,1756483,1674271,524287,16381,15607],[2195383,1674271,524287,16381,15607,9343,47],[1756483,524287,274423,52321,16381,15607],[2195383,1756483,524287,52321,16381,15607],[2195383,524287,52321,16381,15607,9343,47],[1674271,770047,274423,16381,15607,9343],[2195383,1674271,770047,16381,15607,9343],[2195383,770047,52321,16381,15607,9343],[1674271,274423,16381,15607,9343,47],[1756483,1674271,274423,16381,15607],[2195383,1756483,1674271,16381,15607],[2195383,1674271,16381,15607,9343,47],[1756483,274423,52321,16381,15607],[2195383,1756483,52321,16381,15607],[2195383,52321,16381,15607,9343,47],[1674271,1048573,770047,499423,34303,16381,9343],[1674271,770047,524287,499423,34303,16381,9343],[1674271,1048573,499423,34303,16381,9343,47]]
def u35 : List (List ℕ) := [[1756483,1674271,1048573,499423,34303,16381],[1756483,1048573,499423,52321,34303,16381],[1674271,524287,499423,34303,16381,9343,47],[1756483,1674271,524287,499423,34303,16381],[1756483,524287,499423,52321,34303,16381],[1674271,770047,499423,34303,16381,9343],[1674271,499423,34303,16381,9343,47],[1756483,1674271,499423,34303,16381],[1756483,499423,52321,34303,16381],[1674271,1048573,770047,34303,16381,15607,9343],[1674271,770047,524287,34303,16381,15607,9343],[1674271,1048573,34303,16381,15607,9343,47],[1756483,1674271,1048573,34303,16381,15607],[1756483,1048573,52321,34303,16381,15607],[1674271,524287,34303,16381,15607,9343,47],[1756483,1674271,524287,34303,16381,15607],[1756483,524287,52321,34303,16381,15607],[1674271,770047,34303,16381,15607,9343],[1674271,34303,16381,15607,9343,47],[2195383,1048573,770047,499423,131071,26161,16381,9343],[1674271,1048573,499423,403063,131071,16381,9343],[1674271,524287,499423,403063,131071,16381,9343],[1674271,499423,403063,131071,16381,9343],[1674271,1048573,403063,131071,16381,15607,9343],[1674271,524287,403063,131071,16381,15607,9343],[1674271,403063,131071,16381,15607,9343],[1674271,1048573,499423,131071,50383,16381,9343],[1674271,524287,499423,131071,50383,16381,9343],[1674271,499423,131071,50383,16381,9343],[1674271,1048573,131071,50383,16381,15607,9343],[1674271,524287,131071,50383,16381,15607,9343],[2195383,1048573,499423,131071,16381,13723,13183,127]]
def u36 : List (List ℕ) := [[2195383,524287,499423,131071,16381,13723,13183,127],[2195383,1048573,131071,16381,15607,13723,13183,127],[2478403,524287,499423,68071,16381,9343],[3079627,524287,499423,68071,13183,9343],[2478403,2178271,499423,16381,9343],[3079627,2178271,499423,13183,9343],[2478403,499423,68071,16381,9343],[3079627,499423,68071,13183,9343],[2478403,2178271,1048573,16381,15607,9343],[3079627,2178271,1048573,15607,13183,9343],[2478403,1048573,68071,16381,15607,9343],[3079627,1048573,68071,15607,13183,9343],[2478403,2178271,524287,16381,15607,9343],[3079627,2178271,524287,15607,13183,9343],[2478403,524287,68071,16381,15607,9343],[3079627,524287,68071,15607,13183,9343],[4194271,1048573,770047,499423,272287,16381,13183,9343],[4194271,770047,524287,499423,272287,16381,13183,9343],[4194271,1756483,1048573,499423,272287,16381,13183],[2478403,1048573,499423,272287,131071,16381,9343],[4194271,2478403,1048573,499423,272287,16381,9343],[3079627,1048573,499423,272287,131071,13183,9343],[4194271,3079627,1048573,499423,272287,13183,9343],[4194271,1048573,499423,272287,16381,13183,9343,47],[4194271,1756483,524287,499423,272287,16381,13183],[2478403,524287,499423,272287,131071,16381,9343],[4194271,2478403,524287,499423,272287,16381,9343],[3079627,524287,499423,272287,131071,13183,9343],[4194271,3079627,524287,499423,272287,13183,9343],[4194271,524287,499423,272287,16381,13183,9343,47],[4194271,770047,499423,272287,16381,13183,9343],[4194271,1048573,770047,272287,16381,15607,13183,9343]]
def u37 : List (List ℕ) := [[4194271,770047,524287,272287,16381,15607,13183,9343],[4194271,1756483,1048573,272287,16381,15607,13183],[4194271,1048573,272287,16381,15607,13183,9343,47],[3348481,1251961,1048573,770047,499423,131071,16381],[4194271,3348481,1251961,1048573,770047,499423,16381],[4194271,1251961,1048573,770047,499423,16381,13183,127],[4194271,1048573,770047,499423,16381,13183,9343,127,67],[3079627,1674271,131071,34303,15607,9343],[4194271,1674271,34303,16381,15607,9343,47],[4194271,1756483,52321,34303,16381,15607],[3079627,131071,52321,34303,15607,9343],[4194271,3079627,52321,34303,15607,9343],[4194271,52321,34303,16381,15607,9343,47],[3079627,1674271,524287,499423,274423,9343],[3079627,2195383,524287,499423,52321,9343],[3079627,524287,499423,274423,52321,9343],[3079627,2195383,1674271,499423,9343],[3079627,1674271,499423,274423,9343],[3079627,2195383,499423,52321,9343],[3079627,499423,274423,52321,9343],[3079627,2195383,1674271,1048573,15607,9343],[3079627,1674271,1048573,274423,15607,9343],[3079627,2195383,1048573,52321,15607,9343],[3079627,1048573,274423,52321,15607,9343],[3079627,2195383,1674271,524287,15607,9343],[3079627,1674271,524287,274423,15607,9343],[3079627,2195383,524287,52321,15607,9343],[3079627,524287,274423,52321,15607,9343],[3079627,1674271,1048573,499423,34303,9343],[3079627,1048573,499423,52321,34303,9343],[3079627,1674271,524287,499423,34303,9343],[4194271,1674271,1048573,499423,403063,16381,9343]]
def u38 : List (List ℕ) := [[4194271,1048573,499423,403063,52321,16381,9343],[4194271,1674271,524287,499423,403063,16381,9343],[4194271,524287,499423,403063,52321,16381,9343],[4194271,1674271,1048573,403063,16381,15607,9343],[8713087,1756483,524287,499423,16381,13183],[8713087,2478403,524287,499423,16381,9343],[8713087,3079627,524287,499423,13183,9343],[8713087,524287,499423,16381,13183,9343,47],[8713087,770047,499423,16381,13183,9343],[8713087,1048573,770047,16381,15607,13183,9343],[8713087,770047,524287,16381,15607,13183,9343],[8713087,1756483,1048573,16381,15607,13183],[8713087,2478403,1048573,16381,15607,9343],[8713087,3079627,1048573,15607,13183,9343],[8713087,1048573,16381,15607,13183,9343,47],[6697087,4194271,1756483,34303,16381,15607],[6697087,1756483,131071,34303,16381,15607],[6697087,4194271,3079627,34303,15607,9343],[6697087,3079627,131071,34303,15607,9343],[6697087,4194271,34303,16381,15607,9343,47],[6697087,131071,34303,16381,15607,9343,47],[6697087,1048573,499423,274423,16381,9343,47],[6697087,1756483,524287,499423,274423,16381],[6697087,3079627,2195383,524287,499423,9343],[6697087,2195383,524287,499423,16381,9343,47],[6697087,3079627,524287,499423,274423,9343],[6697087,524287,499423,274423,16381,9343,47],[6697087,2195383,770047,499423,16381,9343],[6697087,770047,499423,274423,16381,9343],[6697087,2195383,1048573,770047,16381,15607,9343],[6697087,1048573,770047,274423,16381,15607,9343],[6697087,2195383,770047,524287,16381,15607,9343]]
def u39 : List (List ℕ) := [[6697087,770047,524287,274423,16381,15607,9343],[6697087,2195383,1756483,1048573,16381,15607],[6697087,1756483,1048573,274423,16381,15607],[6697087,3079627,2195383,1048573,15607,9343],[6697087,2195383,1048573,16381,15607,9343,47],[6697087,3079627,1048573,274423,15607,9343],[6697087,1048573,274423,16381,15607,9343,47],[6697087,2195383,1756483,524287,16381,15607],[16777183,8713087,1756483,499423,16381,13183],[16777183,1756483,499423,68071,16381,13183],[16777183,2178271,499423,16381,13183,9343,47],[16777183,8713087,2478403,499423,16381,9343],[16777183,2478403,499423,68071,16381,9343],[16777183,8713087,3079627,499423,13183,9343],[16777183,3079627,499423,68071,13183,9343],[16777183,8713087,499423,16381,13183,9343,47],[12797347,524287,499423,16381,13183,9343],[16777183,12797347,499423,16381,13183,9343],[16777183,499423,68071,16381,13183,9343,47],[16777183,2178271,770047,16381,15607,13183,9343],[16777183,2195383,1674271,499423,16381,9343,47],[16777183,3079627,1674271,499423,274423,9343],[16777183,1674271,499423,274423,16381,9343,47],[16777183,2195383,1756483,499423,52321,16381],[16777183,6697087,1756483,499423,274423,16381],[16777183,1756483,499423,274423,52321,16381],[16777183,6697087,3079627,2195383,499423,9343],[16777183,3079627,2195383,499423,52321,9343],[16777183,6697087,2195383,499423,16381,9343,47],[16777183,2195383,499423,52321,16381,9343,47],[16777183,6697087,3079627,499423,274423,9343],[16777183,3079627,499423,274423,52321,9343]]
def u40 : List (List ℕ) := [[16777183,6697087,499423,274423,16381,9343,47],[16777183,499423,274423,52321,16381,9343,47],[16777183,2195383,1674271,770047,16381,15607,9343],[33548287,8713087,1756483,524287,499423,13183],[33548287,16777183,1756483,499423,68071,13183],[33548287,1756483,524287,499423,68071,13183],[33548287,16777183,2178271,499423,13183,9343,47],[33548287,2178271,524287,499423,13183,9343,47],[33548287,16777183,8713087,2478403,499423,9343],[33548287,8713087,2478403,524287,499423,9343],[33548287,16777183,2478403,499423,68071,9343],[33548287,2478403,524287,499423,68071,9343],[33548287,16777183,8713087,499423,13183,9343,47],[33548287,2178271,1048573,770047,15607,13183,9343],[33548287,8713087,1048573,770047,15607,13183,9343],[33548287,1048573,770047,68071,15607,13183,9343],[33548287,4194271,1674271,34303,15607,9343,47],[33554167,33548287,1674271,34303,15607,9343,47],[33554167,1674271,34303,16381,15607,9343,47],[33548287,1674271,131071,34303,15607,9343,47],[33548287,6697087,4194271,1756483,34303,15607],[33554167,33548287,6697087,1756483,34303,15607],[33554167,6697087,1756483,34303,16381,15607],[26788351,4194271,1756483,34303,16381,15607],[33548287,26788351,4194271,1756483,34303,15607],[33554167,33548287,26788351,1756483,34303,15607],[33554167,26788351,1756483,34303,16381,15607],[33548287,4194271,1756483,52321,34303,15607],[33554167,33548287,1756483,52321,34303,15607],[33554167,1756483,52321,34303,16381,15607],[33548287,6697087,1756483,131071,34303,15607],[26788351,1756483,131071,34303,16381,15607]]
def u41 : List (List ℕ) := [[33548287,26788351,1756483,131071,34303,15607],[33548287,1756483,131071,52321,34303,15607],[33554167,6697087,3079627,34303,15607,9343],[26788351,4194271,3079627,34303,15607,9343],[33554167,26788351,3079627,34303,15607,9343],[33554167,3079627,52321,34303,15607,9343],[33548287,6697087,1048573,499423,274423,9343,47],[26788351,1048573,499423,274423,16381,9343,47],[33548287,26788351,1048573,499423,274423,9343,47],[33548287,1048573,499423,274423,52321,9343,47],[33548287,16777183,2195383,1674271,499423,9343,47],[33548287,2195383,1674271,524287,499423,9343,47],[33548287,16777183,1674271,499423,274423,9343,47],[33548287,1674271,524287,499423,274423,9343,47],[26788351,16777183,2195383,1756483,499423,16381],[33548287,26788351,16777183,2195383,1756483,499423],[33548287,16777183,2195383,1756483,499423,52321],[26788351,2195383,1756483,524287,499423,16381],[33548287,26788351,2195383,1756483,524287,499423],[33548287,2195383,1756483,524287,499423,52321],[33548287,16777183,6697087,1756483,499423,274423],[33548287,6697087,1756483,524287,499423,274423],[26788351,16777183,1756483,499423,274423,16381],[33548287,26788351,16777183,1756483,499423,274423],[33548287,16777183,1756483,499423,274423,52321],[26788351,16777183,3079627,2195383,499423,9343],[26788351,3079627,2195383,524287,499423,9343],[33548287,16777183,6697087,2195383,499423,9343,47],[33548287,6697087,2195383,524287,499423,9343,47],[33548287,1674271,1048573,770047,274423,15607,9343],[33548287,6697087,2195383,1048573,770047,15607,9343],[26788351,2195383,1048573,770047,16381,15607,9343]]
def u42 : List (List ℕ) := [[33548287,26788351,2195383,1048573,770047,15607,9343],[33548287,2195383,1048573,770047,52321,15607,9343],[63926143,33548287,8713087,1756483,524287,13183],[63926143,8713087,1756483,524287,16381,13183],[63926143,33548287,16777183,1756483,68071,13183],[63926143,16777183,1756483,68071,16381,13183],[63926143,33548287,1756483,524287,68071,13183],[63926143,1756483,524287,68071,16381,13183],[63926143,33548287,16777183,2178271,13183,9343,47],[63926143,16777183,2178271,16381,13183,9343,47],[63926143,33548287,2178271,524287,13183,9343,47],[63926143,2178271,524287,16381,13183,9343,47],[63926143,33548287,16777183,8713087,2478403,9343],[63926143,16777183,8713087,2478403,16381,9343],[63926143,33548287,8713087,2478403,524287,9343],[63926143,8713087,2478403,524287,16381,9343],[63926143,33548287,16777183,2478403,68071,9343],[63926143,16777183,8713087,3079627,13183,9343],[67108351,3079627,1674271,34303,15607,9343],[63926143,33548287,6697087,1048573,274423,9343,47],[63926143,6697087,1048573,274423,16381,9343,47],[63926143,33548287,26788351,1048573,274423,9343,47],[63926143,26788351,1048573,274423,16381,9343,47],[63926143,33548287,1048573,274423,52321,9343,47],[63926143,1048573,274423,52321,16381,9343,47],[63926143,33548287,16777183,2195383,1674271,9343,47],[63926143,16777183,2195383,1674271,16381,9343,47],[63926143,33548287,2195383,1674271,524287,9343,47],[63926143,2195383,1674271,524287,16381,9343,47],[63926143,16777183,3079627,1674271,274423,9343],[63926143,3079627,1674271,524287,274423,9343],[63926143,26788351,16777183,2195383,1756483,16381]]
def u43 : List (List ℕ) := [[63926143,33548287,16777183,2195383,1756483,52321],[63926143,16777183,2195383,1756483,52321,16381],[63926143,33548287,26788351,2195383,1756483,524287],[63926143,26788351,2195383,1756483,524287,16381],[63926143,33548287,2195383,1756483,524287,52321],[63926143,2195383,1756483,524287,52321,16381],[63926143,16777183,6697087,3079627,2195383,9343],[63926143,6697087,3079627,2195383,524287,9343],[139409407,63926143,33548287,16777183,1756483,13183],[139409407,33548287,16777183,1756483,499423,13183],[139409407,63926143,16777183,1756483,16381,13183],[139409407,16777183,1756483,499423,16381,13183],[139409407,63926143,33548287,1756483,524287,13183],[214306783,33554167,33548287,1756483,34303,15607],[214306783,63926143,33548287,1048573,274423,9343,47],[214306783,33548287,1048573,499423,274423,9343,47],[197096191,63926143,6697087,1048573,274423,9343],[214306783,197096191,63926143,1048573,274423,9343],[214306783,63926143,1048573,274423,16381,9343,47],[197096191,6697087,1048573,499423,274423,9343],[214306783,197096191,1048573,499423,274423,9343],[214306783,1048573,499423,274423,16381,9343,47],[197096191,63926143,16777183,2195383,1674271,9343],[197096191,16777183,2195383,1674271,499423,9343],[306151423,33548287,2178271,1048573,770047,15607,13183],[306151423,214306783,63926143,33548287,1048573,274423,47],[306151423,63926143,33548287,6697087,1048573,274423,47],[306151423,214306783,33548287,1048573,499423,274423,47],[306151423,33548287,6697087,1048573,499423,274423,47],[306151423,214306783,197096191,63926143,1048573,274423],[306151423,214306783,63926143,1048573,274423,16381,47],[306151423,33548287,16777183,2195383,1674271,499423,47]]
def u44 : List (List ℕ) := [[306151423,197096191,63926143,16777183,2195383,1674271],[306151423,63926143,16777183,2195383,1674271,16381,47],[2147483647,16777183,8713087,1756483,499423,16381,13183],[2147477503,306151423,33548287,2178271,770047,15607,13183],[2147483647,2147477503,306151423,33548287,2178271,770047,15607,13183],[2147483647,306151423,33548287,2178271,1048573,770047,15607,13183],[2147483647,2147477503,1166529607,33548287,2178271,770047,13183],[2147483647,1166529607,33548287,2178271,1048573,770047,13183],[2147483647,2147477503,33548287,2178271,770047,15607,13183,9343],[2147483647,33548287,2178271,1048573,770047,15607,13183,9343],[2147477503,306151423,214306783,63926143,33548287,274423,47],[2147483647,2147477503,306151423,214306783,63926143,33548287,274423,47],[2147483647,306151423,214306783,63926143,33548287,1048573,274423,47],[2147477503,214306783,63926143,33548287,274423,9343,47],[2147483647,2147477503,214306783,63926143,33548287,274423,9343,47],[2147483647,214306783,63926143,33548287,1048573,274423,9343,47],[2147477503,306151423,63926143,33548287,6697087,274423,47],[2147483647,2147477503,306151423,63926143,33548287,6697087,274423,47],[2147483647,306151423,63926143,33548287,6697087,1048573,274423,47],[2147483647,63926143,33548287,16777183,2195383,1674271,9343,47],[2147483647,33548287,26788351,16777183,2195383,1756483,499423],[3154110403,2147483647,63926143,33548287,2195383,1674271,9343],[3154110403,63926143,33548287,2195383,1674271,9343],[8182546303,2147483647,2147477503,306151423,214306783,33548287,274423,47],[8182546303,3154110403,2147483647,33548287,2195383,1674271,9343],[8182546303,2147483647,33548287,16777183,2195383,1674271,9343,47],[8182546303,3154110403,33548287,2195383,1674271,9343],[8182546303,33548287,16777183,2195383,1674271,9343,47]]
def d (k : ℕ) : List ℕ := (([u0,u1,u2,u3,u4,u5,u6,u7,u8,u9,u10,u11,u12,u13,u14,u15,u16,u17,u18,u19,u20,u21,u22,u23,u24,u25,u26,u27,u28,u29,u30,u31,u32,u33,u34,u35,u36,u37,u38,u39,u40,u41,u42,u43,u44][k/32]?.getD [])[k%32]?).getD []
end OzanSearch.Table

namespace OzanSearch.Table
open ReplayData
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr0b0 : r0b0.all (quickRow f d w l0 547) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr0b1 : r0b1.all (quickRow f d w l0 547) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr0b2 : r0b2.all (quickRow f d w l0 547) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr0b3 : r0b3.all (quickRow f d w l0 547) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr0b4 : r0b4.all (quickRow f d w l0 547) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr0b5 : r0b5.all (quickRow f d w l0 547) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr0b6 : r0b6.all (quickRow f d w l0 547) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr0b7 : r0b7.all (quickRow f d w l0 547) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr0b8 : r0b8.all (quickRow f d w l0 547) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr0b9 : r0b9.all (quickRow f d w l0 547) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr0b10 : r0b10.all (quickRow f d w l0 547) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr0b11 : r0b11.all (quickRow f d w l0 547) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr0b12 : r0b12.all (quickRow f d w l0 547) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr0b13 : r0b13.all (quickRow f d w l0 547) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr0b14 : r0b14.all (quickRow f d w l0 547) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr0b15 : r0b15.all (quickRow f d w l0 547) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr0b16 : r0b16.all (quickRow f d w l0 547) = true := by decide +kernel
theorem checked0 : rows0.all (rowCheck f w l0 547) = true := by
  apply quick_all (d:=d) (by decide +kernel)
  simp only [rows0,List.all_append,cr0b0,cr0b1,cr0b2,cr0b3,cr0b4,cr0b5,cr0b6,cr0b7,cr0b8,cr0b9,cr0b10,cr0b11,cr0b12,cr0b13,cr0b14,cr0b15,cr0b16,Bool.and_self]
end OzanSearch.Table

namespace OzanSearch.Table
open ReplayData
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr1b0 : r1b0.all (quickRow f d w l1 1094) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr1b1 : r1b1.all (quickRow f d w l1 1094) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr1b2 : r1b2.all (quickRow f d w l1 1094) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr1b3 : r1b3.all (quickRow f d w l1 1094) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr1b4 : r1b4.all (quickRow f d w l1 1094) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr1b5 : r1b5.all (quickRow f d w l1 1094) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr1b6 : r1b6.all (quickRow f d w l1 1094) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr1b7 : r1b7.all (quickRow f d w l1 1094) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr1b8 : r1b8.all (quickRow f d w l1 1094) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr1b9 : r1b9.all (quickRow f d w l1 1094) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr1b10 : r1b10.all (quickRow f d w l1 1094) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr1b11 : r1b11.all (quickRow f d w l1 1094) = true := by decide +kernel
theorem checked1 : rows1.all (rowCheck f w l1 1094) = true := by
  apply quick_all (d:=d) (by decide +kernel)
  simp only [rows1,List.all_append,cr1b0,cr1b1,cr1b2,cr1b3,cr1b4,cr1b5,cr1b6,cr1b7,cr1b8,cr1b9,cr1b10,cr1b11,Bool.and_self]
end OzanSearch.Table

namespace OzanSearch.Table
open ReplayData
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr2b0 : r2b0.all (quickRow f d w l2 2188) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr2b1 : r2b1.all (quickRow f d w l2 2188) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr2b2 : r2b2.all (quickRow f d w l2 2188) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr2b3 : r2b3.all (quickRow f d w l2 2188) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr2b4 : r2b4.all (quickRow f d w l2 2188) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr2b5 : r2b5.all (quickRow f d w l2 2188) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr2b6 : r2b6.all (quickRow f d w l2 2188) = true := by decide +kernel
theorem checked2 : rows2.all (rowCheck f w l2 2188) = true := by
  apply quick_all (d:=d) (by decide +kernel)
  simp only [rows2,List.all_append,cr2b0,cr2b1,cr2b2,cr2b3,cr2b4,cr2b5,cr2b6,Bool.and_self]
end OzanSearch.Table

namespace OzanSearch.Table
open ReplayData
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr3b0 : r3b0.all (quickRow f d w l3 4376) = true := by decide +kernel
theorem checked3 : rows3.all (rowCheck f w l3 4376) = true := by
  apply quick_all (d:=d) (by decide +kernel)
  simp only [rows3,List.all_append,cr3b0,Bool.and_self]
end OzanSearch.Table

namespace OzanSearch.Table
open ReplayData
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr4b0 : r4b0.all (quickRow f d w l4 8752) = true := by decide +kernel
theorem checked4 : rows4.all (rowCheck f w l4 8752) = true := by
  apply quick_all (d:=d) (by decide +kernel)
  simp only [rows4,List.all_append,cr4b0,Bool.and_self]
end OzanSearch.Table

namespace OzanSearch.Table
open ReplayData
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr5b0 : r5b0.all (quickRow f d w l5 17504) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr5b1 : r5b1.all (quickRow f d w l5 17504) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr5b2 : r5b2.all (quickRow f d w l5 17504) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr5b3 : r5b3.all (quickRow f d w l5 17504) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr5b4 : r5b4.all (quickRow f d w l5 17504) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr5b5 : r5b5.all (quickRow f d w l5 17504) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr5b6 : r5b6.all (quickRow f d w l5 17504) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr5b7 : r5b7.all (quickRow f d w l5 17504) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr5b8 : r5b8.all (quickRow f d w l5 17504) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr5b9 : r5b9.all (quickRow f d w l5 17504) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr5b10 : r5b10.all (quickRow f d w l5 17504) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr5b11 : r5b11.all (quickRow f d w l5 17504) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr5b12 : r5b12.all (quickRow f d w l5 17504) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr5b13 : r5b13.all (quickRow f d w l5 17504) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr5b14 : r5b14.all (quickRow f d w l5 17504) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr5b15 : r5b15.all (quickRow f d w l5 17504) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr5b16 : r5b16.all (quickRow f d w l5 17504) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr5b17 : r5b17.all (quickRow f d w l5 17504) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr5b18 : r5b18.all (quickRow f d w l5 17504) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr5b19 : r5b19.all (quickRow f d w l5 17504) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr5b20 : r5b20.all (quickRow f d w l5 17504) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr5b21 : r5b21.all (quickRow f d w l5 17504) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr5b22 : r5b22.all (quickRow f d w l5 17504) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr5b23 : r5b23.all (quickRow f d w l5 17504) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr5b24 : r5b24.all (quickRow f d w l5 17504) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr5b25 : r5b25.all (quickRow f d w l5 17504) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr5b26 : r5b26.all (quickRow f d w l5 17504) = true := by decide +kernel
theorem checked5 : rows5.all (rowCheck f w l5 17504) = true := by
  apply quick_all (d:=d) (by decide +kernel)
  simp only [rows5,List.all_append,cr5b0,cr5b1,cr5b2,cr5b3,cr5b4,cr5b5,cr5b6,cr5b7,cr5b8,cr5b9,cr5b10,cr5b11,cr5b12,cr5b13,cr5b14,cr5b15,cr5b16,cr5b17,cr5b18,cr5b19,cr5b20,cr5b21,cr5b22,cr5b23,cr5b24,cr5b25,cr5b26,Bool.and_self]
end OzanSearch.Table

namespace OzanSearch.Table
open ReplayData
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr6b0 : r6b0.all (quickRow f d w l6 35008) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr6b1 : r6b1.all (quickRow f d w l6 35008) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr6b2 : r6b2.all (quickRow f d w l6 35008) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr6b3 : r6b3.all (quickRow f d w l6 35008) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr6b4 : r6b4.all (quickRow f d w l6 35008) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr6b5 : r6b5.all (quickRow f d w l6 35008) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr6b6 : r6b6.all (quickRow f d w l6 35008) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr6b7 : r6b7.all (quickRow f d w l6 35008) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr6b8 : r6b8.all (quickRow f d w l6 35008) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr6b9 : r6b9.all (quickRow f d w l6 35008) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr6b10 : r6b10.all (quickRow f d w l6 35008) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr6b11 : r6b11.all (quickRow f d w l6 35008) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr6b12 : r6b12.all (quickRow f d w l6 35008) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr6b13 : r6b13.all (quickRow f d w l6 35008) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr6b14 : r6b14.all (quickRow f d w l6 35008) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr6b15 : r6b15.all (quickRow f d w l6 35008) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr6b16 : r6b16.all (quickRow f d w l6 35008) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr6b17 : r6b17.all (quickRow f d w l6 35008) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr6b18 : r6b18.all (quickRow f d w l6 35008) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr6b19 : r6b19.all (quickRow f d w l6 35008) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr6b20 : r6b20.all (quickRow f d w l6 35008) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr6b21 : r6b21.all (quickRow f d w l6 35008) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr6b22 : r6b22.all (quickRow f d w l6 35008) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr6b23 : r6b23.all (quickRow f d w l6 35008) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr6b24 : r6b24.all (quickRow f d w l6 35008) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr6b25 : r6b25.all (quickRow f d w l6 35008) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr6b26 : r6b26.all (quickRow f d w l6 35008) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr6b27 : r6b27.all (quickRow f d w l6 35008) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr6b28 : r6b28.all (quickRow f d w l6 35008) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr6b29 : r6b29.all (quickRow f d w l6 35008) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr6b30 : r6b30.all (quickRow f d w l6 35008) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr6b31 : r6b31.all (quickRow f d w l6 35008) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr6b32 : r6b32.all (quickRow f d w l6 35008) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr6b33 : r6b33.all (quickRow f d w l6 35008) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr6b34 : r6b34.all (quickRow f d w l6 35008) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr6b35 : r6b35.all (quickRow f d w l6 35008) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr6b36 : r6b36.all (quickRow f d w l6 35008) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr6b37 : r6b37.all (quickRow f d w l6 35008) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr6b38 : r6b38.all (quickRow f d w l6 35008) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr6b39 : r6b39.all (quickRow f d w l6 35008) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr6b40 : r6b40.all (quickRow f d w l6 35008) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr6b41 : r6b41.all (quickRow f d w l6 35008) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr6b42 : r6b42.all (quickRow f d w l6 35008) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr6b43 : r6b43.all (quickRow f d w l6 35008) = true := by decide +kernel
theorem checked6 : rows6.all (rowCheck f w l6 35008) = true := by
  apply quick_all (d:=d) (by decide +kernel)
  simp only [rows6,List.all_append,cr6b0,cr6b1,cr6b2,cr6b3,cr6b4,cr6b5,cr6b6,cr6b7,cr6b8,cr6b9,cr6b10,cr6b11,cr6b12,cr6b13,cr6b14,cr6b15,cr6b16,cr6b17,cr6b18,cr6b19,cr6b20,cr6b21,cr6b22,cr6b23,cr6b24,cr6b25,cr6b26,cr6b27,cr6b28,cr6b29,cr6b30,cr6b31,cr6b32,cr6b33,cr6b34,cr6b35,cr6b36,cr6b37,cr6b38,cr6b39,cr6b40,cr6b41,cr6b42,cr6b43,Bool.and_self]
end OzanSearch.Table

namespace OzanSearch.Table
open ReplayData
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr7b0 : r7b0.all (quickRow f d w l7 70016) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr7b1 : r7b1.all (quickRow f d w l7 70016) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr7b2 : r7b2.all (quickRow f d w l7 70016) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr7b3 : r7b3.all (quickRow f d w l7 70016) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr7b4 : r7b4.all (quickRow f d w l7 70016) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr7b5 : r7b5.all (quickRow f d w l7 70016) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr7b6 : r7b6.all (quickRow f d w l7 70016) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr7b7 : r7b7.all (quickRow f d w l7 70016) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr7b8 : r7b8.all (quickRow f d w l7 70016) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr7b9 : r7b9.all (quickRow f d w l7 70016) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr7b10 : r7b10.all (quickRow f d w l7 70016) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr7b11 : r7b11.all (quickRow f d w l7 70016) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr7b12 : r7b12.all (quickRow f d w l7 70016) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr7b13 : r7b13.all (quickRow f d w l7 70016) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr7b14 : r7b14.all (quickRow f d w l7 70016) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr7b15 : r7b15.all (quickRow f d w l7 70016) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr7b16 : r7b16.all (quickRow f d w l7 70016) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr7b17 : r7b17.all (quickRow f d w l7 70016) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr7b18 : r7b18.all (quickRow f d w l7 70016) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr7b19 : r7b19.all (quickRow f d w l7 70016) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr7b20 : r7b20.all (quickRow f d w l7 70016) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr7b21 : r7b21.all (quickRow f d w l7 70016) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr7b22 : r7b22.all (quickRow f d w l7 70016) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr7b23 : r7b23.all (quickRow f d w l7 70016) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr7b24 : r7b24.all (quickRow f d w l7 70016) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr7b25 : r7b25.all (quickRow f d w l7 70016) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr7b26 : r7b26.all (quickRow f d w l7 70016) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr7b27 : r7b27.all (quickRow f d w l7 70016) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr7b28 : r7b28.all (quickRow f d w l7 70016) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr7b29 : r7b29.all (quickRow f d w l7 70016) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr7b30 : r7b30.all (quickRow f d w l7 70016) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr7b31 : r7b31.all (quickRow f d w l7 70016) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr7b32 : r7b32.all (quickRow f d w l7 70016) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr7b33 : r7b33.all (quickRow f d w l7 70016) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr7b34 : r7b34.all (quickRow f d w l7 70016) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr7b35 : r7b35.all (quickRow f d w l7 70016) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr7b36 : r7b36.all (quickRow f d w l7 70016) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr7b37 : r7b37.all (quickRow f d w l7 70016) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr7b38 : r7b38.all (quickRow f d w l7 70016) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr7b39 : r7b39.all (quickRow f d w l7 70016) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr7b40 : r7b40.all (quickRow f d w l7 70016) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr7b41 : r7b41.all (quickRow f d w l7 70016) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr7b42 : r7b42.all (quickRow f d w l7 70016) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr7b43 : r7b43.all (quickRow f d w l7 70016) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr7b44 : r7b44.all (quickRow f d w l7 70016) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr7b45 : r7b45.all (quickRow f d w l7 70016) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr7b46 : r7b46.all (quickRow f d w l7 70016) = true := by decide +kernel
theorem checked7 : rows7.all (rowCheck f w l7 70016) = true := by
  apply quick_all (d:=d) (by decide +kernel)
  simp only [rows7,List.all_append,cr7b0,cr7b1,cr7b2,cr7b3,cr7b4,cr7b5,cr7b6,cr7b7,cr7b8,cr7b9,cr7b10,cr7b11,cr7b12,cr7b13,cr7b14,cr7b15,cr7b16,cr7b17,cr7b18,cr7b19,cr7b20,cr7b21,cr7b22,cr7b23,cr7b24,cr7b25,cr7b26,cr7b27,cr7b28,cr7b29,cr7b30,cr7b31,cr7b32,cr7b33,cr7b34,cr7b35,cr7b36,cr7b37,cr7b38,cr7b39,cr7b40,cr7b41,cr7b42,cr7b43,cr7b44,cr7b45,cr7b46,Bool.and_self]
end OzanSearch.Table

namespace OzanSearch.Table
open ReplayData
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr8b0 : r8b0.all (quickRow f d w l8 140032) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr8b1 : r8b1.all (quickRow f d w l8 140032) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr8b2 : r8b2.all (quickRow f d w l8 140032) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr8b3 : r8b3.all (quickRow f d w l8 140032) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr8b4 : r8b4.all (quickRow f d w l8 140032) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr8b5 : r8b5.all (quickRow f d w l8 140032) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr8b6 : r8b6.all (quickRow f d w l8 140032) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr8b7 : r8b7.all (quickRow f d w l8 140032) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr8b8 : r8b8.all (quickRow f d w l8 140032) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr8b9 : r8b9.all (quickRow f d w l8 140032) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr8b10 : r8b10.all (quickRow f d w l8 140032) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr8b11 : r8b11.all (quickRow f d w l8 140032) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr8b12 : r8b12.all (quickRow f d w l8 140032) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr8b13 : r8b13.all (quickRow f d w l8 140032) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr8b14 : r8b14.all (quickRow f d w l8 140032) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr8b15 : r8b15.all (quickRow f d w l8 140032) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr8b16 : r8b16.all (quickRow f d w l8 140032) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr8b17 : r8b17.all (quickRow f d w l8 140032) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr8b18 : r8b18.all (quickRow f d w l8 140032) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr8b19 : r8b19.all (quickRow f d w l8 140032) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr8b20 : r8b20.all (quickRow f d w l8 140032) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr8b21 : r8b21.all (quickRow f d w l8 140032) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr8b22 : r8b22.all (quickRow f d w l8 140032) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr8b23 : r8b23.all (quickRow f d w l8 140032) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr8b24 : r8b24.all (quickRow f d w l8 140032) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr8b25 : r8b25.all (quickRow f d w l8 140032) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr8b26 : r8b26.all (quickRow f d w l8 140032) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr8b27 : r8b27.all (quickRow f d w l8 140032) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr8b28 : r8b28.all (quickRow f d w l8 140032) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr8b29 : r8b29.all (quickRow f d w l8 140032) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr8b30 : r8b30.all (quickRow f d w l8 140032) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr8b31 : r8b31.all (quickRow f d w l8 140032) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr8b32 : r8b32.all (quickRow f d w l8 140032) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr8b33 : r8b33.all (quickRow f d w l8 140032) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr8b34 : r8b34.all (quickRow f d w l8 140032) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr8b35 : r8b35.all (quickRow f d w l8 140032) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr8b36 : r8b36.all (quickRow f d w l8 140032) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr8b37 : r8b37.all (quickRow f d w l8 140032) = true := by decide +kernel
theorem checked8 : rows8.all (rowCheck f w l8 140032) = true := by
  apply quick_all (d:=d) (by decide +kernel)
  simp only [rows8,List.all_append,cr8b0,cr8b1,cr8b2,cr8b3,cr8b4,cr8b5,cr8b6,cr8b7,cr8b8,cr8b9,cr8b10,cr8b11,cr8b12,cr8b13,cr8b14,cr8b15,cr8b16,cr8b17,cr8b18,cr8b19,cr8b20,cr8b21,cr8b22,cr8b23,cr8b24,cr8b25,cr8b26,cr8b27,cr8b28,cr8b29,cr8b30,cr8b31,cr8b32,cr8b33,cr8b34,cr8b35,cr8b36,cr8b37,Bool.and_self]
end OzanSearch.Table

namespace OzanSearch.Table
open ReplayData
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr9b0 : r9b0.all (quickRow f d w l9 280064) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr9b1 : r9b1.all (quickRow f d w l9 280064) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr9b2 : r9b2.all (quickRow f d w l9 280064) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr9b3 : r9b3.all (quickRow f d w l9 280064) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr9b4 : r9b4.all (quickRow f d w l9 280064) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr9b5 : r9b5.all (quickRow f d w l9 280064) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr9b6 : r9b6.all (quickRow f d w l9 280064) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr9b7 : r9b7.all (quickRow f d w l9 280064) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr9b8 : r9b8.all (quickRow f d w l9 280064) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr9b9 : r9b9.all (quickRow f d w l9 280064) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr9b10 : r9b10.all (quickRow f d w l9 280064) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr9b11 : r9b11.all (quickRow f d w l9 280064) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr9b12 : r9b12.all (quickRow f d w l9 280064) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr9b13 : r9b13.all (quickRow f d w l9 280064) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr9b14 : r9b14.all (quickRow f d w l9 280064) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr9b15 : r9b15.all (quickRow f d w l9 280064) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr9b16 : r9b16.all (quickRow f d w l9 280064) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr9b17 : r9b17.all (quickRow f d w l9 280064) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr9b18 : r9b18.all (quickRow f d w l9 280064) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr9b19 : r9b19.all (quickRow f d w l9 280064) = true := by decide +kernel
theorem checked9 : rows9.all (rowCheck f w l9 280064) = true := by
  apply quick_all (d:=d) (by decide +kernel)
  simp only [rows9,List.all_append,cr9b0,cr9b1,cr9b2,cr9b3,cr9b4,cr9b5,cr9b6,cr9b7,cr9b8,cr9b9,cr9b10,cr9b11,cr9b12,cr9b13,cr9b14,cr9b15,cr9b16,cr9b17,cr9b18,cr9b19,Bool.and_self]
end OzanSearch.Table

namespace OzanSearch.Table
open ReplayData
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr10b0 : r10b0.all (quickRow f d w l10 560128) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr10b1 : r10b1.all (quickRow f d w l10 560128) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr10b2 : r10b2.all (quickRow f d w l10 560128) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr10b3 : r10b3.all (quickRow f d w l10 560128) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr10b4 : r10b4.all (quickRow f d w l10 560128) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr10b5 : r10b5.all (quickRow f d w l10 560128) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr10b6 : r10b6.all (quickRow f d w l10 560128) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr10b7 : r10b7.all (quickRow f d w l10 560128) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr10b8 : r10b8.all (quickRow f d w l10 560128) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr10b9 : r10b9.all (quickRow f d w l10 560128) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr10b10 : r10b10.all (quickRow f d w l10 560128) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr10b11 : r10b11.all (quickRow f d w l10 560128) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr10b12 : r10b12.all (quickRow f d w l10 560128) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr10b13 : r10b13.all (quickRow f d w l10 560128) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr10b14 : r10b14.all (quickRow f d w l10 560128) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr10b15 : r10b15.all (quickRow f d w l10 560128) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr10b16 : r10b16.all (quickRow f d w l10 560128) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr10b17 : r10b17.all (quickRow f d w l10 560128) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr10b18 : r10b18.all (quickRow f d w l10 560128) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr10b19 : r10b19.all (quickRow f d w l10 560128) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr10b20 : r10b20.all (quickRow f d w l10 560128) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr10b21 : r10b21.all (quickRow f d w l10 560128) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr10b22 : r10b22.all (quickRow f d w l10 560128) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr10b23 : r10b23.all (quickRow f d w l10 560128) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr10b24 : r10b24.all (quickRow f d w l10 560128) = true := by decide +kernel
theorem checked10 : rows10.all (rowCheck f w l10 560128) = true := by
  apply quick_all (d:=d) (by decide +kernel)
  simp only [rows10,List.all_append,cr10b0,cr10b1,cr10b2,cr10b3,cr10b4,cr10b5,cr10b6,cr10b7,cr10b8,cr10b9,cr10b10,cr10b11,cr10b12,cr10b13,cr10b14,cr10b15,cr10b16,cr10b17,cr10b18,cr10b19,cr10b20,cr10b21,cr10b22,cr10b23,cr10b24,Bool.and_self]
end OzanSearch.Table

namespace OzanSearch.Table
open ReplayData
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr11b0 : r11b0.all (quickRow f d w l11 1120256) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr11b1 : r11b1.all (quickRow f d w l11 1120256) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr11b2 : r11b2.all (quickRow f d w l11 1120256) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr11b3 : r11b3.all (quickRow f d w l11 1120256) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr11b4 : r11b4.all (quickRow f d w l11 1120256) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr11b5 : r11b5.all (quickRow f d w l11 1120256) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr11b6 : r11b6.all (quickRow f d w l11 1120256) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr11b7 : r11b7.all (quickRow f d w l11 1120256) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr11b8 : r11b8.all (quickRow f d w l11 1120256) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr11b9 : r11b9.all (quickRow f d w l11 1120256) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr11b10 : r11b10.all (quickRow f d w l11 1120256) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr11b11 : r11b11.all (quickRow f d w l11 1120256) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr11b12 : r11b12.all (quickRow f d w l11 1120256) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr11b13 : r11b13.all (quickRow f d w l11 1120256) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr11b14 : r11b14.all (quickRow f d w l11 1120256) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr11b15 : r11b15.all (quickRow f d w l11 1120256) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr11b16 : r11b16.all (quickRow f d w l11 1120256) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr11b17 : r11b17.all (quickRow f d w l11 1120256) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr11b18 : r11b18.all (quickRow f d w l11 1120256) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr11b19 : r11b19.all (quickRow f d w l11 1120256) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr11b20 : r11b20.all (quickRow f d w l11 1120256) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr11b21 : r11b21.all (quickRow f d w l11 1120256) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr11b22 : r11b22.all (quickRow f d w l11 1120256) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr11b23 : r11b23.all (quickRow f d w l11 1120256) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr11b24 : r11b24.all (quickRow f d w l11 1120256) = true := by decide +kernel
theorem checked11 : rows11.all (rowCheck f w l11 1120256) = true := by
  apply quick_all (d:=d) (by decide +kernel)
  simp only [rows11,List.all_append,cr11b0,cr11b1,cr11b2,cr11b3,cr11b4,cr11b5,cr11b6,cr11b7,cr11b8,cr11b9,cr11b10,cr11b11,cr11b12,cr11b13,cr11b14,cr11b15,cr11b16,cr11b17,cr11b18,cr11b19,cr11b20,cr11b21,cr11b22,cr11b23,cr11b24,Bool.and_self]
end OzanSearch.Table

namespace OzanSearch.Table
open ReplayData
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr12b0 : r12b0.all (quickRow f d w l12 2240512) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr12b1 : r12b1.all (quickRow f d w l12 2240512) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr12b2 : r12b2.all (quickRow f d w l12 2240512) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr12b3 : r12b3.all (quickRow f d w l12 2240512) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr12b4 : r12b4.all (quickRow f d w l12 2240512) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr12b5 : r12b5.all (quickRow f d w l12 2240512) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr12b6 : r12b6.all (quickRow f d w l12 2240512) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr12b7 : r12b7.all (quickRow f d w l12 2240512) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr12b8 : r12b8.all (quickRow f d w l12 2240512) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr12b9 : r12b9.all (quickRow f d w l12 2240512) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr12b10 : r12b10.all (quickRow f d w l12 2240512) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr12b11 : r12b11.all (quickRow f d w l12 2240512) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr12b12 : r12b12.all (quickRow f d w l12 2240512) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr12b13 : r12b13.all (quickRow f d w l12 2240512) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr12b14 : r12b14.all (quickRow f d w l12 2240512) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr12b15 : r12b15.all (quickRow f d w l12 2240512) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr12b16 : r12b16.all (quickRow f d w l12 2240512) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr12b17 : r12b17.all (quickRow f d w l12 2240512) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr12b18 : r12b18.all (quickRow f d w l12 2240512) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr12b19 : r12b19.all (quickRow f d w l12 2240512) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr12b20 : r12b20.all (quickRow f d w l12 2240512) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr12b21 : r12b21.all (quickRow f d w l12 2240512) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr12b22 : r12b22.all (quickRow f d w l12 2240512) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr12b23 : r12b23.all (quickRow f d w l12 2240512) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr12b24 : r12b24.all (quickRow f d w l12 2240512) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr12b25 : r12b25.all (quickRow f d w l12 2240512) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr12b26 : r12b26.all (quickRow f d w l12 2240512) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr12b27 : r12b27.all (quickRow f d w l12 2240512) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr12b28 : r12b28.all (quickRow f d w l12 2240512) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr12b29 : r12b29.all (quickRow f d w l12 2240512) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr12b30 : r12b30.all (quickRow f d w l12 2240512) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr12b31 : r12b31.all (quickRow f d w l12 2240512) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr12b32 : r12b32.all (quickRow f d w l12 2240512) = true := by decide +kernel
theorem checked12 : rows12.all (rowCheck f w l12 2240512) = true := by
  apply quick_all (d:=d) (by decide +kernel)
  simp only [rows12,List.all_append,cr12b0,cr12b1,cr12b2,cr12b3,cr12b4,cr12b5,cr12b6,cr12b7,cr12b8,cr12b9,cr12b10,cr12b11,cr12b12,cr12b13,cr12b14,cr12b15,cr12b16,cr12b17,cr12b18,cr12b19,cr12b20,cr12b21,cr12b22,cr12b23,cr12b24,cr12b25,cr12b26,cr12b27,cr12b28,cr12b29,cr12b30,cr12b31,cr12b32,Bool.and_self]
end OzanSearch.Table

namespace OzanSearch.Table
open ReplayData
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr13b0 : r13b0.all (quickRow f d w l13 4481024) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr13b1 : r13b1.all (quickRow f d w l13 4481024) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr13b2 : r13b2.all (quickRow f d w l13 4481024) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr13b3 : r13b3.all (quickRow f d w l13 4481024) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr13b4 : r13b4.all (quickRow f d w l13 4481024) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr13b5 : r13b5.all (quickRow f d w l13 4481024) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr13b6 : r13b6.all (quickRow f d w l13 4481024) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr13b7 : r13b7.all (quickRow f d w l13 4481024) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr13b8 : r13b8.all (quickRow f d w l13 4481024) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr13b9 : r13b9.all (quickRow f d w l13 4481024) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr13b10 : r13b10.all (quickRow f d w l13 4481024) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr13b11 : r13b11.all (quickRow f d w l13 4481024) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr13b12 : r13b12.all (quickRow f d w l13 4481024) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr13b13 : r13b13.all (quickRow f d w l13 4481024) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr13b14 : r13b14.all (quickRow f d w l13 4481024) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr13b15 : r13b15.all (quickRow f d w l13 4481024) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr13b16 : r13b16.all (quickRow f d w l13 4481024) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr13b17 : r13b17.all (quickRow f d w l13 4481024) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr13b18 : r13b18.all (quickRow f d w l13 4481024) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr13b19 : r13b19.all (quickRow f d w l13 4481024) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr13b20 : r13b20.all (quickRow f d w l13 4481024) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr13b21 : r13b21.all (quickRow f d w l13 4481024) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr13b22 : r13b22.all (quickRow f d w l13 4481024) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr13b23 : r13b23.all (quickRow f d w l13 4481024) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr13b24 : r13b24.all (quickRow f d w l13 4481024) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr13b25 : r13b25.all (quickRow f d w l13 4481024) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr13b26 : r13b26.all (quickRow f d w l13 4481024) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr13b27 : r13b27.all (quickRow f d w l13 4481024) = true := by decide +kernel
theorem checked13 : rows13.all (rowCheck f w l13 4481024) = true := by
  apply quick_all (d:=d) (by decide +kernel)
  simp only [rows13,List.all_append,cr13b0,cr13b1,cr13b2,cr13b3,cr13b4,cr13b5,cr13b6,cr13b7,cr13b8,cr13b9,cr13b10,cr13b11,cr13b12,cr13b13,cr13b14,cr13b15,cr13b16,cr13b17,cr13b18,cr13b19,cr13b20,cr13b21,cr13b22,cr13b23,cr13b24,cr13b25,cr13b26,cr13b27,Bool.and_self]
end OzanSearch.Table

namespace OzanSearch.Table
open ReplayData
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr14b0 : r14b0.all (quickRow f d w l14 8962048) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr14b1 : r14b1.all (quickRow f d w l14 8962048) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr14b2 : r14b2.all (quickRow f d w l14 8962048) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr14b3 : r14b3.all (quickRow f d w l14 8962048) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr14b4 : r14b4.all (quickRow f d w l14 8962048) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr14b5 : r14b5.all (quickRow f d w l14 8962048) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr14b6 : r14b6.all (quickRow f d w l14 8962048) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr14b7 : r14b7.all (quickRow f d w l14 8962048) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr14b8 : r14b8.all (quickRow f d w l14 8962048) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr14b9 : r14b9.all (quickRow f d w l14 8962048) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr14b10 : r14b10.all (quickRow f d w l14 8962048) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr14b11 : r14b11.all (quickRow f d w l14 8962048) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr14b12 : r14b12.all (quickRow f d w l14 8962048) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr14b13 : r14b13.all (quickRow f d w l14 8962048) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr14b14 : r14b14.all (quickRow f d w l14 8962048) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr14b15 : r14b15.all (quickRow f d w l14 8962048) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr14b16 : r14b16.all (quickRow f d w l14 8962048) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr14b17 : r14b17.all (quickRow f d w l14 8962048) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr14b18 : r14b18.all (quickRow f d w l14 8962048) = true := by decide +kernel
theorem checked14 : rows14.all (rowCheck f w l14 8962048) = true := by
  apply quick_all (d:=d) (by decide +kernel)
  simp only [rows14,List.all_append,cr14b0,cr14b1,cr14b2,cr14b3,cr14b4,cr14b5,cr14b6,cr14b7,cr14b8,cr14b9,cr14b10,cr14b11,cr14b12,cr14b13,cr14b14,cr14b15,cr14b16,cr14b17,cr14b18,Bool.and_self]
end OzanSearch.Table

namespace OzanSearch.Table
open ReplayData
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr15b0 : r15b0.all (quickRow f d w l15 17924096) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr15b1 : r15b1.all (quickRow f d w l15 17924096) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr15b2 : r15b2.all (quickRow f d w l15 17924096) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr15b3 : r15b3.all (quickRow f d w l15 17924096) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr15b4 : r15b4.all (quickRow f d w l15 17924096) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr15b5 : r15b5.all (quickRow f d w l15 17924096) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr15b6 : r15b6.all (quickRow f d w l15 17924096) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr15b7 : r15b7.all (quickRow f d w l15 17924096) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr15b8 : r15b8.all (quickRow f d w l15 17924096) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr15b9 : r15b9.all (quickRow f d w l15 17924096) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr15b10 : r15b10.all (quickRow f d w l15 17924096) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr15b11 : r15b11.all (quickRow f d w l15 17924096) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr15b12 : r15b12.all (quickRow f d w l15 17924096) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr15b13 : r15b13.all (quickRow f d w l15 17924096) = true := by decide +kernel
theorem checked15 : rows15.all (rowCheck f w l15 17924096) = true := by
  apply quick_all (d:=d) (by decide +kernel)
  simp only [rows15,List.all_append,cr15b0,cr15b1,cr15b2,cr15b3,cr15b4,cr15b5,cr15b6,cr15b7,cr15b8,cr15b9,cr15b10,cr15b11,cr15b12,cr15b13,Bool.and_self]
end OzanSearch.Table

namespace OzanSearch.Table
open ReplayData
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr16b0 : r16b0.all (quickRow f d w l16 35848192) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr16b1 : r16b1.all (quickRow f d w l16 35848192) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr16b2 : r16b2.all (quickRow f d w l16 35848192) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr16b3 : r16b3.all (quickRow f d w l16 35848192) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr16b4 : r16b4.all (quickRow f d w l16 35848192) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr16b5 : r16b5.all (quickRow f d w l16 35848192) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr16b6 : r16b6.all (quickRow f d w l16 35848192) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr16b7 : r16b7.all (quickRow f d w l16 35848192) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr16b8 : r16b8.all (quickRow f d w l16 35848192) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr16b9 : r16b9.all (quickRow f d w l16 35848192) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr16b10 : r16b10.all (quickRow f d w l16 35848192) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr16b11 : r16b11.all (quickRow f d w l16 35848192) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr16b12 : r16b12.all (quickRow f d w l16 35848192) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr16b13 : r16b13.all (quickRow f d w l16 35848192) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr16b14 : r16b14.all (quickRow f d w l16 35848192) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr16b15 : r16b15.all (quickRow f d w l16 35848192) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr16b16 : r16b16.all (quickRow f d w l16 35848192) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr16b17 : r16b17.all (quickRow f d w l16 35848192) = true := by decide +kernel
theorem checked16 : rows16.all (rowCheck f w l16 35848192) = true := by
  apply quick_all (d:=d) (by decide +kernel)
  simp only [rows16,List.all_append,cr16b0,cr16b1,cr16b2,cr16b3,cr16b4,cr16b5,cr16b6,cr16b7,cr16b8,cr16b9,cr16b10,cr16b11,cr16b12,cr16b13,cr16b14,cr16b15,cr16b16,cr16b17,Bool.and_self]
end OzanSearch.Table

namespace OzanSearch.Table
open ReplayData
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr17b0 : r17b0.all (quickRow f d w l17 71696384) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr17b1 : r17b1.all (quickRow f d w l17 71696384) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr17b2 : r17b2.all (quickRow f d w l17 71696384) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr17b3 : r17b3.all (quickRow f d w l17 71696384) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr17b4 : r17b4.all (quickRow f d w l17 71696384) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr17b5 : r17b5.all (quickRow f d w l17 71696384) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr17b6 : r17b6.all (quickRow f d w l17 71696384) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr17b7 : r17b7.all (quickRow f d w l17 71696384) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr17b8 : r17b8.all (quickRow f d w l17 71696384) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr17b9 : r17b9.all (quickRow f d w l17 71696384) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr17b10 : r17b10.all (quickRow f d w l17 71696384) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr17b11 : r17b11.all (quickRow f d w l17 71696384) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr17b12 : r17b12.all (quickRow f d w l17 71696384) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr17b13 : r17b13.all (quickRow f d w l17 71696384) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr17b14 : r17b14.all (quickRow f d w l17 71696384) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr17b15 : r17b15.all (quickRow f d w l17 71696384) = true := by decide +kernel
theorem checked17 : rows17.all (rowCheck f w l17 71696384) = true := by
  apply quick_all (d:=d) (by decide +kernel)
  simp only [rows17,List.all_append,cr17b0,cr17b1,cr17b2,cr17b3,cr17b4,cr17b5,cr17b6,cr17b7,cr17b8,cr17b9,cr17b10,cr17b11,cr17b12,cr17b13,cr17b14,cr17b15,Bool.and_self]
end OzanSearch.Table

namespace OzanSearch.Table
open ReplayData
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr18b0 : r18b0.all (quickRow f d w l18 143392768) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr18b1 : r18b1.all (quickRow f d w l18 143392768) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr18b2 : r18b2.all (quickRow f d w l18 143392768) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr18b3 : r18b3.all (quickRow f d w l18 143392768) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr18b4 : r18b4.all (quickRow f d w l18 143392768) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr18b5 : r18b5.all (quickRow f d w l18 143392768) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr18b6 : r18b6.all (quickRow f d w l18 143392768) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr18b7 : r18b7.all (quickRow f d w l18 143392768) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr18b8 : r18b8.all (quickRow f d w l18 143392768) = true := by decide +kernel
theorem checked18 : rows18.all (rowCheck f w l18 143392768) = true := by
  apply quick_all (d:=d) (by decide +kernel)
  simp only [rows18,List.all_append,cr18b0,cr18b1,cr18b2,cr18b3,cr18b4,cr18b5,cr18b6,cr18b7,cr18b8,Bool.and_self]
end OzanSearch.Table

namespace OzanSearch.Table
open ReplayData
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr19b0 : r19b0.all (quickRow f d w l19 286785536) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr19b1 : r19b1.all (quickRow f d w l19 286785536) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr19b2 : r19b2.all (quickRow f d w l19 286785536) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr19b3 : r19b3.all (quickRow f d w l19 286785536) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr19b4 : r19b4.all (quickRow f d w l19 286785536) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr19b5 : r19b5.all (quickRow f d w l19 286785536) = true := by decide +kernel
theorem checked19 : rows19.all (rowCheck f w l19 286785536) = true := by
  apply quick_all (d:=d) (by decide +kernel)
  simp only [rows19,List.all_append,cr19b0,cr19b1,cr19b2,cr19b3,cr19b4,cr19b5,Bool.and_self]
end OzanSearch.Table

namespace OzanSearch.Table
open ReplayData
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr20b0 : r20b0.all (quickRow f d w l20 573571072) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr20b1 : r20b1.all (quickRow f d w l20 573571072) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr20b2 : r20b2.all (quickRow f d w l20 573571072) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr20b3 : r20b3.all (quickRow f d w l20 573571072) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr20b4 : r20b4.all (quickRow f d w l20 573571072) = true := by decide +kernel
theorem checked20 : rows20.all (rowCheck f w l20 573571072) = true := by
  apply quick_all (d:=d) (by decide +kernel)
  simp only [rows20,List.all_append,cr20b0,cr20b1,cr20b2,cr20b3,cr20b4,Bool.and_self]
end OzanSearch.Table

namespace OzanSearch.Table
open ReplayData
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr21b0 : r21b0.all (quickRow f d w l21 1147142144) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr21b1 : r21b1.all (quickRow f d w l21 1147142144) = true := by decide +kernel
theorem checked21 : rows21.all (rowCheck f w l21 1147142144) = true := by
  apply quick_all (d:=d) (by decide +kernel)
  simp only [rows21,List.all_append,cr21b0,cr21b1,Bool.and_self]
end OzanSearch.Table

namespace OzanSearch.Table
open ReplayData
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr22b0 : r22b0.all (quickRow f d w l22 2294284288) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr22b1 : r22b1.all (quickRow f d w l22 2294284288) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr22b2 : r22b2.all (quickRow f d w l22 2294284288) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr22b3 : r22b3.all (quickRow f d w l22 2294284288) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr22b4 : r22b4.all (quickRow f d w l22 2294284288) = true := by decide +kernel
theorem checked22 : rows22.all (rowCheck f w l22 2294284288) = true := by
  apply quick_all (d:=d) (by decide +kernel)
  simp only [rows22,List.all_append,cr22b0,cr22b1,cr22b2,cr22b3,cr22b4,Bool.and_self]
end OzanSearch.Table

namespace OzanSearch.Table
open ReplayData
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr23b0 : r23b0.all (quickRow f d w l23 4588568576) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr23b1 : r23b1.all (quickRow f d w l23 4588568576) = true := by decide +kernel
theorem checked23 : rows23.all (rowCheck f w l23 4588568576) = true := by
  apply quick_all (d:=d) (by decide +kernel)
  simp only [rows23,List.all_append,cr23b0,cr23b1,Bool.and_self]
end OzanSearch.Table

namespace OzanSearch.Table
open ReplayData
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr24b0 : r24b0.all (quickRow f d w l24 9177137152) = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr24b1 : r24b1.all (quickRow f d w l24 9177137152) = true := by decide +kernel
theorem checked24 : rows24.all (rowCheck f w l24 9177137152) = true := by
  apply quick_all (d:=d) (by decide +kernel)
  simp only [rows24,List.all_append,cr24b0,cr24b1,Bool.and_self]
end OzanSearch.Table

namespace OzanSearch.Table
open ReplayData
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cr25b0 : r25b0.all (quickRow f d w l25 18354274304) = true := by decide +kernel
theorem checked25 : rows25.all (rowCheck f w l25 18354274304) = true := by
  apply quick_all (d:=d) (by decide +kernel)
  simp only [rows25,List.all_append,cr25b0,Bool.and_self]
end OzanSearch.Table

open OzanSearch.Table in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H2_R2_H1_R1.H1 :=
  finish checked0 checked1 checked2 checked3 checked4 checked5 checked6 checked7 checked8 checked9 checked10 checked11 checked12 checked13 checked14 checked15 checked16 checked17 checked18 checked19 checked20 checked21 checked22 checked23 checked24 checked25 start_bound
