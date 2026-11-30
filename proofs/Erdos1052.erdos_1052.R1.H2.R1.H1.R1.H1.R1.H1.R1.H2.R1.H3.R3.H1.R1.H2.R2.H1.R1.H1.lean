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

namespace OzanExceptional
open Finset
def donors (t : ℕ) := ((t+1).primeFactors.erase 2).erase 3
end OzanExceptional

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
def primePrefix (P : Finset ℕ) (B : ℕ) := P.filter (· ≤ B)
def pool (T : Finset ℕ) := (T.erase 547).filter (fun r => ∀ s ∈ T, ¬r∣s+1)
def window (P : Finset ℕ) (B : ℕ) := P.filter (fun t => B<t ∧ t≤2*B)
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
end OzanSearch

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
end OzanSearch

namespace OzanSearch
structure Entry where
  T : Finset ℕ
  us : List ℕ
  out : List (Finset ℕ)
def entryCheck (w : ℕ → ℕ) (L : List ℕ) (B : ℕ) (r : Entry) : Bool :=
  let U := r.us.toFinset
  let V := quickWindow B (fastSpare r.T) r.us w
  decide (pool r.T = U ∧ V ⊆ L.toFinset ∧ ∀ S∈successors L U V r.T B, S∈r.out)
end OzanSearch

namespace OzanSearch
def rejectedAt (B : ℕ) : List (Finset ℕ) → Prop
  | [] => True
  | T::Ts => ¬feasible B T ∧ rejectedAt B Ts
theorem rejected_mem {B : ℕ} {L : List (Finset ℕ)} {S : Finset ℕ}
    (h : rejectedAt B L) (hs : S∈L) : ¬feasible B S := by
  induction L with
  | nil => simp at hs
  | cons T L ih =>
    rcases List.mem_cons.mp hs with rfl|hm
    · exact h.1
    · exact ih h.2 hm
theorem directRow (B : ℕ) (w : ℕ → ℕ) (L : List ℕ) (hb : 8≤B) (hn : L.Nodup)
    (T : Finset ℕ) (us : List ℕ) (C : List (Finset ℕ)) (h : rejectedAt (2*B) C)
    (cert : entryCheck w L B ⟨T,us,C⟩ = true) : ¬feasible B T := by
  unfold entryCheck at cert
  rw [decide_eq_true_eq] at cert
  obtain ⟨he,hV,hd⟩ := cert
  let W := trialWindow B (fastSpare T) us.toFinset w
  have hw : W ⊆ quickWindow B (fastSpare T) us w := quick_covers (fun _ hx => hx) _ _ _
  apply backStep w hb
  intro S hS
  apply rejected_mem h
  apply hd S
  apply successors_mono L _ _ _ _ B hn hw
  rw [successors_eq _ _ _ _ _ hn (hw.trans hV)]
  unfold runStep at hS; dsimp only at hS; rw [he] at hS
  exact hS
end OzanSearch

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

namespace OzanSearch.Flat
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
def u0 : List ℕ := [127,103,73,67,61,47]
def u1 : List ℕ := [487,103,73,67,47]
def u2 : List ℕ := [103,73,67,61,47]
def u3 : List ℕ := [487,127,73,67,47,13]
def u4 : List ℕ := [127,73,67,61,47,13]
def u5 : List ℕ := [487,73,67,47,13]
def u6 : List ℕ := [73,67,61,47,13]
def u7 : List ℕ := [487,127,103,67,47,37]
def u8 : List ℕ := [127,103,67,61,47,37]
def u9 : List ℕ := [487,103,67,47,37]
def u10 : List ℕ := [103,67,61,47,37]
def u11 : List ℕ := [487,127,67,47,37,13]
def u12 : List ℕ := [127,67,61,47,37,13]
def u13 : List ℕ := [541,487,127,103,73,47]
def u14 : List ℕ := [487,271,127,103,73,47]
def u15 : List ℕ := [541,127,103,73,61,47]
def u16 : List ℕ := [271,127,103,73,61,47]
def u17 : List ℕ := [487,127,103,73,47,17]
def u18 : List ℕ := [127,103,73,61,47,17]
def u19 : List ℕ := [541,487,103,73,47]
def u20 : List ℕ := [487,271,103,73,47]
def u21 : List ℕ := [541,103,73,61,47]
def u22 : List ℕ := [271,103,73,61,47]
def u23 : List ℕ := [487,103,73,47,17]
def u24 : List ℕ := [103,73,61,47,17]
def u25 : List ℕ := [541,487,127,73,47,13]
def u26 : List ℕ := [487,271,127,73,47,13]
def u27 : List ℕ := [541,127,73,61,47,13]
def u28 : List ℕ := [271,127,73,61,47,13]
def u29 : List ℕ := [487,127,73,47,17,13]
def u30 : List ℕ := [127,73,61,47,17,13]
def u31 : List ℕ := [541,487,73,47,13]
def u32 : List ℕ := [487,271,73,47,13]
def u33 : List ℕ := [541,73,61,47,13]
def u34 : List ℕ := [271,73,61,47,13]
def u35 : List ℕ := [541,487,127,103,47,37]
def u36 : List ℕ := [487,271,127,103,47,37]
def u37 : List ℕ := [541,127,103,61,47,37]
def u38 : List ℕ := [271,127,103,61,47,37]
def u39 : List ℕ := [487,127,103,47,37,17]
def u40 : List ℕ := [127,103,61,47,37,17]
def u41 : List ℕ := [541,487,103,47,37]
def u42 : List ℕ := [541,487,127,47,37,13]
def u43 : List ℕ := [487,271,127,47,37,13]
def u44 : List ℕ := [127,103,73,67,47,31]
def u45 : List ℕ := [103,73,67,47,31]
def u46 : List ℕ := [127,73,67,47,31,13]
def u47 : List ℕ := [127,103,67,47,37,31]
def u48 : List ℕ := [541,127,103,73,47,31]
def u49 : List ℕ := [271,127,103,73,47,31]
def u50 : List ℕ := [127,103,73,47,31,17]
def u51 : List ℕ := [487,191,127,103,73,67]
def u52 : List ℕ := [191,127,103,73,67,61]
def u53 : List ℕ := [487,383,127,103,73,67]
def u54 : List ℕ := [383,127,103,73,67,61]
def u55 : List ℕ := [487,401,127,103,73]
def u56 : List ℕ := [401,127,103,73,61]
def u57 : List ℕ := [487,127,103,73,67]
def u58 : List ℕ := [127,103,73,67,61]
def u59 : List ℕ := [487,191,103,73,67]
def u60 : List ℕ := [191,103,73,67,61]
def u61 : List ℕ := [487,383,103,73,67]
def u62 : List ℕ := [383,103,73,67,61]
def u63 : List ℕ := [487,401,103,73]
def u64 : List ℕ := [487,103,73,67]
def u65 : List ℕ := [487,191,127,73,67,13]
def u66 : List ℕ := [191,127,73,67,61,13]
def u67 : List ℕ := [487,311,127,73,67]
def u68 : List ℕ := [311,127,73,67,61]
def u69 : List ℕ := [487,383,127,73,67,13]
def u70 : List ℕ := [383,127,73,67,61,13]
def u71 : List ℕ := [487,401,127,73,13]
def u72 : List ℕ := [401,127,73,61,13]
def u73 : List ℕ := [487,127,73,67,13]
def u74 : List ℕ := [127,73,67,61,13]
def u75 : List ℕ := [487,191,127,103,67,37]
def u76 : List ℕ := [191,127,103,67,61,37]
def u77 : List ℕ := [487,383,127,103,67,37]
def u78 : List ℕ := [383,127,103,67,61,37]
def u79 : List ℕ := [487,127,103,101,73]
def u80 : List ℕ := [127,103,101,73,61]
def u81 : List ℕ := [541,487,191,127,103,73]
def u82 : List ℕ := [487,271,191,127,103,73]
def u83 : List ℕ := [541,191,127,103,73,61]
def u84 : List ℕ := [271,191,127,103,73,61]
def u85 : List ℕ := [487,191,127,103,73,17]
def u86 : List ℕ := [191,127,103,73,61,17]
def u87 : List ℕ := [541,487,383,127,103,73]
def u88 : List ℕ := [487,383,271,127,103,73]
def u89 : List ℕ := [541,383,127,103,73,61]
def u90 : List ℕ := [383,271,127,103,73,61]
def u91 : List ℕ := [541,487,127,103,73]
def u92 : List ℕ := [487,271,127,103,73]
def u93 : List ℕ := [541,127,103,73,61]
def u94 : List ℕ := [271,127,103,73,61]
def u95 : List ℕ := [487,383,127,103,73,17]
def u96 : List ℕ := [191,127,103,73,67,31]
def u97 : List ℕ := [487,151,127,103,67,47]
def u98 : List ℕ := [751,487,103,73,67]
def u99 : List ℕ := [823,751,487,73,67]
def u100 : List ℕ := [823,487,73,67,47]
def u101 : List ℕ := [751,103,73,67,61]
def u102 : List ℕ := [823,751,73,67,61]
def u103 : List ℕ := [823,73,67,61,47]
def u104 : List ℕ := [751,487,127,73,67,13]
def u105 : List ℕ := [751,127,73,67,61,13]
def u106 : List ℕ := [751,487,127,103,67,37]
def u107 : List ℕ := [823,751,487,127,67,37]
def u108 : List ℕ := [823,487,127,67,47,37]
def u109 : List ℕ := [751,127,103,67,61,37]
def u110 : List ℕ := [823,751,127,67,61,37]
def u111 : List ℕ := [823,127,67,61,47,37]
def u112 : List ℕ := [751,541,487,127,103,73]
def u113 : List ℕ := [823,751,541,487,127,73]
def u114 : List ℕ := [823,541,487,127,73,47]
def u115 : List ℕ := [751,487,271,127,103,73]
def u116 : List ℕ := [823,751,487,271,127,73]
def u117 : List ℕ := [823,487,271,127,73,47]
def u118 : List ℕ := [751,541,127,103,73,61]
def u119 : List ℕ := [823,751,541,127,73,61]
def u120 : List ℕ := [823,541,127,73,61,47]
def u121 : List ℕ := [751,271,127,103,73,61]
def u122 : List ℕ := [823,751,271,127,73,61]
def u123 : List ℕ := [823,271,127,73,61,47]
def u124 : List ℕ := [751,487,127,103,73,17]
def u125 : List ℕ := [823,751,487,127,73,17]
def u126 : List ℕ := [1087,823,751,487,127,73]
def u127 : List ℕ := [1087,751,487,127,103,73]
def u128 : List ℕ := [823,487,127,73,47,17]
def u129 : List ℕ := [1087,823,487,127,73,47]
def u130 : List ℕ := [1087,487,127,103,73,47]
def u131 : List ℕ := [751,127,103,73,61,17]
def u132 : List ℕ := [823,751,127,73,61,17]
def u133 : List ℕ := [1087,823,751,127,73,61]
def u134 : List ℕ := [1087,751,127,103,73,61]
def u135 : List ℕ := [823,127,73,61,47,17]
def u136 : List ℕ := [1087,823,127,73,61,47]
def u137 : List ℕ := [1087,127,103,73,61,47]
def u138 : List ℕ := [751,541,487,103,73]
def u139 : List ℕ := [823,751,541,487,73]
def u140 : List ℕ := [823,541,487,73,47]
def u141 : List ℕ := [751,541,487,127,73,13]
def u142 : List ℕ := [751,127,103,73,67,31]
def u143 : List ℕ := [823,751,127,73,67,31]
def u144 : List ℕ := [991,823,751,127,73,67]
def u145 : List ℕ := [991,751,127,103,73,67]
def u146 : List ℕ := [823,127,73,67,47,31]
def u147 : List ℕ := [991,823,127,73,67,47]
def u148 : List ℕ := [991,127,103,73,67,47]
def u149 : List ℕ := [823,487,191,127,73,67]
def u150 : List ℕ := [823,191,127,73,67,61]
def u151 : List ℕ := [823,487,383,127,73,67]
def u152 : List ℕ := [1951,127,103,73,67,47]
def u153 : List ℕ := [2143,127,103,73,61,47]
def u154 : List ℕ := [2143,823,751,487,73]
def u155 : List ℕ := [2143,751,487,103,73]
def u156 : List ℕ := [2143,823,487,73,47]
def u157 : List ℕ := [2143,487,103,73,47]
def u158 : List ℕ := [1951,823,751,73,67]
def u159 : List ℕ := [2143,1951,823,751,73]
def u160 : List ℕ := [2143,823,751,73,61]
def u161 : List ℕ := [1951,751,103,73,67]
def u162 : List ℕ := [2143,1951,751,103,73]
def u163 : List ℕ := [2143,751,103,73,61]
def u164 : List ℕ := [1951,823,73,67,47]
def u165 : List ℕ := [2143,1951,823,73,47]
def u166 : List ℕ := [2143,823,73,61,47]
def u167 : List ℕ := [1663,751,487,127,73,67]
def u168 : List ℕ := [2143,1663,751,487,127,73]
def u169 : List ℕ := [1741,751,487,127,73]
def u170 : List ℕ := [2143,751,487,127,73,13]
def u171 : List ℕ := [1663,487,127,73,67,47]
def u172 : List ℕ := [2143,1663,487,127,73,47]
def u173 : List ℕ := [2143,487,127,73,47,13]
def u174 : List ℕ := [1951,1663,751,127,73,67]
def u175 : List ℕ := [2143,1951,1663,751,127,73]
def u176 : List ℕ := [2143,1663,751,127,73,61]
def u177 : List ℕ := [2143,1951,751,127,73,13]
def u178 : List ℕ := [1951,823,751,541,127,73]
def u179 : List ℕ := [8191,1951,127,103,73,67,47]
def u180 : List ℕ := [8191,2143,127,103,73,61,47]
def u181 : List ℕ := [8191,127,103,73,67,61,47]
def u182 : List ℕ := [9343,8191,1951,127,103,67,47]
def u183 : List ℕ := [13183,9343,8191,1951,127,67,47]
def u184 : List ℕ := [15607,13183,9343,8191,127,67,47]
def u185 : List ℕ := [16381,15607,13183,9343,127,67,47]
def u186 : List ℕ := [16381,13183,9343,1951,127,67,47]
def u187 : List ℕ := [15607,9343,8191,127,103,67,47]
def u188 : List ℕ := [16381,15607,9343,127,103,67,47]
def u189 : List ℕ := [16381,9343,1951,127,103,67,47]
def u190 : List ℕ := [9781,8191,1951,127,103,47]
def u191 : List ℕ := [13183,9781,8191,1951,127,47]
def u192 : List ℕ := [15607,13183,9781,8191,127,47]
def u193 : List ℕ := [16381,15607,13183,9781,127,47]
def u194 : List ℕ := [16381,13183,9781,1951,127,47]
def u195 : List ℕ := [15607,9781,8191,127,103,47]
def u196 : List ℕ := [16381,15607,9781,127,103,47]
def u197 : List ℕ := [16381,9781,1951,127,103,47]
def u198 : List ℕ := [13183,8191,1951,127,73,67,47]
def u199 : List ℕ := [13723,13183,8191,1951,127,67]
def u200 : List ℕ := [15607,13723,13183,8191,127,67]
def u201 : List ℕ := [16381,15607,13723,13183,127,67]
def u202 : List ℕ := [16381,13723,13183,1951,127,67]
def u203 : List ℕ := [15607,13183,8191,127,73,67,47]
def u204 : List ℕ := [16381,15607,13183,127,73,67,47]
def u205 : List ℕ := [16381,13183,1951,127,73,67,47]
def u206 : List ℕ := [13723,8191,1951,127,103,67]
def u207 : List ℕ := [15607,13723,8191,127,103,67]
def u208 : List ℕ := [16381,15607,13723,127,103,67]
def u209 : List ℕ := [16381,13723,1951,127,103,67]
def u210 : List ℕ := [15607,8191,127,103,73,67,47]
def u211 : List ℕ := [16381,15607,127,103,73,67,47]
def u212 : List ℕ := [16381,1951,127,103,73,67,47]
def u213 : List ℕ := [9343,1951,127,103,67,47]
def u214 : List ℕ := [13183,9343,1951,127,67,47]
def u215 : List ℕ := [15607,13183,9343,127,67,47]
def u216 : List ℕ := [15607,9343,127,103,67,47]
def u217 : List ℕ := [9781,1951,127,103,47]
def u218 : List ℕ := [13183,9781,1951,127,47]
def u219 : List ℕ := [15607,13183,9781,127,47]
def u220 : List ℕ := [15607,9781,127,103,47]
def u221 : List ℕ := [13183,1951,127,73,67,47]
def u222 : List ℕ := [13723,13183,1951,127,67]
def u223 : List ℕ := [15607,13723,13183,127,67]
def u224 : List ℕ := [15607,13183,127,73,67,47]
def u225 : List ℕ := [13723,1951,127,103,67]
def u226 : List ℕ := [15607,13723,127,103,67]
def u227 : List ℕ := [15607,127,103,73,67,47]
def u228 : List ℕ := [9343,8191,2143,127,103,61,47]
def u229 : List ℕ := [11467,9343,8191,2143,127,103]
def u230 : List ℕ := [13183,11467,9343,8191,2143,127]
def u231 : List ℕ := [16381,13183,11467,9343,2143,127]
def u232 : List ℕ := [16381,11467,9343,2143,127,103]
def u233 : List ℕ := [13183,9343,8191,2143,127,61,47]
def u234 : List ℕ := [15493,13183,9343,8191,2143,47]
def u235 : List ℕ := [16381,15493,13183,9343,2143,47]
def u236 : List ℕ := [16381,13183,9343,2143,127,61,47]
def u237 : List ℕ := [15493,9343,8191,2143,103,47]
def u238 : List ℕ := [16381,15493,9343,2143,103,47]
def u239 : List ℕ := [16381,9343,2143,127,103,61,47]
def u240 : List ℕ := [11467,8191,2143,127,103,73]
def u241 : List ℕ := [13183,11467,8191,2143,127,73]
def u242 : List ℕ := [16381,13183,11467,2143,127,73]
def u243 : List ℕ := [16381,11467,2143,127,103,73]
def u244 : List ℕ := [13183,8191,2143,127,73,61,47]
def u245 : List ℕ := [13723,13183,8191,2143,127,61]
def u246 : List ℕ := [15493,13723,13183,8191,2143]
def u247 : List ℕ := [16381,15493,13723,13183,2143]
def u248 : List ℕ := [16381,13723,13183,2143,127,61]
def u249 : List ℕ := [15493,13183,8191,2143,73,47]
def u250 : List ℕ := [16381,15493,13183,2143,73,47]
def u251 : List ℕ := [16381,13183,2143,127,73,61,47]
def u252 : List ℕ := [13723,8191,2143,127,103,61]
def u253 : List ℕ := [15493,13723,8191,2143,103]
def u254 : List ℕ := [16381,15493,13723,2143,103]
def u255 : List ℕ := [16381,13723,2143,127,103,61]
def u256 : List ℕ := [15493,8191,2143,103,73,47]
def u257 : List ℕ := [16381,15493,2143,103,73,47]
def u258 : List ℕ := [16381,2143,127,103,73,61,47]
def u259 : List ℕ := [9343,2143,127,103,61,47]
def u260 : List ℕ := [11467,9343,2143,127,103]
def u261 : List ℕ := [13183,11467,9343,2143,127]
def u262 : List ℕ := [13183,9343,2143,127,61,47]
def u263 : List ℕ := [15493,13183,9343,2143,47]
def u264 : List ℕ := [15493,9343,2143,103,47]
def u265 : List ℕ := [11467,2143,127,103,73]
def u266 : List ℕ := [13183,11467,2143,127,73]
def u267 : List ℕ := [13183,2143,127,73,61,47]
def u268 : List ℕ := [13723,13183,2143,127,61]
def u269 : List ℕ := [15493,13723,13183,2143]
def u270 : List ℕ := [15493,13183,2143,73,47]
def u271 : List ℕ := [13723,2143,127,103,61]
def u272 : List ℕ := [15493,13723,2143,103]
def u273 : List ℕ := [15493,2143,103,73,47]
def u274 : List ℕ := [9343,8191,127,103,67,61,47]
def u275 : List ℕ := [11467,9343,8191,127,103,67]
def u276 : List ℕ := [13183,11467,9343,8191,127,67]
def u277 : List ℕ := [16381,13183,11467,9343,127,67]
def u278 : List ℕ := [16381,11467,9343,127,103,67]
def u279 : List ℕ := [13183,9343,8191,127,67,61,47]
def u280 : List ℕ := [15493,13183,9343,8191,67,47]
def u281 : List ℕ := [16381,15493,13183,9343,67,47]
def u282 : List ℕ := [16381,13183,9343,127,67,61,47]
def u283 : List ℕ := [15493,9343,8191,103,67,47]
def u284 : List ℕ := [16381,15493,9343,103,67,47]
def u285 : List ℕ := [16381,9343,127,103,67,61,47]
def u286 : List ℕ := [9781,8191,127,103,61,47]
def u287 : List ℕ := [11467,9781,8191,127,103]
def u288 : List ℕ := [13183,11467,9781,8191,127]
def u289 : List ℕ := [16381,13183,11467,9781,127]
def u290 : List ℕ := [16381,11467,9781,127,103]
def u291 : List ℕ := [13183,9781,8191,127,61,47]
def u292 : List ℕ := [15493,13183,9781,8191,47]
def u293 : List ℕ := [16381,15493,13183,9781,47]
def u294 : List ℕ := [16381,13183,9781,127,61,47]
def u295 : List ℕ := [15493,9781,8191,103,47]
def u296 : List ℕ := [16381,15493,9781,103,47]
def u297 : List ℕ := [16381,9781,127,103,61,47]
def u298 : List ℕ := [11467,8191,127,103,73,67]
def u299 : List ℕ := [13183,11467,8191,127,73,67]
def u300 : List ℕ := [16381,13183,11467,127,73,67]
def u301 : List ℕ := [16381,11467,127,103,73,67]
def u302 : List ℕ := [13183,8191,127,73,67,61,47]
def u303 : List ℕ := [13723,13183,8191,127,67,61]
def u304 : List ℕ := [15493,13723,13183,8191,67]
def u305 : List ℕ := [16381,15493,13723,13183,67]
def u306 : List ℕ := [16381,13723,13183,127,67,61]
def u307 : List ℕ := [15493,13183,8191,73,67,47]
def u308 : List ℕ := [16381,15493,13183,73,67,47]
def u309 : List ℕ := [16381,13183,127,73,67,61,47]
def u310 : List ℕ := [13723,8191,127,103,67,61]
def u311 : List ℕ := [15493,13723,8191,103,67]
def u312 : List ℕ := [16381,15493,13723,103,67]
def u313 : List ℕ := [16381,13723,127,103,67,61]
def u314 : List ℕ := [15493,8191,103,73,67,47]
def u315 : List ℕ := [16381,15493,103,73,67,47]
def u316 : List ℕ := [16381,127,103,73,67,61,47]
def u317 : List ℕ := [9343,127,103,67,61,47]
def u318 : List ℕ := [11467,9343,127,103,67]
def u319 : List ℕ := [13183,11467,9343,127,67]
def u320 : List ℕ := [13183,9343,127,67,61,47]
def u321 : List ℕ := [15493,13183,9343,67,47]
def u322 : List ℕ := [15493,9343,103,67,47]
def u323 : List ℕ := [9781,127,103,61,47]
def u324 : List ℕ := [11467,9781,127,103]
def u325 : List ℕ := [13183,11467,9781,127]
def u326 : List ℕ := [13183,9781,127,61,47]
def u327 : List ℕ := [15493,13183,9781,47]
def u328 : List ℕ := [15493,9781,103,47]
def u329 : List ℕ := [11467,127,103,73,67]
def u330 : List ℕ := [13183,11467,127,73,67]
def u331 : List ℕ := [13183,127,73,67,61,47]
def u332 : List ℕ := [13723,13183,127,67,61]
def u333 : List ℕ := [15493,13723,13183,67]
def u334 : List ℕ := [15493,13183,73,67,47]
def u335 : List ℕ := [13723,127,103,67,61]
def u336 : List ℕ := [15493,103,73,67,47]
def u337 : List ℕ := [34303,15607,13183,9343,8191,127,47]
def u338 : List ℕ := [34303,16381,13183,9343,1951,127,47]
def u339 : List ℕ := [34303,13183,9343,8191,1951,127,47]
def u340 : List ℕ := [26161,16381,15607,9343,67,47]
def u341 : List ℕ := [34303,26161,16381,15607,9343,47]
def u342 : List ℕ := [34303,16381,15607,9343,127,103,47]
def u343 : List ℕ := [26161,15607,9343,8191,67,47]
def u344 : List ℕ := [34303,26161,15607,9343,8191,47]
def u345 : List ℕ := [34303,15607,9343,8191,127,103,47]
def u346 : List ℕ := [26161,16381,9343,1951,67,47]
def u347 : List ℕ := [34303,26161,16381,9343,1951,47]
def u348 : List ℕ := [34303,16381,9343,1951,127,103,47]
def u349 : List ℕ := [26161,9343,8191,1951,67,47]
def u350 : List ℕ := [34303,26161,9343,8191,1951,47]
def u351 : List ℕ := [34303,9343,8191,1951,127,103,47]
def u352 : List ℕ := [26161,16381,15607,9781,47]
def u353 : List ℕ := [26161,15607,9781,8191,47]
def u354 : List ℕ := [26161,16381,9781,1951,47]
def u355 : List ℕ := [26161,9781,8191,1951,47]
def u356 : List ℕ := [34303,16381,15607,13723,13183,127]
def u357 : List ℕ := [34303,15607,13723,13183,8191,127]
def u358 : List ℕ := [34303,16381,13723,13183,1951,127]
def u359 : List ℕ := [34303,13723,13183,8191,1951,127]
def u360 : List ℕ := [18541,16381,15607,13183,67,47]
def u361 : List ℕ := [34303,18541,16381,15607,13183,47]
def u362 : List ℕ := [34303,16381,15607,13183,127,73,47]
def u363 : List ℕ := [18541,15607,13183,8191,67,47]
def u364 : List ℕ := [34303,18541,15607,13183,8191,47]
def u365 : List ℕ := [34303,15607,13183,8191,127,73,47]
def u366 : List ℕ := [18541,16381,13183,1951,67,47]
def u367 : List ℕ := [34303,18541,16381,13183,1951,47]
def u368 : List ℕ := [34303,16381,13183,1951,127,73,47]
def u369 : List ℕ := [18541,13183,8191,1951,67,47]
def u370 : List ℕ := [34303,18541,13183,8191,1951,47]
def u371 : List ℕ := [34303,13183,8191,1951,127,73,47]
def u372 : List ℕ := [26161,16381,15607,13723,67]
def u373 : List ℕ := [34303,26161,16381,15607,13723]
def u374 : List ℕ := [34303,16381,15607,13723,127,103]
def u375 : List ℕ := [26161,15607,13723,8191,67]
def u376 : List ℕ := [34303,26161,15607,13723,8191]
def u377 : List ℕ := [34303,15607,13723,8191,127,103]
def u378 : List ℕ := [26161,16381,13723,1951,67]
def u379 : List ℕ := [34303,26161,16381,13723,1951]
def u380 : List ℕ := [34303,16381,13723,1951,127,103]
def u381 : List ℕ := [26161,13723,8191,1951,67]
def u382 : List ℕ := [34303,26161,13723,8191,1951]
def u383 : List ℕ := [34303,13723,8191,1951,127,103]
def u384 : List ℕ := [18541,16381,15607,103,67,47]
def u385 : List ℕ := [34303,18541,16381,15607,103,47]
def u386 : List ℕ := [26161,16381,15607,73,67,47]
def u387 : List ℕ := [34303,26161,16381,15607,73,47]
def u388 : List ℕ := [34303,16381,15607,127,103,73,47]
def u389 : List ℕ := [18541,15607,8191,103,67,47]
def u390 : List ℕ := [34303,18541,15607,8191,103,47]
def u391 : List ℕ := [26161,15607,8191,73,67,47]
def u392 : List ℕ := [34303,26161,15607,8191,73,47]
def u393 : List ℕ := [34303,15607,8191,127,103,73,47]
def u394 : List ℕ := [18541,16381,1951,103,67,47]
def u395 : List ℕ := [34303,18541,16381,1951,103,47]
def u396 : List ℕ := [26161,16381,1951,73,67,47]
def u397 : List ℕ := [34303,26161,16381,1951,73,47]
def u398 : List ℕ := [34303,16381,1951,127,103,73,47]
def u399 : List ℕ := [18541,8191,1951,103,67,47]
def u400 : List ℕ := [34303,18541,8191,1951,103,47]
def u401 : List ℕ := [26161,8191,1951,73,67,47]
def u402 : List ℕ := [34303,26161,8191,1951,73,47]
def u403 : List ℕ := [34303,8191,1951,127,103,73,47]
def u404 : List ℕ := [34303,15607,13183,9343,127,47]
def u405 : List ℕ := [34303,13183,9343,1951,127,47]
def u406 : List ℕ := [26161,15607,9343,67,47]
def u407 : List ℕ := [34303,26161,15607,9343,47]
def u408 : List ℕ := [34303,15607,9343,127,103,47]
def u409 : List ℕ := [26161,9343,1951,67,47]
def u410 : List ℕ := [34303,26161,9343,1951,47]
def u411 : List ℕ := [34303,9343,1951,127,103,47]
def u412 : List ℕ := [26161,15607,9781,47]
def u413 : List ℕ := [26161,9781,1951,47]
def u414 : List ℕ := [34303,15607,13723,13183,127]
def u415 : List ℕ := [34303,13723,13183,1951,127]
def u416 : List ℕ := [18541,15607,13183,67,47]
def u417 : List ℕ := [34303,18541,15607,13183,47]
def u418 : List ℕ := [34303,15607,13183,127,73,47]
def u419 : List ℕ := [18541,13183,1951,67,47]
def u420 : List ℕ := [34303,18541,13183,1951,47]
def u421 : List ℕ := [34303,13183,1951,127,73,47]
def u422 : List ℕ := [26161,15607,13723,67]
def u423 : List ℕ := [34303,26161,15607,13723]
def u424 : List ℕ := [34303,15607,13723,127,103]
def u425 : List ℕ := [26161,13723,1951,67]
def u426 : List ℕ := [34303,26161,13723,1951]
def u427 : List ℕ := [34303,13723,1951,127,103]
def u428 : List ℕ := [18541,15607,103,67,47]
def u429 : List ℕ := [34303,18541,15607,103,47]
def u430 : List ℕ := [26161,15607,73,67,47]
def u431 : List ℕ := [34303,26161,15607,73,47]
def u432 : List ℕ := [34303,15607,127,103,73,47]
def u433 : List ℕ := [18541,1951,103,67,47]
def u434 : List ℕ := [34303,18541,1951,103,47]
def u435 : List ℕ := [26161,1951,73,67,47]
def u436 : List ℕ := [34303,26161,1951,73,47]
def u437 : List ℕ := [34303,1951,127,103,73,47]
def u438 : List ℕ := [26161,16381,11467,9343,2143]
def u439 : List ℕ := [26161,11467,9343,8191,2143]
def u440 : List ℕ := [31231,16381,13183,9343,2143,127,47]
def u441 : List ℕ := [31231,13183,9343,8191,2143,127,47]
def u442 : List ℕ := [26161,16381,9343,2143,61,47]
def u443 : List ℕ := [31231,26161,16381,9343,2143,47]
def u444 : List ℕ := [31231,16381,9343,2143,127,103,47]
def u445 : List ℕ := [26161,9343,8191,2143,61,47]
def u446 : List ℕ := [31231,26161,9343,8191,2143,47]
def u447 : List ℕ := [31231,9343,8191,2143,127,103,47]
def u448 : List ℕ := [18541,16381,13183,11467,2143]
def u449 : List ℕ := [18541,13183,11467,8191,2143]
def u450 : List ℕ := [18541,16381,11467,2143,103]
def u451 : List ℕ := [26161,16381,11467,2143,73]
def u452 : List ℕ := [18541,11467,8191,2143,103]
def u453 : List ℕ := [26161,11467,8191,2143,73]
def u454 : List ℕ := [31231,16381,13723,13183,2143,127]
def u455 : List ℕ := [31231,13723,13183,8191,2143,127]
def u456 : List ℕ := [18541,16381,13183,2143,61,47]
def u457 : List ℕ := [31231,18541,16381,13183,2143,47]
def u458 : List ℕ := [31231,16381,13183,2143,127,73,47]
def u459 : List ℕ := [18541,13183,8191,2143,61,47]
def u460 : List ℕ := [31231,18541,13183,8191,2143,47]
def u461 : List ℕ := [31231,13183,8191,2143,127,73,47]
def u462 : List ℕ := [26161,16381,13723,2143,61]
def u463 : List ℕ := [31231,26161,16381,13723,2143]
def u464 : List ℕ := [31231,16381,13723,2143,127,103]
def u465 : List ℕ := [26161,13723,8191,2143,61]
def u466 : List ℕ := [31231,26161,13723,8191,2143]
def u467 : List ℕ := [31231,13723,8191,2143,127,103]
def u468 : List ℕ := [18541,16381,2143,103,61,47]
def u469 : List ℕ := [31231,18541,16381,2143,103,47]
def u470 : List ℕ := [26161,16381,2143,73,61,47]
def u471 : List ℕ := [31231,26161,16381,2143,73,47]
def u472 : List ℕ := [31231,16381,2143,127,103,73,47]
def u473 : List ℕ := [18541,8191,2143,103,61,47]
def u474 : List ℕ := [31231,18541,8191,2143,103,47]
def u475 : List ℕ := [26161,8191,2143,73,61,47]
def u476 : List ℕ := [31231,26161,8191,2143,73,47]
def u477 : List ℕ := [31231,8191,2143,127,103,73,47]
def u478 : List ℕ := [26161,11467,9343,2143]
def u479 : List ℕ := [31231,13183,9343,2143,127,47]
def u480 : List ℕ := [26161,9343,2143,61,47]
def u481 : List ℕ := [31231,26161,9343,2143,47]
def u482 : List ℕ := [31231,9343,2143,127,103,47]
def u483 : List ℕ := [18541,13183,11467,2143]
def u484 : List ℕ := [18541,11467,2143,103]
def u485 : List ℕ := [26161,11467,2143,73]
def u486 : List ℕ := [31231,13723,13183,2143,127]
def u487 : List ℕ := [18541,13183,2143,61,47]
def u488 : List ℕ := [31231,18541,13183,2143,47]
def u489 : List ℕ := [31231,13183,2143,127,73,47]
def u490 : List ℕ := [26161,13723,2143,61]
def u491 : List ℕ := [31231,26161,13723,2143]
def u492 : List ℕ := [31231,13723,2143,127,103]
def u493 : List ℕ := [18541,2143,103,61,47]
def u494 : List ℕ := [31231,18541,2143,103,47]
def u495 : List ℕ := [26161,2143,73,61,47]
def u496 : List ℕ := [31231,26161,2143,73,47]
def u497 : List ℕ := [31231,2143,127,103,73,47]
def u498 : List ℕ := [34303,16381,13183,11467,9343,127]
def u499 : List ℕ := [34303,16381,15493,13183,9343,47]
def u500 : List ℕ := [31231,16381,13183,9343,127,67,47]
def u501 : List ℕ := [34303,31231,16381,13183,9343,127,47]
def u502 : List ℕ := [34303,16381,13183,9343,127,61,47]
def u503 : List ℕ := [68071,16381,15607,13183,9343,47]
def u504 : List ℕ := [50383,15607,13183,9343,8191,127]
def u505 : List ℕ := [68071,15607,13183,9343,8191,47]
def u506 : List ℕ := [50383,16381,13183,9343,1951,127]
def u507 : List ℕ := [68071,16381,13183,9343,1951,47]
def u508 : List ℕ := [50383,13183,9343,8191,1951,127]
def u509 : List ℕ := [68071,13183,9343,8191,1951,47]
def u510 : List ℕ := [52321,34303,16381,15607,9343,47]
def u511 : List ℕ := [50383,26161,16381,15607,9343]
def u512 : List ℕ := [52321,50383,16381,15607,9343]
def u513 : List ℕ := [52321,16381,15607,9343,67,47]
def u514 : List ℕ := [50383,16381,15607,9343,127,103]
def u515 : List ℕ := [55207,16381,15607,9343,127,47]
def u516 : List ℕ := [68071,16381,15607,9343,103,47]
def u517 : List ℕ := [52321,34303,15607,9343,8191,47]
def u518 : List ℕ := [50383,26161,15607,9343,8191]
def u519 : List ℕ := [52321,50383,15607,9343,8191]
def u520 : List ℕ := [52321,15607,9343,8191,67,47]
def u521 : List ℕ := [50383,15607,9343,8191,127,103]
def u522 : List ℕ := [55207,15607,9343,8191,127,47]
def u523 : List ℕ := [68071,15607,9343,8191,103,47]
def u524 : List ℕ := [52321,34303,16381,9343,1951,47]
def u525 : List ℕ := [50383,26161,16381,9343,1951]
def u526 : List ℕ := [52321,50383,16381,9343,1951]
def u527 : List ℕ := [52321,16381,9343,1951,67,47]
def u528 : List ℕ := [50383,16381,9343,1951,127,103]
def u529 : List ℕ := [55207,16381,9343,1951,127,47]
def u530 : List ℕ := [68071,16381,9343,1951,103,47]
def u531 : List ℕ := [52321,34303,9343,8191,1951,47]
def u532 : List ℕ := [50383,26161,9343,8191,1951]
def u533 : List ℕ := [52321,50383,9343,8191,1951]
def u534 : List ℕ := [52321,9343,8191,1951,67,47]
def u535 : List ℕ := [50383,9343,8191,1951,127,103]
def u536 : List ℕ := [55207,9343,8191,1951,127,47]
def u537 : List ℕ := [68071,9343,8191,1951,103,47]
def u538 : List ℕ := [52321,16381,15607,9781,47]
def u539 : List ℕ := [52321,15607,9781,8191,47]
def u540 : List ℕ := [52321,16381,9781,1951,47]
def u541 : List ℕ := [52321,9781,8191,1951,47]
def u542 : List ℕ := [68071,16381,15607,13723,13183]
def u543 : List ℕ := [68071,15607,13723,13183,8191]
def u544 : List ℕ := [68071,16381,13723,13183,1951]
def u545 : List ℕ := [68071,13723,13183,8191,1951]
def u546 : List ℕ := [50383,18541,16381,15607,13183]
def u547 : List ℕ := [50383,16381,15607,13183,127,73]
def u548 : List ℕ := [68071,16381,15607,13183,73,47]
def u549 : List ℕ := [50383,18541,15607,13183,8191]
def u550 : List ℕ := [50383,15607,13183,8191,127,73]
def u551 : List ℕ := [68071,15607,13183,8191,73,47]
def u552 : List ℕ := [50383,18541,16381,13183,1951]
def u553 : List ℕ := [50383,16381,13183,1951,127,73]
def u554 : List ℕ := [68071,16381,13183,1951,73,47]
def u555 : List ℕ := [50383,18541,13183,8191,1951]
def u556 : List ℕ := [50383,13183,8191,1951,127,73]
def u557 : List ℕ := [68071,13183,8191,1951,73,47]
def u558 : List ℕ := [52321,34303,16381,15607,13723]
def u559 : List ℕ := [52321,16381,15607,13723,67]
def u560 : List ℕ := [55207,16381,15607,13723,127]
def u561 : List ℕ := [68071,16381,15607,13723,103]
def u562 : List ℕ := [52321,34303,15607,13723,8191]
def u563 : List ℕ := [52321,15607,13723,8191,67]
def u564 : List ℕ := [55207,15607,13723,8191,127]
def u565 : List ℕ := [68071,15607,13723,8191,103]
def u566 : List ℕ := [52321,34303,16381,13723,1951]
def u567 : List ℕ := [52321,16381,13723,1951,67]
def u568 : List ℕ := [55207,16381,13723,1951,127]
def u569 : List ℕ := [68071,16381,13723,1951,103]
def u570 : List ℕ := [52321,34303,13723,8191,1951]
def u571 : List ℕ := [52321,13723,8191,1951,67]
def u572 : List ℕ := [50383,18541,16381,15607,103]
def u573 : List ℕ := [55207,18541,16381,15607,47]
def u574 : List ℕ := [52321,34303,16381,15607,73,47]
def u575 : List ℕ := [50383,26161,16381,15607,73]
def u576 : List ℕ := [52321,50383,16381,15607,73]
def u577 : List ℕ := [52321,16381,15607,73,67,47]
def u578 : List ℕ := [50383,16381,15607,127,103,73]
def u579 : List ℕ := [55207,16381,15607,127,73,47]
def u580 : List ℕ := [68071,16381,15607,103,73,47]
def u581 : List ℕ := [50383,18541,15607,8191,103]
def u582 : List ℕ := [55207,18541,15607,8191,47]
def u583 : List ℕ := [52321,34303,15607,8191,73,47]
def u584 : List ℕ := [50383,26161,15607,8191,73]
def u585 : List ℕ := [52321,50383,15607,8191,73]
def u586 : List ℕ := [52321,15607,8191,73,67,47]
def u587 : List ℕ := [50383,15607,8191,127,103,73]
def u588 : List ℕ := [55207,15607,8191,127,73,47]
def u589 : List ℕ := [68071,15607,8191,103,73,47]
def u590 : List ℕ := [50383,18541,16381,1951,103]
def u591 : List ℕ := [55207,18541,16381,1951,47]
def u592 : List ℕ := [52321,34303,16381,1951,73,47]
def u593 : List ℕ := [50383,26161,16381,1951,73]
def u594 : List ℕ := [52321,50383,16381,1951,73]
def u595 : List ℕ := [52321,16381,1951,73,67,47]
def u596 : List ℕ := [50383,16381,1951,127,103,73]
def u597 : List ℕ := [55207,16381,1951,127,73,47]
def u598 : List ℕ := [68071,16381,1951,103,73,47]
def u599 : List ℕ := [52321,34303,8191,1951,73,47]
def u600 : List ℕ := [50383,15607,13183,9343,127]
def u601 : List ℕ := [68071,15607,13183,9343,47]
def u602 : List ℕ := [52321,34303,15607,9343,47]
def u603 : List ℕ := [52321,50383,15607,9343]
def u604 : List ℕ := [52321,15607,9343,67,47]
def u605 : List ℕ := [52321,16381,11467,9343,2143]
def u606 : List ℕ := [52321,11467,9343,8191,2143]
def u607 : List ℕ := [52321,31231,16381,9343,2143,47]
def u608 : List ℕ := [52321,16381,9343,2143,61,47]
def u609 : List ℕ := [50263,16381,9343,2143,127,47]
def u610 : List ℕ := [52321,31231,9343,8191,2143,47]
def u611 : List ℕ := [52321,9343,8191,2143,61,47]
def u612 : List ℕ := [50263,9343,8191,2143,127,47]
def u613 : List ℕ := [52321,16381,11467,2143,73]
def u614 : List ℕ := [52321,11467,8191,2143,73]
def u615 : List ℕ := [52321,31231,16381,13723,2143]
def u616 : List ℕ := [52321,16381,13723,2143,61]
def u617 : List ℕ := [50263,16381,13723,2143,127]
def u618 : List ℕ := [52321,31231,13723,8191,2143]
def u619 : List ℕ := [52321,31231,16381,2143,73,47]
def u620 : List ℕ := [52321,16381,2143,73,61,47]
def u621 : List ℕ := [131071,16381,15607,13183,9343,127,67,47]
def u622 : List ℕ := [131071,34303,15607,13183,9343,8191,127,47]
def u623 : List ℕ := [131071,50383,15607,13183,9343,8191,127]
def u624 : List ℕ := [131071,68071,15607,13183,9343,8191,47]
def u625 : List ℕ := [131071,15607,13183,9343,8191,127,67,47]
def u626 : List ℕ := [131071,34303,16381,13183,9343,1951,127,47]
def u627 : List ℕ := [131071,50383,16381,13183,9343,1951,127]
def u628 : List ℕ := [131071,68071,16381,13183,9343,1951,47]
def u629 : List ℕ := [131071,16381,13183,9343,1951,127,67,47]
def u630 : List ℕ := [131071,34303,13183,9343,8191,1951,127,47]
def u631 : List ℕ := [131071,50383,13183,9343,8191,1951,127]
def u632 : List ℕ := [131071,68071,13183,9343,8191,1951,47]
def u633 : List ℕ := [131071,13183,9343,8191,1951,127,67,47]
def u634 : List ℕ := [131071,52321,34303,16381,15607,9343,47]
def u635 : List ℕ := [131071,34303,26161,16381,15607,9343,47]
def u636 : List ℕ := [131071,52321,50383,16381,15607,9343]
def u637 : List ℕ := [131071,50383,26161,16381,15607,9343]
def u638 : List ℕ := [131071,52321,16381,15607,9343,67,47]
def u639 : List ℕ := [131071,26161,16381,15607,9343,67,47]
def u640 : List ℕ := [131071,34303,16381,15607,9343,127,103,47]
def u641 : List ℕ := [131071,50383,16381,15607,9343,127,103]
def u642 : List ℕ := [131071,55207,16381,15607,9343,127,47]
def u643 : List ℕ := [131071,68071,16381,15607,9343,103,47]
def u644 : List ℕ := [131071,16381,15607,9343,127,103,67,47]
def u645 : List ℕ := [131071,52321,34303,15607,9343,8191,47]
def u646 : List ℕ := [131071,34303,26161,15607,9343,8191,47]
def u647 : List ℕ := [131071,52321,50383,15607,9343,8191]
def u648 : List ℕ := [131071,50383,26161,15607,9343,8191]
def u649 : List ℕ := [131071,52321,15607,9343,8191,67,47]
def u650 : List ℕ := [131071,26161,15607,9343,8191,67,47]
def u651 : List ℕ := [131071,34303,15607,9343,8191,127,103,47]
def u652 : List ℕ := [131071,50383,15607,9343,8191,127,103]
def u653 : List ℕ := [131071,55207,15607,9343,8191,127,47]
def u654 : List ℕ := [131071,68071,15607,9343,8191,103,47]
def u655 : List ℕ := [131071,15607,9343,8191,127,103,67,47]
def u656 : List ℕ := [131071,52321,34303,16381,9343,1951,47]
def u657 : List ℕ := [131071,34303,26161,16381,9343,1951,47]
def u658 : List ℕ := [131071,52321,50383,16381,9343,1951]
def u659 : List ℕ := [131071,50383,26161,16381,9343,1951]
def u660 : List ℕ := [131071,52321,16381,9343,1951,67,47]
def u661 : List ℕ := [131071,26161,16381,9343,1951,67,47]
def u662 : List ℕ := [131071,34303,16381,9343,1951,127,103,47]
def u663 : List ℕ := [131071,50383,16381,9343,1951,127,103]
def u664 : List ℕ := [131071,55207,16381,9343,1951,127,47]
def u665 : List ℕ := [131071,68071,16381,9343,1951,103,47]
def u666 : List ℕ := [131071,16381,9343,1951,127,103,67,47]
def u667 : List ℕ := [131071,52321,34303,9343,8191,1951,47]
def u668 : List ℕ := [131071,16381,15607,13183,9781,127,47]
def u669 : List ℕ := [131071,15607,13183,9781,8191,127,47]
def u670 : List ℕ := [131071,16381,13183,9781,1951,127,47]
def u671 : List ℕ := [131071,13183,9781,8191,1951,127,47]
def u672 : List ℕ := [131071,52321,16381,15607,9781,47]
def u673 : List ℕ := [131071,26161,16381,15607,9781,47]
def u674 : List ℕ := [131071,16381,15607,9781,127,103,47]
def u675 : List ℕ := [131071,52321,15607,9781,8191,47]
def u676 : List ℕ := [131071,26161,15607,9781,8191,47]
def u677 : List ℕ := [131071,52321,16381,9781,1951,47]
def u678 : List ℕ := [131071,26161,16381,9781,1951,47]
def u679 : List ℕ := [131071,34303,16381,15607,13723,13183,127]
def u680 : List ℕ := [131071,68071,16381,15607,13723,13183]
def u681 : List ℕ := [131071,16381,15607,13723,13183,127,67]
def u682 : List ℕ := [131071,34303,15607,13723,13183,8191,127]
def u683 : List ℕ := [131071,68071,15607,13723,13183,8191]
def u684 : List ℕ := [131071,15607,13723,13183,8191,127,67]
def u685 : List ℕ := [131071,34303,16381,13723,13183,1951,127]
def u686 : List ℕ := [131071,68071,16381,13723,13183,1951]
def u687 : List ℕ := [131071,16381,13723,13183,1951,127,67]
def u688 : List ℕ := [131071,34303,13723,13183,8191,1951,127]
def u689 : List ℕ := [131071,34303,18541,16381,15607,13183,47]
def u690 : List ℕ := [131071,50383,18541,16381,15607,13183]
def u691 : List ℕ := [131071,18541,16381,15607,13183,67,47]
def u692 : List ℕ := [74167,34303,16381,15607,13183,47]
def u693 : List ℕ := [131071,74167,34303,16381,15607,13183,47]
def u694 : List ℕ := [131071,34303,16381,15607,13183,127,73,47]
def u695 : List ℕ := [74167,50383,16381,15607,13183]
def u696 : List ℕ := [131071,74167,50383,16381,15607,13183]
def u697 : List ℕ := [131071,50383,16381,15607,13183,127,73]
def u698 : List ℕ := [131071,68071,16381,15607,13183,73,47]
def u699 : List ℕ := [74167,16381,15607,13183,67,47]
def u700 : List ℕ := [131071,74167,16381,15607,13183,67,47]
def u701 : List ℕ := [131071,16381,15607,13183,127,73,67,47]
def u702 : List ℕ := [131071,34303,18541,15607,13183,8191,47]
def u703 : List ℕ := [131071,50383,18541,15607,13183,8191]
def u704 : List ℕ := [131071,18541,15607,13183,8191,67,47]
def u705 : List ℕ := [131071,74167,34303,15607,13183,8191,47]
def u706 : List ℕ := [131071,34303,15607,13183,8191,127,73,47]
def u707 : List ℕ := [131071,34303,18541,16381,13183,1951,47]
def u708 : List ℕ := [131071,50383,18541,16381,13183,1951]
def u709 : List ℕ := [131071,18541,16381,13183,1951,67,47]
def u710 : List ℕ := [131071,74167,34303,16381,13183,1951,47]
def u711 : List ℕ := [131071,34303,16381,13183,1951,127,73,47]
def u712 : List ℕ := [131071,52321,34303,16381,15607,13723]
def u713 : List ℕ := [131071,34303,26161,16381,15607,13723]
def u714 : List ℕ := [131071,52321,16381,15607,13723,67]
def u715 : List ℕ := [131071,26161,16381,15607,13723,67]
def u716 : List ℕ := [131071,34303,16381,15607,13723,127,103]
def u717 : List ℕ := [131071,55207,16381,15607,13723,127]
def u718 : List ℕ := [131071,68071,16381,15607,13723,103]
def u719 : List ℕ := [131071,16381,15607,13723,127,103,67]
def u720 : List ℕ := [131071,52321,34303,15607,13723,8191]
def u721 : List ℕ := [131071,34303,26161,15607,13723,8191]
def u722 : List ℕ := [131071,52321,15607,13723,8191,67]
def u723 : List ℕ := [131071,52321,34303,16381,13723,1951]
def u724 : List ℕ := [131071,34303,26161,16381,13723,1951]
def u725 : List ℕ := [131071,52321,16381,13723,1951,67]
def u726 : List ℕ := [131071,34303,18541,16381,15607,103,47]
def u727 : List ℕ := [131071,50383,18541,16381,15607,103]
def u728 : List ℕ := [131071,55207,18541,16381,15607,47]
def u729 : List ℕ := [131071,18541,16381,15607,103,67,47]
def u730 : List ℕ := [131071,52321,34303,16381,15607,73,47]
def u731 : List ℕ := [131071,34303,26161,16381,15607,73,47]
def u732 : List ℕ := [131071,52321,50383,16381,15607,73]
def u733 : List ℕ := [131071,52321,16381,15607,73,67,47]
def u734 : List ℕ := [131071,16381,13183,11467,9343,2143,127]
def u735 : List ℕ := [131071,13183,11467,9343,8191,2143,127]
def u736 : List ℕ := [131071,52321,16381,11467,9343,2143]
def u737 : List ℕ := [131071,26161,16381,11467,9343,2143]
def u738 : List ℕ := [131071,16381,11467,9343,2143,127,103]
def u739 : List ℕ := [131071,52321,11467,9343,8191,2143]
def u740 : List ℕ := [131071,16381,15493,13183,9343,2143,47]
def u741 : List ℕ := [131071,15493,13183,9343,8191,2143,47]
def u742 : List ℕ := [131071,31231,16381,13183,9343,2143,127,47]
def u743 : List ℕ := [131071,16381,13183,9343,2143,127,61,47]
def u744 : List ℕ := [131071,31231,13183,9343,8191,2143,127,47]
def u745 : List ℕ := [131071,16381,15493,9343,2143,103,47]
def u746 : List ℕ := [131071,52321,31231,16381,9343,2143,47]
def u747 : List ℕ := [131071,31231,26161,16381,9343,2143,47]
def u748 : List ℕ := [131071,52321,16381,9343,2143,61,47]
def u749 : List ℕ := [131071,18541,16381,13183,11467,2143]
def u750 : List ℕ := [131071,74167,16381,13183,11467,2143]
def u751 : List ℕ := [131071,16381,13183,11467,2143,127,73]
def u752 : List ℕ := [131071,16381,15493,13723,13183,2143]
def u753 : List ℕ := [131071,31231,16381,13723,13183,2143,127]
def u754 : List ℕ := [131071,31231,18541,16381,13183,2143,47]
def u755 : List ℕ := [272287,131071,16381,15607,13183,9343,47]
def u756 : List ℕ := [272287,16381,15607,13183,9343,47]
def u757 : List ℕ := [262111,131071,34303,15607,13183,9343,127,47]
def u758 : List ℕ := [274423,262111,131071,15607,13183,9343,127,47]
def u759 : List ℕ := [274423,131071,15607,13183,9343,8191,127,47]
def u760 : List ℕ := [262111,34303,15607,13183,9343,127,47]
def u761 : List ℕ := [274423,262111,15607,13183,9343,127,47]
def u762 : List ℕ := [274423,15607,13183,9343,8191,127,47]
def u763 : List ℕ := [262111,131071,50383,15607,13183,9343,127]
def u764 : List ℕ := [262111,50383,15607,13183,9343,127]
def u765 : List ℕ := [262111,131071,68071,15607,13183,9343,47]
def u766 : List ℕ := [262111,68071,15607,13183,9343,47]
def u767 : List ℕ := [262111,131071,15607,13183,9343,127,67,47]
def u768 : List ℕ := [272287,262111,131071,15607,13183,9343,47]
def u769 : List ℕ := [272287,131071,15607,13183,9343,8191,47]
def u770 : List ℕ := [249727,131071,34303,16381,13183,9343,127,47]
def u771 : List ℕ := [274423,249727,131071,16381,13183,9343,127,47]
def u772 : List ℕ := [274423,131071,16381,13183,9343,1951,127,47]
def u773 : List ℕ := [249727,34303,16381,13183,9343,127,47]
def u774 : List ℕ := [274423,249727,16381,13183,9343,127,47]
def u775 : List ℕ := [274423,16381,13183,9343,1951,127,47]
def u776 : List ℕ := [249727,131071,50383,16381,13183,9343,127]
def u777 : List ℕ := [249727,50383,16381,13183,9343,127]
def u778 : List ℕ := [249727,131071,68071,16381,13183,9343,47]
def u779 : List ℕ := [249727,68071,16381,13183,9343,47]
def u780 : List ℕ := [249727,131071,16381,13183,9343,127,67,47]
def u781 : List ℕ := [272287,249727,131071,16381,13183,9343,47]
def u782 : List ℕ := [261433,131071,16381,13183,9343,127,47]
def u783 : List ℕ := [272287,131071,16381,13183,9343,1951,47]
def u784 : List ℕ := [274423,52321,16381,15607,9343,47]
def u785 : List ℕ := [274423,131071,26161,16381,15607,9343,47]
def u786 : List ℕ := [274423,26161,16381,15607,9343,47]
def u787 : List ℕ := [210943,131071,34303,16381,15607,9343,127,47]
def u788 : List ℕ := [274423,210943,131071,16381,15607,9343,127,47]
def u789 : List ℕ := [274423,131071,16381,15607,9343,127,103,47]
def u790 : List ℕ := [210943,34303,16381,15607,9343,127,47]
def u791 : List ℕ := [274423,210943,16381,15607,9343,127,47]
def u792 : List ℕ := [274423,16381,15607,9343,127,103,47]
def u793 : List ℕ := [210943,131071,50383,16381,15607,9343,127]
def u794 : List ℕ := [210943,131071,68071,16381,15607,9343,47]
def u795 : List ℕ := [262111,131071,52321,34303,15607,9343,47]
def u796 : List ℕ := [274423,262111,131071,52321,15607,9343,47]
def u797 : List ℕ := [274423,131071,52321,15607,9343,8191,47]
def u798 : List ℕ := [274423,262111,52321,15607,9343,47]
def u799 : List ℕ := [249727,131071,52321,34303,16381,9343,47]
def u800 : List ℕ := [274423,249727,131071,52321,16381,9343,47]
def u801 : List ℕ := [274423,131071,52321,16381,9343,1951,47]
def u802 : List ℕ := [274423,249727,52321,16381,9343,47]
def u803 : List ℕ := [274423,131071,16381,15607,13723,13183,127]
def u804 : List ℕ := [274423,16381,15607,13723,13183,127]
def u805 : List ℕ := [272287,131071,16381,15607,13723,13183]
def u806 : List ℕ := [272287,16381,15607,13723,13183]
def u807 : List ℕ := [274423,262111,131071,15607,13723,13183,127]
def u808 : List ℕ := [274423,131071,18541,16381,15607,13183,47]
def u809 : List ℕ := [274423,18541,16381,15607,13183,47]
def u810 : List ℕ := [274423,149503,131071,16381,15607,13183,127,47]
def u811 : List ℕ := [274423,131071,52321,16381,15607,13723]
def u812 : List ℕ := [274423,52321,16381,15607,13723]
def u813 : List ℕ := [274423,131071,26161,16381,15607,13723]
def u814 : List ℕ := [499423,68071,16381,13183,9343,47]
def u815 : List ℕ := [524287,499423,68071,16381,13183,9343,47]
def u816 : List ℕ := [524287,68071,16381,15607,13183,9343,47]
def u817 : List ℕ := [499423,272287,131071,16381,13183,9343,47]
def u818 : List ℕ := [524287,499423,272287,131071,16381,13183,9343,47]
def u819 : List ℕ := [524287,272287,131071,16381,15607,13183,9343,47]
def u820 : List ℕ := [499423,131071,16381,13183,9343,127,67,47]
def u821 : List ℕ := [524287,499423,131071,16381,13183,9343,127,67,47]
def u822 : List ℕ := [524287,131071,16381,15607,13183,9343,127,67,47]
def u823 : List ℕ := [499423,272287,16381,13183,9343,47]
def u824 : List ℕ := [524287,499423,272287,16381,13183,9343,47]
def u825 : List ℕ := [524287,272287,16381,15607,13183,9343,47]
def u826 : List ℕ := [499423,16381,13183,9343,127,67,47]
def u827 : List ℕ := [524287,499423,16381,13183,9343,127,67,47]
def u828 : List ℕ := [524287,16381,15607,13183,9343,127,67,47]
def u829 : List ℕ := [499423,274423,262111,131071,13183,9343,127,47]
def u830 : List ℕ := [524221,499423,274423,131071,13183,9343,127,47]
def u831 : List ℕ := [524287,524221,499423,274423,131071,13183,9343,127,47]
def u832 : List ℕ := [524287,499423,274423,262111,131071,13183,9343,127,47]
def u833 : List ℕ := [524221,274423,131071,15607,13183,9343,127,47]
def u834 : List ℕ := [524287,524221,274423,131071,15607,13183,9343,127,47]
def u835 : List ℕ := [524287,274423,262111,131071,15607,13183,9343,127,47]
def u836 : List ℕ := [499423,262111,131071,34303,13183,9343,127,47]
def u837 : List ℕ := [524221,499423,131071,34303,13183,9343,127,47]
def u838 : List ℕ := [524287,524221,499423,131071,34303,13183,9343,127,47]
def u839 : List ℕ := [524287,499423,262111,131071,34303,13183,9343,127,47]
def u840 : List ℕ := [524221,131071,34303,15607,13183,9343,127,47]
def u841 : List ℕ := [524287,524221,131071,34303,15607,13183,9343,127,47]
def u842 : List ℕ := [524287,262111,131071,34303,15607,13183,9343,127,47]
def u843 : List ℕ := [499423,274423,131071,13183,9343,8191,127,47]
def u844 : List ℕ := [524287,499423,274423,131071,13183,9343,8191,127,47]
def u845 : List ℕ := [524287,274423,131071,15607,13183,9343,8191,127,47]
def u846 : List ℕ := [524287,499423,131071,34303,13183,9343,8191,127,47]
def u847 : List ℕ := [524287,131071,34303,15607,13183,9343,8191,127,47]
def u848 : List ℕ := [524287,524221,499423,274423,13183,9343,127,47]
def u849 : List ℕ := [524287,274423,249727,131071,16381,13183,9343,127,47]
def u850 : List ℕ := [524287,249727,131071,34303,16381,13183,9343,127,47]
def u851 : List ℕ := [524287,366787,274423,131071,16381,13183,9343,127]
def u852 : List ℕ := [524287,274423,131071,16381,13183,9343,1951,127,47]
def u853 : List ℕ := [499423,274423,52321,16381,9343,47]
def u854 : List ℕ := [524287,499423,274423,52321,16381,9343,47]
def u855 : List ℕ := [524287,274423,52321,16381,15607,9343,47]
def u856 : List ℕ := [499423,52321,34303,16381,9343,47]
def u857 : List ℕ := [524287,499423,52321,34303,16381,9343,47]
def u858 : List ℕ := [524287,52321,34303,16381,15607,9343,47]
def u859 : List ℕ := [499423,274423,131071,26161,16381,9343,47]
def u860 : List ℕ := [524287,499423,274423,131071,26161,16381,9343,47]
def u861 : List ℕ := [524287,274423,131071,26161,16381,15607,9343,47]
def u862 : List ℕ := [499423,131071,34303,26161,16381,9343,47]
def u863 : List ℕ := [524287,499423,131071,34303,26161,16381,9343,47]
def u864 : List ℕ := [524287,131071,34303,26161,16381,15607,9343,47]
def u865 : List ℕ := [499423,274423,26161,16381,9343,47]
def u866 : List ℕ := [524287,499423,274423,26161,16381,9343,47]
def u867 : List ℕ := [524287,274423,26161,16381,15607,9343,47]
def u868 : List ℕ := [499423,34303,26161,16381,9343,47]
def u869 : List ℕ := [524287,499423,34303,26161,16381,9343,47]
def u870 : List ℕ := [524287,34303,26161,16381,15607,9343,47]
def u871 : List ℕ := [403063,131071,52321,16381,15607,9343]
def u872 : List ℕ := [499423,403063,131071,52321,16381,9343]
def u873 : List ℕ := [524287,499423,403063,131071,52321,16381,9343]
def u874 : List ℕ := [524287,403063,131071,52321,16381,15607,9343]
def u875 : List ℕ := [499423,131071,52321,50383,16381,9343]
def u876 : List ℕ := [524287,499423,131071,52321,50383,16381,9343]
def u877 : List ℕ := [524287,131071,52321,50383,16381,15607,9343]
def u878 : List ℕ := [403063,52321,16381,15607,9343]
def u879 : List ℕ := [499423,403063,52321,16381,9343]
def u880 : List ℕ := [524287,499423,403063,52321,16381,9343]
def u881 : List ℕ := [524287,403063,52321,16381,15607,9343]
def u882 : List ℕ := [499423,52321,50383,16381,9343]
def u883 : List ℕ := [524287,499423,52321,50383,16381,9343]
def u884 : List ℕ := [524287,52321,50383,16381,15607,9343]
def u885 : List ℕ := [403063,131071,26161,16381,15607,9343]
def u886 : List ℕ := [499423,403063,131071,26161,16381,9343]
def u887 : List ℕ := [524287,499423,403063,131071,26161,16381,9343]
def u888 : List ℕ := [524287,403063,131071,26161,16381,15607,9343]
def u889 : List ℕ := [499423,131071,50383,26161,16381,9343]
def u890 : List ℕ := [524287,499423,131071,50383,26161,16381,9343]
def u891 : List ℕ := [524287,131071,50383,26161,16381,15607,9343]
def u892 : List ℕ := [524287,499423,403063,26161,16381,9343]
def u893 : List ℕ := [499423,131071,52321,16381,9343,67,47]
def u894 : List ℕ := [524287,499423,131071,52321,16381,9343,67,47]
def u895 : List ℕ := [524287,131071,52321,16381,15607,9343,67,47]
def u896 : List ℕ := [524287,499423,52321,16381,9343,67,47]
def u897 : List ℕ := [524287,52321,16381,15607,9343,67,47]
def u898 : List ℕ := [499423,131071,16381,13183,9781,127,47]
def u899 : List ℕ := [524287,499423,131071,16381,13183,9781,127,47]
def u900 : List ℕ := [524287,131071,16381,15607,13183,9781,127,47]
def u901 : List ℕ := [499423,16381,13183,9781,127,47]
def u902 : List ℕ := [524287,499423,16381,13183,9781,127,47]
def u903 : List ℕ := [524287,16381,15607,13183,9781,127,47]
def u904 : List ℕ := [524287,499423,131071,52321,16381,9781,47]
def u905 : List ℕ := [524287,131071,52321,16381,15607,9781,47]
def u906 : List ℕ := [499423,274423,131071,16381,13723,13183,127]
def u907 : List ℕ := [524287,499423,274423,131071,16381,13723,13183,127]
def u908 : List ℕ := [524287,274423,131071,16381,15607,13723,13183,127]
def u909 : List ℕ := [499423,131071,34303,16381,13723,13183,127]
def u910 : List ℕ := [524287,499423,131071,34303,16381,13723,13183,127]
def u911 : List ℕ := [524287,131071,34303,16381,15607,13723,13183,127]
def u912 : List ℕ := [499423,274423,16381,13723,13183,127]
def u913 : List ℕ := [524287,499423,274423,16381,13723,13183,127]
def u914 : List ℕ := [524287,274423,16381,15607,13723,13183,127]
def u915 : List ℕ := [499423,34303,16381,13723,13183,127]
def u916 : List ℕ := [524287,499423,34303,16381,13723,13183,127]
def u917 : List ℕ := [524287,34303,16381,15607,13723,13183,127]
def u918 : List ℕ := [499423,131071,68071,16381,13723,13183]
def u919 : List ℕ := [524287,499423,131071,68071,16381,13723,13183]
def u920 : List ℕ := [524287,131071,68071,16381,15607,13723,13183]
def u921 : List ℕ := [499423,274423,131071,18541,16381,13183,47]
def u922 : List ℕ := [524287,499423,274423,131071,18541,16381,13183,47]
def u923 : List ℕ := [524287,274423,131071,18541,16381,15607,13183,47]
def u924 : List ℕ := [499423,131071,34303,18541,16381,13183,47]
def u925 : List ℕ := [524287,499423,131071,34303,18541,16381,13183,47]
def u926 : List ℕ := [524287,131071,34303,18541,16381,15607,13183,47]
def u927 : List ℕ := [524287,499423,274423,18541,16381,13183,47]
def u928 : List ℕ := [499423,274423,131071,52321,16381,13723]
def u929 : List ℕ := [524287,499423,274423,131071,52321,16381,13723]
def u930 : List ℕ := [524287,274423,131071,52321,16381,15607,13723]
def u931 : List ℕ := [524287,499423,131071,52321,34303,16381,13723]
def u932 : List ℕ := [524287,131071,52321,34303,16381,15607,13723]
def u933 : List ℕ := [524287,131071,16381,13183,11467,9343,2143,127]
def u934 : List ℕ := [770047,499423,68071,16381,13183,9343]
def u935 : List ℕ := [770047,524287,68071,16381,15607,13183,9343]
def u936 : List ℕ := [1048573,770047,68071,16381,15607,13183,9343]
def u937 : List ℕ := [1048573,68071,16381,15607,13183,9343,47]
def u938 : List ℕ := [770047,68071,16381,15607,13183,9343]
def u939 : List ℕ := [770047,524287,499423,272287,131071,16381,13183,9343]
def u940 : List ℕ := [1048573,770047,499423,272287,131071,16381,13183,9343]
def u941 : List ℕ := [1048573,499423,272287,131071,16381,13183,9343,47]
def u942 : List ℕ := [770047,499423,272287,131071,16381,13183,9343]
def u943 : List ℕ := [770047,524287,272287,131071,16381,15607,13183,9343]
def u944 : List ℕ := [1048573,770047,272287,131071,16381,15607,13183,9343]
def u945 : List ℕ := [1048573,272287,131071,16381,15607,13183,9343,47]
def u946 : List ℕ := [770047,272287,131071,16381,15607,13183,9343]
def u947 : List ℕ := [770047,524287,499423,131071,16381,13183,9343,127,67]
def u948 : List ℕ := [1048573,770047,499423,131071,16381,13183,9343,127,67]
def u949 : List ℕ := [1048573,499423,131071,16381,13183,9343,127,67,47]
def u950 : List ℕ := [770047,499423,131071,16381,13183,9343,127,67]
def u951 : List ℕ := [770047,524287,131071,16381,15607,13183,9343,127,67]
def u952 : List ℕ := [1048573,770047,131071,16381,15607,13183,9343,127,67]
def u953 : List ℕ := [1048573,131071,16381,15607,13183,9343,127,67,47]
def u954 : List ℕ := [770047,131071,16381,15607,13183,9343,127,67]
def u955 : List ℕ := [770047,524287,499423,272287,16381,13183,9343]
def u956 : List ℕ := [1048573,770047,499423,272287,16381,13183,9343]
def u957 : List ℕ := [1048573,499423,272287,16381,13183,9343,47]
def u958 : List ℕ := [770047,499423,272287,16381,13183,9343]
def u959 : List ℕ := [770047,524287,272287,16381,15607,13183,9343]
def u960 : List ℕ := [1048573,770047,272287,16381,15607,13183,9343]
def u961 : List ℕ := [1048573,272287,16381,15607,13183,9343,47]
def u962 : List ℕ := [770047,272287,16381,15607,13183,9343]
def u963 : List ℕ := [770047,524287,499423,16381,13183,9343,127,67]
def u964 : List ℕ := [1048573,770047,499423,16381,13183,9343,127,67]
def u965 : List ℕ := [1048573,499423,16381,13183,9343,127,67,47]
def u966 : List ℕ := [770047,499423,16381,13183,9343,127,67]
def u967 : List ℕ := [770047,524287,16381,15607,13183,9343,127,67]
def u968 : List ℕ := [1048573,770047,16381,15607,13183,9343,127,67]
def u969 : List ℕ := [1048573,16381,15607,13183,9343,127,67,47]
def u970 : List ℕ := [770047,16381,15607,13183,9343,127,67]
def u971 : List ℕ := [1048573,499423,274423,52321,16381,9343,47]
def u972 : List ℕ := [770047,499423,274423,52321,16381,9343]
def u973 : List ℕ := [770047,524287,274423,52321,16381,15607,9343]
def u974 : List ℕ := [1048573,770047,274423,52321,16381,15607,9343]
def u975 : List ℕ := [1048573,274423,52321,16381,15607,9343,47]
def u976 : List ℕ := [770047,274423,52321,16381,15607,9343]
def u977 : List ℕ := [770047,524287,499423,52321,34303,16381,9343]
def u978 : List ℕ := [1048573,770047,499423,52321,34303,16381,9343]
def u979 : List ℕ := [1048573,499423,52321,34303,16381,9343,47]
def u980 : List ℕ := [770047,499423,52321,34303,16381,9343]
def u981 : List ℕ := [770047,524287,52321,34303,16381,15607,9343]
def u982 : List ℕ := [1048573,770047,52321,34303,16381,15607,9343]
def u983 : List ℕ := [1048573,52321,34303,16381,15607,9343,47]
def u984 : List ℕ := [770047,52321,34303,16381,15607,9343]
def u985 : List ℕ := [770047,524287,499423,274423,131071,26161,16381,9343]
def u986 : List ℕ := [1048573,770047,499423,274423,131071,26161,16381,9343]
def u987 : List ℕ := [1048573,499423,274423,131071,26161,16381,9343,47]
def u988 : List ℕ := [770047,499423,274423,131071,26161,16381,9343]
def u989 : List ℕ := [770047,524287,274423,131071,26161,16381,15607,9343]
def u990 : List ℕ := [1048573,770047,274423,131071,26161,16381,15607,9343]
def u991 : List ℕ := [1048573,274423,131071,26161,16381,15607,9343,47]
def u992 : List ℕ := [770047,274423,131071,26161,16381,15607,9343]
def u993 : List ℕ := [770047,524287,499423,131071,34303,26161,16381,9343]
def u994 : List ℕ := [1048573,770047,499423,131071,34303,26161,16381,9343]
def u995 : List ℕ := [1048573,499423,131071,34303,26161,16381,9343,47]
def u996 : List ℕ := [770047,499423,131071,34303,26161,16381,9343]
def u997 : List ℕ := [770047,524287,131071,34303,26161,16381,15607,9343]
def u998 : List ℕ := [1048573,770047,131071,34303,26161,16381,15607,9343]
def u999 : List ℕ := [1048573,131071,34303,26161,16381,15607,9343,47]
def u1000 : List ℕ := [1048573,770047,499423,274423,26161,16381,9343]
def u1001 : List ℕ := [1048573,499423,403063,131071,52321,16381,9343]
def u1002 : List ℕ := [1048573,403063,131071,52321,16381,15607,9343]
def u1003 : List ℕ := [1048573,499423,131071,52321,50383,16381,9343]
def u1004 : List ℕ := [1048573,131071,52321,50383,16381,15607,9343]
def u1005 : List ℕ := [1048573,499423,403063,52321,16381,9343]
def u1006 : List ℕ := [1048573,403063,52321,16381,15607,9343]
def u1007 : List ℕ := [1048573,499423,52321,50383,16381,9343]
def u1008 : List ℕ := [1048573,52321,50383,16381,15607,9343]
def u1009 : List ℕ := [770047,524287,499423,131071,16381,13183,9781,127]
def u1010 : List ℕ := [1048573,770047,499423,131071,16381,13183,9781,127]
def u1011 : List ℕ := [1048573,499423,131071,16381,13183,9781,127,47]
def u1012 : List ℕ := [770047,499423,131071,16381,13183,9781,127]
def u1013 : List ℕ := [770047,524287,131071,16381,15607,13183,9781,127]
def u1014 : List ℕ := [1048573,770047,131071,16381,15607,13183,9781,127]
def u1015 : List ℕ := [1048573,131071,16381,15607,13183,9781,127,47]
def u1016 : List ℕ := [770047,131071,16381,15607,13183,9781,127]
def u1017 : List ℕ := [1048573,770047,499423,16381,13183,9781,127]
def u1018 : List ℕ := [1048573,499423,274423,131071,16381,13723,13183,127]
def u1019 : List ℕ := [1048573,274423,131071,16381,15607,13723,13183,127]
def u1020 : List ℕ := [1048573,499423,131071,34303,16381,13723,13183,127]
def u1021 : List ℕ := [1048573,131071,34303,16381,15607,13723,13183,127]
def u1022 : List ℕ := [1048573,499423,274423,16381,13723,13183,127]
def u1023 : List ℕ := [1048573,274423,16381,15607,13723,13183,127]
def u1024 : List ℕ := [1756483,524287,499423,68071,16381,13183]
def u1025 : List ℕ := [2178271,524287,499423,16381,13183,9343,47]
def u1026 : List ℕ := [2178271,770047,499423,16381,13183,9343]
def u1027 : List ℕ := [1756483,499423,68071,16381,13183]
def u1028 : List ℕ := [2178271,1756483,499423,16381,13183]
def u1029 : List ℕ := [2178271,499423,16381,13183,9343,47]
def u1030 : List ℕ := [2178271,1048573,770047,16381,15607,13183,9343]
def u1031 : List ℕ := [2178271,770047,524287,16381,15607,13183,9343]
def u1032 : List ℕ := [1756483,1048573,68071,16381,15607,13183]
def u1033 : List ℕ := [2178271,1756483,1048573,16381,15607,13183]
def u1034 : List ℕ := [2178271,1048573,16381,15607,13183,9343,47]
def u1035 : List ℕ := [1756483,524287,68071,16381,15607,13183]
def u1036 : List ℕ := [2178271,1756483,524287,16381,15607,13183]
def u1037 : List ℕ := [2178271,524287,16381,15607,13183,9343,47]
def u1038 : List ℕ := [2178271,770047,16381,15607,13183,9343]
def u1039 : List ℕ := [1756483,68071,16381,15607,13183]
def u1040 : List ℕ := [2178271,1756483,16381,15607,13183]
def u1041 : List ℕ := [2178271,16381,15607,13183,9343,47]
def u1042 : List ℕ := [1756483,1048573,499423,272287,131071,16381,13183]
def u1043 : List ℕ := [1756483,524287,499423,272287,131071,16381,13183]
def u1044 : List ℕ := [1756483,499423,272287,131071,16381,13183]
def u1045 : List ℕ := [1756483,1048573,272287,131071,16381,15607,13183]
def u1046 : List ℕ := [1756483,524287,272287,131071,16381,15607,13183]
def u1047 : List ℕ := [1756483,272287,131071,16381,15607,13183]
def u1048 : List ℕ := [1251961,1048573,770047,499423,131071,16381,13183,127]
def u1049 : List ℕ := [1251961,770047,524287,499423,131071,16381,13183,127]
def u1050 : List ℕ := [1251961,1048573,499423,131071,16381,13183,127,47]
def u1051 : List ℕ := [1599691,1048573,499423,131071,16381,13183,9343]
def u1052 : List ℕ := [1756483,1048573,499423,131071,16381,13183,127,67]
def u1053 : List ℕ := [1251961,524287,499423,131071,16381,13183,127,47]
def u1054 : List ℕ := [1599691,524287,499423,131071,16381,13183,9343]
def u1055 : List ℕ := [1756483,524287,499423,131071,16381,13183,127,67]
def u1056 : List ℕ := [1251961,770047,499423,131071,16381,13183,127]
def u1057 : List ℕ := [1251961,499423,131071,16381,13183,127,47]
def u1058 : List ℕ := [1251961,1048573,770047,131071,16381,15607,13183,127]
def u1059 : List ℕ := [2091337,1048573,770047,131071,16381,13183,9343,127]
def u1060 : List ℕ := [1251961,770047,524287,131071,16381,15607,13183,127]
def u1061 : List ℕ := [2091337,770047,524287,131071,16381,13183,9343,127]
def u1062 : List ℕ := [1251961,1048573,131071,16381,15607,13183,127,47]
def u1063 : List ℕ := [1599691,1048573,131071,16381,15607,13183,9343]
def u1064 : List ℕ := [1756483,1048573,131071,16381,15607,13183,127,67]
def u1065 : List ℕ := [2091337,1756483,1048573,131071,16381,13183,127]
def u1066 : List ℕ := [2091337,1048573,131071,16381,13183,9343,127,47]
def u1067 : List ℕ := [1251961,524287,131071,16381,15607,13183,127,47]
def u1068 : List ℕ := [1756483,524287,131071,16381,15607,13183,127,67]
def u1069 : List ℕ := [2091337,1756483,524287,131071,16381,13183,127]
def u1070 : List ℕ := [2091337,524287,131071,16381,13183,9343,127,47]
def u1071 : List ℕ := [1674271,131071,34303,16381,15607,9343,47]
def u1072 : List ℕ := [1756483,131071,52321,34303,16381,15607]
def u1073 : List ℕ := [1674271,524287,499423,274423,16381,9343,47]
def u1074 : List ℕ := [2195383,1674271,524287,499423,16381,9343,47]
def u1075 : List ℕ := [1756483,524287,499423,274423,52321,16381]
def u1076 : List ℕ := [2195383,1756483,524287,499423,52321,16381]
def u1077 : List ℕ := [2195383,524287,499423,52321,16381,9343,47]
def u1078 : List ℕ := [1674271,770047,499423,274423,16381,9343]
def u1079 : List ℕ := [2195383,1674271,770047,499423,16381,9343]
def u1080 : List ℕ := [2195383,770047,499423,52321,16381,9343]
def u1081 : List ℕ := [1674271,499423,274423,16381,9343,47]
def u1082 : List ℕ := [1756483,1674271,499423,274423,16381]
def u1083 : List ℕ := [2195383,1756483,1674271,499423,16381]
def u1084 : List ℕ := [2195383,1674271,499423,16381,9343,47]
def u1085 : List ℕ := [1756483,499423,274423,52321,16381]
def u1086 : List ℕ := [2195383,1756483,499423,52321,16381]
def u1087 : List ℕ := [2195383,499423,52321,16381,9343,47]
def u1088 : List ℕ := [1674271,1048573,770047,274423,16381,15607,9343]
def u1089 : List ℕ := [2195383,1048573,770047,52321,16381,15607,9343]
def u1090 : List ℕ := [1674271,770047,524287,274423,16381,15607,9343]
def u1091 : List ℕ := [2195383,1674271,770047,524287,16381,15607,9343]
def u1092 : List ℕ := [2195383,770047,524287,52321,16381,15607,9343]
def u1093 : List ℕ := [1674271,1048573,274423,16381,15607,9343,47]
def u1094 : List ℕ := [1756483,1674271,1048573,274423,16381,15607]
def u1095 : List ℕ := [2195383,1756483,1674271,1048573,16381,15607]
def u1096 : List ℕ := [2195383,1674271,1048573,16381,15607,9343,47]
def u1097 : List ℕ := [1756483,1048573,274423,52321,16381,15607]
def u1098 : List ℕ := [2195383,1756483,1048573,52321,16381,15607]
def u1099 : List ℕ := [2195383,1048573,52321,16381,15607,9343,47]
def u1100 : List ℕ := [1674271,524287,274423,16381,15607,9343,47]
def u1101 : List ℕ := [1756483,1674271,524287,274423,16381,15607]
def u1102 : List ℕ := [2195383,1756483,1674271,524287,16381,15607]
def u1103 : List ℕ := [2195383,1674271,524287,16381,15607,9343,47]
def u1104 : List ℕ := [1756483,524287,274423,52321,16381,15607]
def u1105 : List ℕ := [2195383,1756483,524287,52321,16381,15607]
def u1106 : List ℕ := [2195383,524287,52321,16381,15607,9343,47]
def u1107 : List ℕ := [1674271,770047,274423,16381,15607,9343]
def u1108 : List ℕ := [2195383,1674271,770047,16381,15607,9343]
def u1109 : List ℕ := [2195383,770047,52321,16381,15607,9343]
def u1110 : List ℕ := [1674271,274423,16381,15607,9343,47]
def u1111 : List ℕ := [1756483,1674271,274423,16381,15607]
def u1112 : List ℕ := [2195383,1756483,1674271,16381,15607]
def u1113 : List ℕ := [2195383,1674271,16381,15607,9343,47]
def u1114 : List ℕ := [1756483,274423,52321,16381,15607]
def u1115 : List ℕ := [2195383,1756483,52321,16381,15607]
def u1116 : List ℕ := [2195383,52321,16381,15607,9343,47]
def u1117 : List ℕ := [1674271,1048573,770047,499423,34303,16381,9343]
def u1118 : List ℕ := [1674271,770047,524287,499423,34303,16381,9343]
def u1119 : List ℕ := [1674271,1048573,499423,34303,16381,9343,47]
def u1120 : List ℕ := [1756483,1674271,1048573,499423,34303,16381]
def u1121 : List ℕ := [1756483,1048573,499423,52321,34303,16381]
def u1122 : List ℕ := [1674271,524287,499423,34303,16381,9343,47]
def u1123 : List ℕ := [1756483,1674271,524287,499423,34303,16381]
def u1124 : List ℕ := [1756483,524287,499423,52321,34303,16381]
def u1125 : List ℕ := [1674271,770047,499423,34303,16381,9343]
def u1126 : List ℕ := [1674271,499423,34303,16381,9343,47]
def u1127 : List ℕ := [1756483,1674271,499423,34303,16381]
def u1128 : List ℕ := [1756483,499423,52321,34303,16381]
def u1129 : List ℕ := [1674271,1048573,770047,34303,16381,15607,9343]
def u1130 : List ℕ := [1674271,770047,524287,34303,16381,15607,9343]
def u1131 : List ℕ := [1674271,1048573,34303,16381,15607,9343,47]
def u1132 : List ℕ := [1756483,1674271,1048573,34303,16381,15607]
def u1133 : List ℕ := [1756483,1048573,52321,34303,16381,15607]
def u1134 : List ℕ := [1674271,524287,34303,16381,15607,9343,47]
def u1135 : List ℕ := [1756483,1674271,524287,34303,16381,15607]
def u1136 : List ℕ := [1756483,524287,52321,34303,16381,15607]
def u1137 : List ℕ := [1674271,770047,34303,16381,15607,9343]
def u1138 : List ℕ := [1674271,34303,16381,15607,9343,47]
def u1139 : List ℕ := [2195383,1048573,770047,499423,131071,26161,16381,9343]
def u1140 : List ℕ := [1674271,1048573,499423,403063,131071,16381,9343]
def u1141 : List ℕ := [1674271,524287,499423,403063,131071,16381,9343]
def u1142 : List ℕ := [1674271,499423,403063,131071,16381,9343]
def u1143 : List ℕ := [1674271,1048573,403063,131071,16381,15607,9343]
def u1144 : List ℕ := [1674271,524287,403063,131071,16381,15607,9343]
def u1145 : List ℕ := [1674271,403063,131071,16381,15607,9343]
def u1146 : List ℕ := [1674271,1048573,499423,131071,50383,16381,9343]
def u1147 : List ℕ := [1674271,524287,499423,131071,50383,16381,9343]
def u1148 : List ℕ := [1674271,499423,131071,50383,16381,9343]
def u1149 : List ℕ := [1674271,1048573,131071,50383,16381,15607,9343]
def u1150 : List ℕ := [1674271,524287,131071,50383,16381,15607,9343]
def u1151 : List ℕ := [2195383,1048573,499423,131071,16381,13723,13183,127]
def u1152 : List ℕ := [2195383,524287,499423,131071,16381,13723,13183,127]
def u1153 : List ℕ := [2195383,1048573,131071,16381,15607,13723,13183,127]
def u1154 : List ℕ := [2478403,524287,499423,68071,16381,9343]
def u1155 : List ℕ := [3079627,524287,499423,68071,13183,9343]
def u1156 : List ℕ := [2478403,2178271,499423,16381,9343]
def u1157 : List ℕ := [3079627,2178271,499423,13183,9343]
def u1158 : List ℕ := [2478403,499423,68071,16381,9343]
def u1159 : List ℕ := [3079627,499423,68071,13183,9343]
def u1160 : List ℕ := [2478403,2178271,1048573,16381,15607,9343]
def u1161 : List ℕ := [3079627,2178271,1048573,15607,13183,9343]
def u1162 : List ℕ := [2478403,1048573,68071,16381,15607,9343]
def u1163 : List ℕ := [3079627,1048573,68071,15607,13183,9343]
def u1164 : List ℕ := [2478403,2178271,524287,16381,15607,9343]
def u1165 : List ℕ := [3079627,2178271,524287,15607,13183,9343]
def u1166 : List ℕ := [2478403,524287,68071,16381,15607,9343]
def u1167 : List ℕ := [3079627,524287,68071,15607,13183,9343]
def u1168 : List ℕ := [4194271,1048573,770047,499423,272287,16381,13183,9343]
def u1169 : List ℕ := [4194271,770047,524287,499423,272287,16381,13183,9343]
def u1170 : List ℕ := [4194271,1756483,1048573,499423,272287,16381,13183]
def u1171 : List ℕ := [2478403,1048573,499423,272287,131071,16381,9343]
def u1172 : List ℕ := [4194271,2478403,1048573,499423,272287,16381,9343]
def u1173 : List ℕ := [3079627,1048573,499423,272287,131071,13183,9343]
def u1174 : List ℕ := [4194271,3079627,1048573,499423,272287,13183,9343]
def u1175 : List ℕ := [4194271,1048573,499423,272287,16381,13183,9343,47]
def u1176 : List ℕ := [4194271,1756483,524287,499423,272287,16381,13183]
def u1177 : List ℕ := [2478403,524287,499423,272287,131071,16381,9343]
def u1178 : List ℕ := [4194271,2478403,524287,499423,272287,16381,9343]
def u1179 : List ℕ := [3079627,524287,499423,272287,131071,13183,9343]
def u1180 : List ℕ := [4194271,3079627,524287,499423,272287,13183,9343]
def u1181 : List ℕ := [4194271,524287,499423,272287,16381,13183,9343,47]
def u1182 : List ℕ := [4194271,770047,499423,272287,16381,13183,9343]
def u1183 : List ℕ := [4194271,1048573,770047,272287,16381,15607,13183,9343]
def u1184 : List ℕ := [4194271,770047,524287,272287,16381,15607,13183,9343]
def u1185 : List ℕ := [4194271,1756483,1048573,272287,16381,15607,13183]
def u1186 : List ℕ := [4194271,1048573,272287,16381,15607,13183,9343,47]
def u1187 : List ℕ := [3348481,1251961,1048573,770047,499423,131071,16381]
def u1188 : List ℕ := [4194271,3348481,1251961,1048573,770047,499423,16381]
def u1189 : List ℕ := [4194271,1251961,1048573,770047,499423,16381,13183,127]
def u1190 : List ℕ := [4194271,1048573,770047,499423,16381,13183,9343,127,67]
def u1191 : List ℕ := [3079627,1674271,131071,34303,15607,9343]
def u1192 : List ℕ := [4194271,1674271,34303,16381,15607,9343,47]
def u1193 : List ℕ := [4194271,1756483,52321,34303,16381,15607]
def u1194 : List ℕ := [3079627,131071,52321,34303,15607,9343]
def u1195 : List ℕ := [4194271,3079627,52321,34303,15607,9343]
def u1196 : List ℕ := [4194271,52321,34303,16381,15607,9343,47]
def u1197 : List ℕ := [3079627,1674271,524287,499423,274423,9343]
def u1198 : List ℕ := [3079627,2195383,524287,499423,52321,9343]
def u1199 : List ℕ := [3079627,524287,499423,274423,52321,9343]
def u1200 : List ℕ := [3079627,2195383,1674271,499423,9343]
def u1201 : List ℕ := [3079627,1674271,499423,274423,9343]
def u1202 : List ℕ := [3079627,2195383,499423,52321,9343]
def u1203 : List ℕ := [3079627,499423,274423,52321,9343]
def u1204 : List ℕ := [3079627,2195383,1674271,1048573,15607,9343]
def u1205 : List ℕ := [3079627,1674271,1048573,274423,15607,9343]
def u1206 : List ℕ := [3079627,2195383,1048573,52321,15607,9343]
def u1207 : List ℕ := [3079627,1048573,274423,52321,15607,9343]
def u1208 : List ℕ := [3079627,2195383,1674271,524287,15607,9343]
def u1209 : List ℕ := [3079627,1674271,524287,274423,15607,9343]
def u1210 : List ℕ := [3079627,2195383,524287,52321,15607,9343]
def u1211 : List ℕ := [3079627,524287,274423,52321,15607,9343]
def u1212 : List ℕ := [3079627,1674271,1048573,499423,34303,9343]
def u1213 : List ℕ := [3079627,1048573,499423,52321,34303,9343]
def u1214 : List ℕ := [3079627,1674271,524287,499423,34303,9343]
def u1215 : List ℕ := [4194271,1674271,1048573,499423,403063,16381,9343]
def u1216 : List ℕ := [4194271,1048573,499423,403063,52321,16381,9343]
def u1217 : List ℕ := [4194271,1674271,524287,499423,403063,16381,9343]
def u1218 : List ℕ := [4194271,524287,499423,403063,52321,16381,9343]
def u1219 : List ℕ := [4194271,1674271,1048573,403063,16381,15607,9343]
def u1220 : List ℕ := [8713087,1756483,524287,499423,16381,13183]
def u1221 : List ℕ := [8713087,2478403,524287,499423,16381,9343]
def u1222 : List ℕ := [8713087,3079627,524287,499423,13183,9343]
def u1223 : List ℕ := [8713087,524287,499423,16381,13183,9343,47]
def u1224 : List ℕ := [8713087,770047,499423,16381,13183,9343]
def u1225 : List ℕ := [8713087,1048573,770047,16381,15607,13183,9343]
def u1226 : List ℕ := [8713087,770047,524287,16381,15607,13183,9343]
def u1227 : List ℕ := [8713087,1756483,1048573,16381,15607,13183]
def u1228 : List ℕ := [8713087,2478403,1048573,16381,15607,9343]
def u1229 : List ℕ := [8713087,3079627,1048573,15607,13183,9343]
def u1230 : List ℕ := [8713087,1048573,16381,15607,13183,9343,47]
def u1231 : List ℕ := [6697087,4194271,1756483,34303,16381,15607]
def u1232 : List ℕ := [6697087,1756483,131071,34303,16381,15607]
def u1233 : List ℕ := [6697087,4194271,3079627,34303,15607,9343]
def u1234 : List ℕ := [6697087,3079627,131071,34303,15607,9343]
def u1235 : List ℕ := [6697087,4194271,34303,16381,15607,9343,47]
def u1236 : List ℕ := [6697087,131071,34303,16381,15607,9343,47]
def u1237 : List ℕ := [6697087,1048573,499423,274423,16381,9343,47]
def u1238 : List ℕ := [6697087,1756483,524287,499423,274423,16381]
def u1239 : List ℕ := [6697087,3079627,2195383,524287,499423,9343]
def u1240 : List ℕ := [6697087,2195383,524287,499423,16381,9343,47]
def u1241 : List ℕ := [6697087,3079627,524287,499423,274423,9343]
def u1242 : List ℕ := [6697087,524287,499423,274423,16381,9343,47]
def u1243 : List ℕ := [6697087,2195383,770047,499423,16381,9343]
def u1244 : List ℕ := [6697087,770047,499423,274423,16381,9343]
def u1245 : List ℕ := [6697087,2195383,1048573,770047,16381,15607,9343]
def u1246 : List ℕ := [6697087,1048573,770047,274423,16381,15607,9343]
def u1247 : List ℕ := [6697087,2195383,770047,524287,16381,15607,9343]
def u1248 : List ℕ := [6697087,770047,524287,274423,16381,15607,9343]
def u1249 : List ℕ := [6697087,2195383,1756483,1048573,16381,15607]
def u1250 : List ℕ := [6697087,1756483,1048573,274423,16381,15607]
def u1251 : List ℕ := [6697087,3079627,2195383,1048573,15607,9343]
def u1252 : List ℕ := [6697087,2195383,1048573,16381,15607,9343,47]
def u1253 : List ℕ := [6697087,3079627,1048573,274423,15607,9343]
def u1254 : List ℕ := [6697087,1048573,274423,16381,15607,9343,47]
def u1255 : List ℕ := [6697087,2195383,1756483,524287,16381,15607]
def u1256 : List ℕ := [16777183,8713087,1756483,499423,16381,13183]
def u1257 : List ℕ := [16777183,1756483,499423,68071,16381,13183]
def u1258 : List ℕ := [16777183,2178271,499423,16381,13183,9343,47]
def u1259 : List ℕ := [16777183,8713087,2478403,499423,16381,9343]
def u1260 : List ℕ := [16777183,2478403,499423,68071,16381,9343]
def u1261 : List ℕ := [16777183,8713087,3079627,499423,13183,9343]
def u1262 : List ℕ := [16777183,3079627,499423,68071,13183,9343]
def u1263 : List ℕ := [16777183,8713087,499423,16381,13183,9343,47]
def u1264 : List ℕ := [12797347,524287,499423,16381,13183,9343]
def u1265 : List ℕ := [16777183,12797347,499423,16381,13183,9343]
def u1266 : List ℕ := [16777183,499423,68071,16381,13183,9343,47]
def u1267 : List ℕ := [16777183,2178271,770047,16381,15607,13183,9343]
def u1268 : List ℕ := [16777183,2195383,1674271,499423,16381,9343,47]
def u1269 : List ℕ := [16777183,3079627,1674271,499423,274423,9343]
def u1270 : List ℕ := [16777183,1674271,499423,274423,16381,9343,47]
def u1271 : List ℕ := [16777183,2195383,1756483,499423,52321,16381]
def u1272 : List ℕ := [16777183,6697087,1756483,499423,274423,16381]
def u1273 : List ℕ := [16777183,1756483,499423,274423,52321,16381]
def u1274 : List ℕ := [16777183,6697087,3079627,2195383,499423,9343]
def u1275 : List ℕ := [16777183,3079627,2195383,499423,52321,9343]
def u1276 : List ℕ := [16777183,6697087,2195383,499423,16381,9343,47]
def u1277 : List ℕ := [16777183,2195383,499423,52321,16381,9343,47]
def u1278 : List ℕ := [16777183,6697087,3079627,499423,274423,9343]
def u1279 : List ℕ := [16777183,3079627,499423,274423,52321,9343]
def u1280 : List ℕ := [16777183,6697087,499423,274423,16381,9343,47]
def u1281 : List ℕ := [16777183,499423,274423,52321,16381,9343,47]
def u1282 : List ℕ := [16777183,2195383,1674271,770047,16381,15607,9343]
def u1283 : List ℕ := [33548287,8713087,1756483,524287,499423,13183]
def u1284 : List ℕ := [33548287,16777183,1756483,499423,68071,13183]
def u1285 : List ℕ := [33548287,1756483,524287,499423,68071,13183]
def u1286 : List ℕ := [33548287,16777183,2178271,499423,13183,9343,47]
def u1287 : List ℕ := [33548287,2178271,524287,499423,13183,9343,47]
def u1288 : List ℕ := [33548287,16777183,8713087,2478403,499423,9343]
def u1289 : List ℕ := [33548287,8713087,2478403,524287,499423,9343]
def u1290 : List ℕ := [33548287,16777183,2478403,499423,68071,9343]
def u1291 : List ℕ := [33548287,2478403,524287,499423,68071,9343]
def u1292 : List ℕ := [33548287,16777183,8713087,499423,13183,9343,47]
def u1293 : List ℕ := [33548287,2178271,1048573,770047,15607,13183,9343]
def u1294 : List ℕ := [33548287,8713087,1048573,770047,15607,13183,9343]
def u1295 : List ℕ := [33548287,1048573,770047,68071,15607,13183,9343]
def u1296 : List ℕ := [33548287,4194271,1674271,34303,15607,9343,47]
def u1297 : List ℕ := [33554167,33548287,1674271,34303,15607,9343,47]
def u1298 : List ℕ := [33554167,1674271,34303,16381,15607,9343,47]
def u1299 : List ℕ := [33548287,1674271,131071,34303,15607,9343,47]
def u1300 : List ℕ := [33548287,6697087,4194271,1756483,34303,15607]
def u1301 : List ℕ := [33554167,33548287,6697087,1756483,34303,15607]
def u1302 : List ℕ := [33554167,6697087,1756483,34303,16381,15607]
def u1303 : List ℕ := [26788351,4194271,1756483,34303,16381,15607]
def u1304 : List ℕ := [33548287,26788351,4194271,1756483,34303,15607]
def u1305 : List ℕ := [33554167,33548287,26788351,1756483,34303,15607]
def u1306 : List ℕ := [33554167,26788351,1756483,34303,16381,15607]
def u1307 : List ℕ := [33548287,4194271,1756483,52321,34303,15607]
def u1308 : List ℕ := [33554167,33548287,1756483,52321,34303,15607]
def u1309 : List ℕ := [33554167,1756483,52321,34303,16381,15607]
def u1310 : List ℕ := [33548287,6697087,1756483,131071,34303,15607]
def u1311 : List ℕ := [26788351,1756483,131071,34303,16381,15607]
def u1312 : List ℕ := [33548287,26788351,1756483,131071,34303,15607]
def u1313 : List ℕ := [33548287,1756483,131071,52321,34303,15607]
def u1314 : List ℕ := [33554167,6697087,3079627,34303,15607,9343]
def u1315 : List ℕ := [26788351,4194271,3079627,34303,15607,9343]
def u1316 : List ℕ := [33554167,26788351,3079627,34303,15607,9343]
def u1317 : List ℕ := [33554167,3079627,52321,34303,15607,9343]
def u1318 : List ℕ := [33548287,6697087,1048573,499423,274423,9343,47]
def u1319 : List ℕ := [26788351,1048573,499423,274423,16381,9343,47]
def u1320 : List ℕ := [33548287,26788351,1048573,499423,274423,9343,47]
def u1321 : List ℕ := [33548287,1048573,499423,274423,52321,9343,47]
def u1322 : List ℕ := [33548287,16777183,2195383,1674271,499423,9343,47]
def u1323 : List ℕ := [33548287,2195383,1674271,524287,499423,9343,47]
def u1324 : List ℕ := [33548287,16777183,1674271,499423,274423,9343,47]
def u1325 : List ℕ := [33548287,1674271,524287,499423,274423,9343,47]
def u1326 : List ℕ := [26788351,16777183,2195383,1756483,499423,16381]
def u1327 : List ℕ := [33548287,26788351,16777183,2195383,1756483,499423]
def u1328 : List ℕ := [33548287,16777183,2195383,1756483,499423,52321]
def u1329 : List ℕ := [26788351,2195383,1756483,524287,499423,16381]
def u1330 : List ℕ := [33548287,26788351,2195383,1756483,524287,499423]
def u1331 : List ℕ := [33548287,2195383,1756483,524287,499423,52321]
def u1332 : List ℕ := [33548287,16777183,6697087,1756483,499423,274423]
def u1333 : List ℕ := [33548287,6697087,1756483,524287,499423,274423]
def u1334 : List ℕ := [26788351,16777183,1756483,499423,274423,16381]
def u1335 : List ℕ := [33548287,26788351,16777183,1756483,499423,274423]
def u1336 : List ℕ := [33548287,16777183,1756483,499423,274423,52321]
def u1337 : List ℕ := [26788351,16777183,3079627,2195383,499423,9343]
def u1338 : List ℕ := [26788351,3079627,2195383,524287,499423,9343]
def u1339 : List ℕ := [33548287,16777183,6697087,2195383,499423,9343,47]
def u1340 : List ℕ := [33548287,6697087,2195383,524287,499423,9343,47]
def u1341 : List ℕ := [33548287,1674271,1048573,770047,274423,15607,9343]
def u1342 : List ℕ := [33548287,6697087,2195383,1048573,770047,15607,9343]
def u1343 : List ℕ := [26788351,2195383,1048573,770047,16381,15607,9343]
def u1344 : List ℕ := [33548287,26788351,2195383,1048573,770047,15607,9343]
def u1345 : List ℕ := [33548287,2195383,1048573,770047,52321,15607,9343]
def u1346 : List ℕ := [63926143,33548287,8713087,1756483,524287,13183]
def u1347 : List ℕ := [63926143,8713087,1756483,524287,16381,13183]
def u1348 : List ℕ := [63926143,33548287,16777183,1756483,68071,13183]
def u1349 : List ℕ := [63926143,16777183,1756483,68071,16381,13183]
def u1350 : List ℕ := [63926143,33548287,1756483,524287,68071,13183]
def u1351 : List ℕ := [63926143,1756483,524287,68071,16381,13183]
def u1352 : List ℕ := [63926143,33548287,16777183,2178271,13183,9343,47]
def u1353 : List ℕ := [63926143,16777183,2178271,16381,13183,9343,47]
def u1354 : List ℕ := [63926143,33548287,2178271,524287,13183,9343,47]
def u1355 : List ℕ := [63926143,2178271,524287,16381,13183,9343,47]
def u1356 : List ℕ := [63926143,33548287,16777183,8713087,2478403,9343]
def u1357 : List ℕ := [63926143,16777183,8713087,2478403,16381,9343]
def u1358 : List ℕ := [63926143,33548287,8713087,2478403,524287,9343]
def u1359 : List ℕ := [63926143,8713087,2478403,524287,16381,9343]
def u1360 : List ℕ := [63926143,33548287,16777183,2478403,68071,9343]
def u1361 : List ℕ := [63926143,16777183,8713087,3079627,13183,9343]
def u1362 : List ℕ := [67108351,3079627,1674271,34303,15607,9343]
def u1363 : List ℕ := [63926143,33548287,6697087,1048573,274423,9343,47]
def u1364 : List ℕ := [63926143,6697087,1048573,274423,16381,9343,47]
def u1365 : List ℕ := [63926143,33548287,26788351,1048573,274423,9343,47]
def u1366 : List ℕ := [63926143,26788351,1048573,274423,16381,9343,47]
def u1367 : List ℕ := [63926143,33548287,1048573,274423,52321,9343,47]
def u1368 : List ℕ := [63926143,1048573,274423,52321,16381,9343,47]
def u1369 : List ℕ := [63926143,33548287,16777183,2195383,1674271,9343,47]
def u1370 : List ℕ := [63926143,16777183,2195383,1674271,16381,9343,47]
def u1371 : List ℕ := [63926143,33548287,2195383,1674271,524287,9343,47]
def u1372 : List ℕ := [63926143,2195383,1674271,524287,16381,9343,47]
def u1373 : List ℕ := [63926143,16777183,3079627,1674271,274423,9343]
def u1374 : List ℕ := [63926143,3079627,1674271,524287,274423,9343]
def u1375 : List ℕ := [63926143,26788351,16777183,2195383,1756483,16381]
def u1376 : List ℕ := [63926143,33548287,16777183,2195383,1756483,52321]
def u1377 : List ℕ := [63926143,16777183,2195383,1756483,52321,16381]
def u1378 : List ℕ := [63926143,33548287,26788351,2195383,1756483,524287]
def u1379 : List ℕ := [63926143,26788351,2195383,1756483,524287,16381]
def u1380 : List ℕ := [63926143,33548287,2195383,1756483,524287,52321]
def u1381 : List ℕ := [63926143,2195383,1756483,524287,52321,16381]
def u1382 : List ℕ := [63926143,16777183,6697087,3079627,2195383,9343]
def u1383 : List ℕ := [63926143,6697087,3079627,2195383,524287,9343]
def u1384 : List ℕ := [139409407,63926143,33548287,16777183,1756483,13183]
def u1385 : List ℕ := [139409407,33548287,16777183,1756483,499423,13183]
def u1386 : List ℕ := [139409407,63926143,16777183,1756483,16381,13183]
def u1387 : List ℕ := [139409407,16777183,1756483,499423,16381,13183]
def u1388 : List ℕ := [139409407,63926143,33548287,1756483,524287,13183]
def u1389 : List ℕ := [214306783,33554167,33548287,1756483,34303,15607]
def u1390 : List ℕ := [214306783,63926143,33548287,1048573,274423,9343,47]
def u1391 : List ℕ := [214306783,33548287,1048573,499423,274423,9343,47]
def u1392 : List ℕ := [197096191,63926143,6697087,1048573,274423,9343]
def u1393 : List ℕ := [214306783,197096191,63926143,1048573,274423,9343]
def u1394 : List ℕ := [214306783,63926143,1048573,274423,16381,9343,47]
def u1395 : List ℕ := [197096191,6697087,1048573,499423,274423,9343]
def u1396 : List ℕ := [214306783,197096191,1048573,499423,274423,9343]
def u1397 : List ℕ := [214306783,1048573,499423,274423,16381,9343,47]
def u1398 : List ℕ := [197096191,63926143,16777183,2195383,1674271,9343]
def u1399 : List ℕ := [197096191,16777183,2195383,1674271,499423,9343]
def u1400 : List ℕ := [306151423,33548287,2178271,1048573,770047,15607,13183]
def u1401 : List ℕ := [306151423,214306783,63926143,33548287,1048573,274423,47]
def u1402 : List ℕ := [306151423,63926143,33548287,6697087,1048573,274423,47]
def u1403 : List ℕ := [306151423,214306783,33548287,1048573,499423,274423,47]
def u1404 : List ℕ := [306151423,33548287,6697087,1048573,499423,274423,47]
def u1405 : List ℕ := [306151423,214306783,197096191,63926143,1048573,274423]
def u1406 : List ℕ := [306151423,214306783,63926143,1048573,274423,16381,47]
def u1407 : List ℕ := [306151423,33548287,16777183,2195383,1674271,499423,47]
def u1408 : List ℕ := [306151423,197096191,63926143,16777183,2195383,1674271]
def u1409 : List ℕ := [306151423,63926143,16777183,2195383,1674271,16381,47]
def u1410 : List ℕ := [2147483647,16777183,8713087,1756483,499423,16381,13183]
def u1411 : List ℕ := [2147477503,306151423,33548287,2178271,770047,15607,13183]
def u1412 : List ℕ := [2147483647,2147477503,306151423,33548287,2178271,770047,15607,13183]
def u1413 : List ℕ := [2147483647,306151423,33548287,2178271,1048573,770047,15607,13183]
def u1414 : List ℕ := [2147483647,2147477503,1166529607,33548287,2178271,770047,13183]
def u1415 : List ℕ := [2147483647,1166529607,33548287,2178271,1048573,770047,13183]
def u1416 : List ℕ := [2147483647,2147477503,33548287,2178271,770047,15607,13183,9343]
def u1417 : List ℕ := [2147483647,33548287,2178271,1048573,770047,15607,13183,9343]
def u1418 : List ℕ := [2147477503,306151423,214306783,63926143,33548287,274423,47]
def u1419 : List ℕ := [2147483647,2147477503,306151423,214306783,63926143,33548287,274423,47]
def u1420 : List ℕ := [2147483647,306151423,214306783,63926143,33548287,1048573,274423,47]
def u1421 : List ℕ := [2147477503,214306783,63926143,33548287,274423,9343,47]
def u1422 : List ℕ := [2147483647,2147477503,214306783,63926143,33548287,274423,9343,47]
def u1423 : List ℕ := [2147483647,214306783,63926143,33548287,1048573,274423,9343,47]
def u1424 : List ℕ := [2147477503,306151423,63926143,33548287,6697087,274423,47]
def u1425 : List ℕ := [2147483647,2147477503,306151423,63926143,33548287,6697087,274423,47]
def u1426 : List ℕ := [2147483647,306151423,63926143,33548287,6697087,1048573,274423,47]
def u1427 : List ℕ := [2147483647,63926143,33548287,16777183,2195383,1674271,9343,47]
def u1428 : List ℕ := [2147483647,33548287,26788351,16777183,2195383,1756483,499423]
def u1429 : List ℕ := [3154110403,2147483647,63926143,33548287,2195383,1674271,9343]
def u1430 : List ℕ := [3154110403,63926143,33548287,2195383,1674271,9343]
def u1431 : List ℕ := [8182546303,2147483647,2147477503,306151423,214306783,33548287,274423,47]
def u1432 : List ℕ := [8182546303,3154110403,2147483647,33548287,2195383,1674271,9343]
def u1433 : List ℕ := [8182546303,2147483647,33548287,16777183,2195383,1674271,9343,47]
def u1434 : List ℕ := [8182546303,3154110403,33548287,2195383,1674271,9343]
def u1435 : List ℕ := [8182546303,33548287,16777183,2195383,1674271,9343,47]
end OzanSearch.Flat

namespace OzanSearch.Flat
open ReplayData
abbrev Impossible25 (T : Finset ℕ) := ¬feasible 18354274304 T
theorem a25 {T : Finset ℕ} (us : List ℕ) (C : List (Finset ℕ)) (h : rejectedAt 36708548608 C) (c : entryCheck w l25 18354274304 ⟨T,us,C⟩ = true := by decide +kernel) : Impossible25 T := directRow _ _ _ (by decide) (by decide +kernel) _ _ _ h c
theorem b25x0 : Impossible25 t1427 := a25 u1427 [] trivial
theorem b25x1 : Impossible25 t1429 := a25 u1429 [] trivial
theorem b25x2 : Impossible25 t1432 := a25 u1432 [] trivial
theorem b25x3 : Impossible25 t1433 := a25 u1433 [] trivial
end OzanSearch.Flat

namespace OzanSearch.Flat
open ReplayData
abbrev Impossible24 (T : Finset ℕ) := ¬feasible 9177137152 T
theorem a24 {T : Finset ℕ} (us : List ℕ) (C : List (Finset ℕ)) (h : rejectedAt 18354274304 C) (c : entryCheck w l24 9177137152 ⟨T,us,C⟩ = true := by decide +kernel) : Impossible24 T := directRow _ _ _ (by decide) (by decide +kernel) _ _ _ h c
theorem b24x0 : Impossible24 t1419 := a24 u1419 [] trivial
theorem b24x1 : Impossible24 t1431 := a24 u1431 [] trivial
theorem b24x2 : Impossible24 t1369 := a24 u1369 [] trivial
theorem b24x3 : Impossible24 t1427 := a24 u1427 [t1427] ⟨b25x0,trivial⟩
theorem b24x4 : Impossible24 t1429 := a24 u1429 [t1429] ⟨b25x1,trivial⟩
theorem b24x5 : Impossible24 t1432 := a24 u1432 [t1432] ⟨b25x2,trivial⟩
theorem b24x6 : Impossible24 t1433 := a24 u1433 [t1433] ⟨b25x3,trivial⟩
theorem b24x7 : Impossible24 t1430 := a24 u1430 [] trivial
theorem b24x8 : Impossible24 t1434 := a24 u1434 [] trivial
theorem b24x9 : Impossible24 t1435 := a24 u1435 [] trivial
end OzanSearch.Flat

namespace OzanSearch.Flat
open ReplayData
abbrev Impossible23 (T : Finset ℕ) := ¬feasible 4588568576 T
theorem a23 {T : Finset ℕ} (us : List ℕ) (C : List (Finset ℕ)) (h : rejectedAt 9177137152 C) (c : entryCheck w l23 4588568576 ⟨T,us,C⟩ = true := by decide +kernel) : Impossible23 T := directRow _ _ _ (by decide) (by decide +kernel) _ _ _ h c
theorem b23x0 : Impossible23 t1401 := a23 u1401 [] trivial
theorem b23x1 : Impossible23 t1418 := a23 u1418 [] trivial
theorem b23x2 : Impossible23 t1419 := a23 u1419 [t1419,t1431] ⟨b24x0,b24x1,trivial⟩
theorem b23x3 : Impossible23 t1420 := a23 u1420 [] trivial
theorem b23x4 : Impossible23 t1369 := a23 u1369 [t1369,t1435] ⟨b24x2,b24x9,trivial⟩
theorem b23x5 : Impossible23 t1427 := a23 u1427 [t1427,t1433] ⟨b24x3,b24x6,trivial⟩
theorem b23x6 : Impossible23 t1429 := a23 u1429 [t1429,t1432] ⟨b24x4,b24x5,trivial⟩
theorem b23x7 : Impossible23 t1430 := a23 u1430 [t1430,t1434] ⟨b24x7,b24x8,trivial⟩
end OzanSearch.Flat

namespace OzanSearch.Flat
open ReplayData
abbrev Impossible22 (T : Finset ℕ) := ¬feasible 2294284288 T
theorem a22 {T : Finset ℕ} (us : List ℕ) (C : List (Finset ℕ)) (h : rejectedAt 4588568576 C) (c : entryCheck w l22 2294284288 ⟨T,us,C⟩ = true := by decide +kernel) : Impossible22 T := directRow _ _ _ (by decide) (by decide +kernel) _ _ _ h c
theorem b22x0 : Impossible22 t1256 := a22 u1256 [] trivial
theorem b22x1 : Impossible22 t1410 := a22 u1410 [] trivial
theorem b22x2 : Impossible22 t1400 := a22 u1400 [] trivial
theorem b22x3 : Impossible22 t1411 := a22 u1411 [] trivial
theorem b22x4 : Impossible22 t1412 := a22 u1412 [] trivial
theorem b22x5 : Impossible22 t1413 := a22 u1413 [] trivial
theorem b22x6 : Impossible22 t1414 := a22 u1414 [] trivial
theorem b22x7 : Impossible22 t1415 := a22 u1415 [] trivial
theorem b22x8 : Impossible22 t1416 := a22 u1416 [] trivial
theorem b22x9 : Impossible22 t1417 := a22 u1417 [] trivial
theorem b22x10 : Impossible22 t1390 := a22 u1390 [] trivial
theorem b22x11 : Impossible22 t1401 := a22 u1401 [t1401] ⟨b23x0,trivial⟩
theorem b22x12 : Impossible22 t1418 := a22 u1418 [t1418] ⟨b23x1,trivial⟩
theorem b22x13 : Impossible22 t1419 := a22 u1419 [t1419] ⟨b23x2,trivial⟩
theorem b22x14 : Impossible22 t1420 := a22 u1420 [t1420] ⟨b23x3,trivial⟩
theorem b22x15 : Impossible22 t1421 := a22 u1421 [] trivial
theorem b22x16 : Impossible22 t1422 := a22 u1422 [] trivial
theorem b22x17 : Impossible22 t1423 := a22 u1423 [] trivial
theorem b22x18 : Impossible22 t1402 := a22 u1402 [] trivial
theorem b22x19 : Impossible22 t1424 := a22 u1424 [] trivial
theorem b22x20 : Impossible22 t1425 := a22 u1425 [] trivial
theorem b22x21 : Impossible22 t1426 := a22 u1426 [] trivial
theorem b22x22 : Impossible22 t1369 := a22 u1369 [t1369,t1430] ⟨b23x4,b23x7,trivial⟩
theorem b22x23 : Impossible22 t1427 := a22 u1427 [t1427,t1429] ⟨b23x5,b23x6,trivial⟩
theorem b22x24 : Impossible22 t1327 := a22 u1327 [] trivial
theorem b22x25 : Impossible22 t1428 := a22 u1428 [] trivial
end OzanSearch.Flat

namespace OzanSearch.Flat
open ReplayData
abbrev Impossible21 (T : Finset ℕ) := ¬feasible 1147142144 T
theorem a21 {T : Finset ℕ} (us : List ℕ) (C : List (Finset ℕ)) (h : rejectedAt 2294284288 C) (c : entryCheck w l21 1147142144 ⟨T,us,C⟩ = true := by decide +kernel) : Impossible21 T := directRow _ _ _ (by decide) (by decide +kernel) _ _ _ h c
theorem b21x0 : Impossible21 t1256 := a21 u1256 [t1256,t1410] ⟨b22x0,b22x1,trivial⟩
theorem b21x1 : Impossible21 t1293 := a21 u1293 [t1414,t1415,t1416,t1417] ⟨b22x6,b22x7,b22x8,b22x9,trivial⟩
theorem b21x2 : Impossible21 t1400 := a21 u1400 [t1400,t1411,t1412,t1413] ⟨b22x2,b22x3,b22x4,b22x5,trivial⟩
theorem b21x3 : Impossible21 t1363 := a21 u1363 [] trivial
theorem b21x4 : Impossible21 t1390 := a21 u1390 [t1390,t1421,t1422,t1423] ⟨b22x10,b22x15,b22x16,b22x17,trivial⟩
theorem b21x5 : Impossible21 t1401 := a21 u1401 [t1401,t1418,t1419,t1420] ⟨b22x11,b22x12,b22x13,b22x14,trivial⟩
theorem b21x6 : Impossible21 t1402 := a21 u1402 [t1402,t1424,t1425,t1426] ⟨b22x18,b22x19,b22x20,b22x21,trivial⟩
theorem b21x7 : Impossible21 t1322 := a21 u1322 [] trivial
theorem b21x8 : Impossible21 t1369 := a21 u1369 [t1369,t1427] ⟨b22x22,b22x23,trivial⟩
theorem b21x9 : Impossible21 t1407 := a21 u1407 [] trivial
theorem b21x10 : Impossible21 t1327 := a21 u1327 [t1327,t1428] ⟨b22x24,b22x25,trivial⟩
end OzanSearch.Flat

namespace OzanSearch.Flat
open ReplayData
abbrev Impossible20 (T : Finset ℕ) := ¬feasible 573571072 T
theorem a20 {T : Finset ℕ} (us : List ℕ) (C : List (Finset ℕ)) (h : rejectedAt 1147142144 C) (c : entryCheck w l20 573571072 ⟨T,us,C⟩ = true := by decide +kernel) : Impossible20 T := directRow _ _ _ (by decide) (by decide +kernel) _ _ _ h c
theorem b20x0 : Impossible20 t1256 := a20 u1256 [t1256] ⟨b21x0,trivial⟩
theorem b20x1 : Impossible20 t1346 := a20 u1346 [] trivial
theorem b20x2 : Impossible20 t1293 := a20 u1293 [t1293] ⟨b21x1,trivial⟩
theorem b20x3 : Impossible20 t1400 := a20 u1400 [t1400] ⟨b21x2,trivial⟩
theorem b20x4 : Impossible20 t1318 := a20 u1318 [] trivial
theorem b20x5 : Impossible20 t1363 := a20 u1363 [t1363] ⟨b21x3,trivial⟩
theorem b20x6 : Impossible20 t1390 := a20 u1390 [t1390] ⟨b21x4,trivial⟩
theorem b20x7 : Impossible20 t1401 := a20 u1401 [t1401] ⟨b21x5,trivial⟩
theorem b20x8 : Impossible20 t1402 := a20 u1402 [t1402] ⟨b21x6,trivial⟩
theorem b20x9 : Impossible20 t1391 := a20 u1391 [] trivial
theorem b20x10 : Impossible20 t1403 := a20 u1403 [] trivial
theorem b20x11 : Impossible20 t1404 := a20 u1404 [] trivial
theorem b20x12 : Impossible20 t1393 := a20 u1393 [] trivial
theorem b20x13 : Impossible20 t1405 := a20 u1405 [] trivial
theorem b20x14 : Impossible20 t1406 := a20 u1406 [] trivial
theorem b20x15 : Impossible20 t1322 := a20 u1322 [t1322] ⟨b21x7,trivial⟩
theorem b20x16 : Impossible20 t1369 := a20 u1369 [t1369] ⟨b21x8,trivial⟩
theorem b20x17 : Impossible20 t1407 := a20 u1407 [t1407] ⟨b21x9,trivial⟩
theorem b20x18 : Impossible20 t1370 := a20 u1370 [] trivial
theorem b20x19 : Impossible20 t1398 := a20 u1398 [] trivial
theorem b20x20 : Impossible20 t1408 := a20 u1408 [] trivial
theorem b20x21 : Impossible20 t1409 := a20 u1409 [] trivial
theorem b20x22 : Impossible20 t1327 := a20 u1327 [t1327] ⟨b21x10,trivial⟩
theorem b20x23 : Impossible20 t1375 := a20 u1375 [] trivial
theorem b20x24 : Impossible20 t1376 := a20 u1376 [] trivial
end OzanSearch.Flat

namespace OzanSearch.Flat
open ReplayData
abbrev Impossible19 (T : Finset ℕ) := ¬feasible 286785536 T
theorem a19 {T : Finset ℕ} (us : List ℕ) (C : List (Finset ℕ)) (h : rejectedAt 573571072 C) (c : entryCheck w l19 286785536 ⟨T,us,C⟩ = true := by decide +kernel) : Impossible19 T := directRow _ _ _ (by decide) (by decide +kernel) _ _ _ h c
theorem b19x0 : Impossible19 t1256 := a19 u1256 [t1256] ⟨b20x0,trivial⟩
theorem b19x1 : Impossible19 t1283 := a19 u1283 [] trivial
theorem b19x2 : Impossible19 t1346 := a19 u1346 [t1346] ⟨b20x1,trivial⟩
theorem b19x3 : Impossible19 t1347 := a19 u1347 [] trivial
theorem b19x4 : Impossible19 t1030 := a19 u1030 [] trivial
theorem b19x5 : Impossible19 t1293 := a19 u1293 [t1293,t1400] ⟨b20x2,b20x3,trivial⟩
theorem b19x6 : Impossible19 t1389 := a19 u1389 [] trivial
theorem b19x7 : Impossible19 t1237 := a19 u1237 [] trivial
theorem b19x8 : Impossible19 t1318 := a19 u1318 [t1318,t1404] ⟨b20x4,b20x11,trivial⟩
theorem b19x9 : Impossible19 t1363 := a19 u1363 [t1363,t1402] ⟨b20x5,b20x8,trivial⟩
theorem b19x10 : Impossible19 t1390 := a19 u1390 [t1390,t1401] ⟨b20x6,b20x7,trivial⟩
theorem b19x11 : Impossible19 t1391 := a19 u1391 [t1391,t1403] ⟨b20x9,b20x10,trivial⟩
theorem b19x12 : Impossible19 t1364 := a19 u1364 [] trivial
theorem b19x13 : Impossible19 t1392 := a19 u1392 [] trivial
theorem b19x14 : Impossible19 t1393 := a19 u1393 [t1393,t1405] ⟨b20x12,b20x13,trivial⟩
theorem b19x15 : Impossible19 t1394 := a19 u1394 [t1406] ⟨b20x14,trivial⟩
theorem b19x16 : Impossible19 t1395 := a19 u1395 [] trivial
theorem b19x17 : Impossible19 t1396 := a19 u1396 [] trivial
theorem b19x18 : Impossible19 t1397 := a19 u1397 [] trivial
theorem b19x19 : Impossible19 t1268 := a19 u1268 [] trivial
theorem b19x20 : Impossible19 t1322 := a19 u1322 [t1322,t1407] ⟨b20x15,b20x17,trivial⟩
theorem b19x21 : Impossible19 t1369 := a19 u1369 [t1369] ⟨b20x16,trivial⟩
theorem b19x22 : Impossible19 t1370 := a19 u1370 [t1370,t1409] ⟨b20x18,b20x21,trivial⟩
theorem b19x23 : Impossible19 t1398 := a19 u1398 [t1398,t1408] ⟨b20x19,b20x20,trivial⟩
theorem b19x24 : Impossible19 t1399 := a19 u1399 [] trivial
theorem b19x25 : Impossible19 t1371 := a19 u1371 [] trivial
theorem b19x26 : Impossible19 t1326 := a19 u1326 [] trivial
theorem b19x27 : Impossible19 t1327 := a19 u1327 [t1327] ⟨b20x22,trivial⟩
theorem b19x28 : Impossible19 t1375 := a19 u1375 [t1375] ⟨b20x23,trivial⟩
theorem b19x29 : Impossible19 t1328 := a19 u1328 [] trivial
theorem b19x30 : Impossible19 t1376 := a19 u1376 [t1376] ⟨b20x24,trivial⟩
theorem b19x31 : Impossible19 t1377 := a19 u1377 [] trivial
theorem b19x32 : Impossible19 t1378 := a19 u1378 [] trivial
end OzanSearch.Flat

namespace OzanSearch.Flat
open ReplayData
abbrev Impossible18 (T : Finset ℕ) := ¬feasible 143392768 T
theorem a18 {T : Finset ℕ} (us : List ℕ) (C : List (Finset ℕ)) (h : rejectedAt 286785536 C) (c : entryCheck w l18 143392768 ⟨T,us,C⟩ = true := by decide +kernel) : Impossible18 T := directRow _ _ _ (by decide) (by decide +kernel) _ _ _ h c
theorem b18x0 : Impossible18 t1220 := a18 u1220 [] trivial
theorem b18x1 : Impossible18 t1256 := a18 u1256 [t1256] ⟨b19x0,trivial⟩
theorem b18x2 : Impossible18 t1283 := a18 u1283 [t1283] ⟨b19x1,trivial⟩
theorem b18x3 : Impossible18 t1346 := a18 u1346 [t1346] ⟨b19x2,trivial⟩
theorem b18x4 : Impossible18 t1347 := a18 u1347 [t1347] ⟨b19x3,trivial⟩
theorem b18x5 : Impossible18 t1257 := a18 u1257 [] trivial
theorem b18x6 : Impossible18 t1284 := a18 u1284 [] trivial
theorem b18x7 : Impossible18 t1348 := a18 u1348 [] trivial
theorem b18x8 : Impossible18 t1384 := a18 u1384 [] trivial
theorem b18x9 : Impossible18 t1385 := a18 u1385 [] trivial
theorem b18x10 : Impossible18 t1349 := a18 u1349 [] trivial
theorem b18x11 : Impossible18 t1386 := a18 u1386 [] trivial
theorem b18x12 : Impossible18 t1387 := a18 u1387 [] trivial
theorem b18x13 : Impossible18 t1388 := a18 u1388 [] trivial
theorem b18x14 : Impossible18 t1356 := a18 u1356 [] trivial
theorem b18x15 : Impossible18 t1030 := a18 u1030 [t1030] ⟨b19x4,trivial⟩
theorem b18x16 : Impossible18 t1293 := a18 u1293 [t1293] ⟨b19x5,trivial⟩
theorem b18x17 : Impossible18 t1231 := a18 u1231 [] trivial
theorem b18x18 : Impossible18 t1300 := a18 u1300 [] trivial
theorem b18x19 : Impossible18 t1301 := a18 u1301 [t1389] ⟨b19x6,trivial⟩
theorem b18x20 : Impossible18 t1302 := a18 u1302 [] trivial
theorem b18x21 : Impossible18 t1237 := a18 u1237 [t1237,t1395,t1396,t1397] ⟨b19x7,b19x16,b19x17,b19x18,trivial⟩
theorem b18x22 : Impossible18 t1318 := a18 u1318 [t1318,t1391] ⟨b19x8,b19x11,trivial⟩
theorem b18x23 : Impossible18 t1363 := a18 u1363 [t1363,t1390] ⟨b19x9,b19x10,trivial⟩
theorem b18x24 : Impossible18 t1364 := a18 u1364 [t1364,t1392,t1393,t1394] ⟨b19x12,b19x13,b19x14,b19x15,trivial⟩
theorem b18x25 : Impossible18 t1320 := a18 u1320 [] trivial
theorem b18x26 : Impossible18 t1365 := a18 u1365 [] trivial
theorem b18x27 : Impossible18 t1074 := a18 u1074 [] trivial
theorem b18x28 : Impossible18 t1268 := a18 u1268 [t1268,t1399] ⟨b19x19,b19x24,trivial⟩
theorem b18x29 : Impossible18 t1322 := a18 u1322 [t1322] ⟨b19x20,trivial⟩
theorem b18x30 : Impossible18 t1369 := a18 u1369 [t1369] ⟨b19x21,trivial⟩
theorem b18x31 : Impossible18 t1370 := a18 u1370 [t1370,t1398] ⟨b19x22,b19x23,trivial⟩
theorem b18x32 : Impossible18 t1323 := a18 u1323 [] trivial
theorem b18x33 : Impossible18 t1371 := a18 u1371 [t1371] ⟨b19x25,trivial⟩
theorem b18x34 : Impossible18 t1372 := a18 u1372 [] trivial
theorem b18x35 : Impossible18 t1271 := a18 u1271 [] trivial
theorem b18x36 : Impossible18 t1326 := a18 u1326 [t1326] ⟨b19x26,trivial⟩
theorem b18x37 : Impossible18 t1327 := a18 u1327 [t1327] ⟨b19x27,trivial⟩
theorem b18x38 : Impossible18 t1375 := a18 u1375 [t1375] ⟨b19x28,trivial⟩
theorem b18x39 : Impossible18 t1328 := a18 u1328 [t1328] ⟨b19x29,trivial⟩
theorem b18x40 : Impossible18 t1376 := a18 u1376 [t1376] ⟨b19x30,trivial⟩
theorem b18x41 : Impossible18 t1377 := a18 u1377 [t1377] ⟨b19x31,trivial⟩
theorem b18x42 : Impossible18 t1329 := a18 u1329 [] trivial
theorem b18x43 : Impossible18 t1330 := a18 u1330 [] trivial
theorem b18x44 : Impossible18 t1378 := a18 u1378 [t1378] ⟨b19x32,trivial⟩
theorem b18x45 : Impossible18 t1379 := a18 u1379 [] trivial
theorem b18x46 : Impossible18 t1331 := a18 u1331 [] trivial
theorem b18x47 : Impossible18 t1380 := a18 u1380 [] trivial
theorem b18x48 : Impossible18 t1381 := a18 u1381 [] trivial
end OzanSearch.Flat

namespace OzanSearch.Flat
open ReplayData
abbrev Impossible17 (T : Finset ℕ) := ¬feasible 71696384 T
theorem a17 {T : Finset ℕ} (us : List ℕ) (C : List (Finset ℕ)) (h : rejectedAt 143392768 C) (c : entryCheck w l17 71696384 ⟨T,us,C⟩ = true := by decide +kernel) : Impossible17 T := directRow _ _ _ (by decide) (by decide +kernel) _ _ _ h c
theorem b17x0 : Impossible17 t1024 := a17 u1024 [] trivial
theorem b17x1 : Impossible17 t1220 := a17 u1220 [t1220] ⟨b18x0,trivial⟩
theorem b17x2 : Impossible17 t1256 := a17 u1256 [t1256] ⟨b18x1,trivial⟩
theorem b17x3 : Impossible17 t1283 := a17 u1283 [t1283] ⟨b18x2,trivial⟩
theorem b17x4 : Impossible17 t1346 := a17 u1346 [t1346] ⟨b18x3,trivial⟩
theorem b17x5 : Impossible17 t1347 := a17 u1347 [t1347] ⟨b18x4,trivial⟩
theorem b17x6 : Impossible17 t1257 := a17 u1257 [t1257,t1387] ⟨b18x5,b18x12,trivial⟩
theorem b17x7 : Impossible17 t1284 := a17 u1284 [t1284,t1385] ⟨b18x6,b18x9,trivial⟩
theorem b17x8 : Impossible17 t1348 := a17 u1348 [t1348,t1384] ⟨b18x7,b18x8,trivial⟩
theorem b17x9 : Impossible17 t1349 := a17 u1349 [t1349,t1386] ⟨b18x10,b18x11,trivial⟩
theorem b17x10 : Impossible17 t1285 := a17 u1285 [] trivial
theorem b17x11 : Impossible17 t1350 := a17 u1350 [t1388] ⟨b18x13,trivial⟩
theorem b17x12 : Impossible17 t1351 := a17 u1351 [] trivial
theorem b17x13 : Impossible17 t1258 := a17 u1258 [] trivial
theorem b17x14 : Impossible17 t1286 := a17 u1286 [] trivial
theorem b17x15 : Impossible17 t1352 := a17 u1352 [] trivial
theorem b17x16 : Impossible17 t1353 := a17 u1353 [] trivial
theorem b17x17 : Impossible17 t1287 := a17 u1287 [] trivial
theorem b17x18 : Impossible17 t1354 := a17 u1354 [] trivial
theorem b17x19 : Impossible17 t1355 := a17 u1355 [] trivial
theorem b17x20 : Impossible17 t1221 := a17 u1221 [] trivial
theorem b17x21 : Impossible17 t1259 := a17 u1259 [] trivial
theorem b17x22 : Impossible17 t1288 := a17 u1288 [] trivial
theorem b17x23 : Impossible17 t1356 := a17 u1356 [t1356] ⟨b18x14,trivial⟩
theorem b17x24 : Impossible17 t1357 := a17 u1357 [] trivial
theorem b17x25 : Impossible17 t1289 := a17 u1289 [] trivial
theorem b17x26 : Impossible17 t1358 := a17 u1358 [] trivial
theorem b17x27 : Impossible17 t1359 := a17 u1359 [] trivial
theorem b17x28 : Impossible17 t1360 := a17 u1360 [] trivial
theorem b17x29 : Impossible17 t1261 := a17 u1261 [] trivial
theorem b17x30 : Impossible17 t1361 := a17 u1361 [] trivial
theorem b17x31 : Impossible17 t1030 := a17 u1030 [t1030] ⟨b18x15,trivial⟩
theorem b17x32 : Impossible17 t1293 := a17 u1293 [t1293] ⟨b18x16,trivial⟩
theorem b17x33 : Impossible17 t1191 := a17 u1191 [] trivial
theorem b17x34 : Impossible17 t1362 := a17 u1362 [] trivial
theorem b17x35 : Impossible17 t1192 := a17 u1192 [] trivial
theorem b17x36 : Impossible17 t1296 := a17 u1296 [] trivial
theorem b17x37 : Impossible17 t1297 := a17 u1297 [] trivial
theorem b17x38 : Impossible17 t1298 := a17 u1298 [] trivial
theorem b17x39 : Impossible17 t1231 := a17 u1231 [t1231] ⟨b18x17,trivial⟩
theorem b17x40 : Impossible17 t1300 := a17 u1300 [t1300] ⟨b18x18,trivial⟩
theorem b17x41 : Impossible17 t1301 := a17 u1301 [t1301] ⟨b18x19,trivial⟩
theorem b17x42 : Impossible17 t1302 := a17 u1302 [t1302] ⟨b18x20,trivial⟩
theorem b17x43 : Impossible17 t1303 := a17 u1303 [] trivial
theorem b17x44 : Impossible17 t1304 := a17 u1304 [] trivial
theorem b17x45 : Impossible17 t1305 := a17 u1305 [] trivial
theorem b17x46 : Impossible17 t1306 := a17 u1306 [] trivial
theorem b17x47 : Impossible17 t1307 := a17 u1307 [] trivial
theorem b17x48 : Impossible17 t1308 := a17 u1308 [] trivial
theorem b17x49 : Impossible17 t1309 := a17 u1309 [] trivial
theorem b17x50 : Impossible17 t971 := a17 u971 [] trivial
theorem b17x51 : Impossible17 t1237 := a17 u1237 [t1237] ⟨b18x21,trivial⟩
theorem b17x52 : Impossible17 t1318 := a17 u1318 [t1318] ⟨b18x22,trivial⟩
theorem b17x53 : Impossible17 t1363 := a17 u1363 [t1363] ⟨b18x23,trivial⟩
theorem b17x54 : Impossible17 t1364 := a17 u1364 [t1364] ⟨b18x24,trivial⟩
theorem b17x55 : Impossible17 t1319 := a17 u1319 [] trivial
theorem b17x56 : Impossible17 t1320 := a17 u1320 [t1320] ⟨b18x25,trivial⟩
theorem b17x57 : Impossible17 t1365 := a17 u1365 [t1365] ⟨b18x26,trivial⟩
theorem b17x58 : Impossible17 t1366 := a17 u1366 [] trivial
theorem b17x59 : Impossible17 t1321 := a17 u1321 [] trivial
theorem b17x60 : Impossible17 t1367 := a17 u1367 [] trivial
theorem b17x61 : Impossible17 t1368 := a17 u1368 [] trivial
theorem b17x62 : Impossible17 t1074 := a17 u1074 [t1074] ⟨b18x27,trivial⟩
theorem b17x63 : Impossible17 t1268 := a17 u1268 [t1268] ⟨b18x28,trivial⟩
theorem b17x64 : Impossible17 t1322 := a17 u1322 [t1322] ⟨b18x29,trivial⟩
theorem b17x65 : Impossible17 t1369 := a17 u1369 [t1369] ⟨b18x30,trivial⟩
theorem b17x66 : Impossible17 t1370 := a17 u1370 [t1370] ⟨b18x31,trivial⟩
theorem b17x67 : Impossible17 t1323 := a17 u1323 [t1323] ⟨b18x32,trivial⟩
theorem b17x68 : Impossible17 t1371 := a17 u1371 [t1371] ⟨b18x33,trivial⟩
theorem b17x69 : Impossible17 t1372 := a17 u1372 [t1372] ⟨b18x34,trivial⟩
theorem b17x70 : Impossible17 t1197 := a17 u1197 [] trivial
theorem b17x71 : Impossible17 t1269 := a17 u1269 [] trivial
theorem b17x72 : Impossible17 t1373 := a17 u1373 [] trivial
theorem b17x73 : Impossible17 t1374 := a17 u1374 [] trivial
theorem b17x74 : Impossible17 t1076 := a17 u1076 [] trivial
theorem b17x75 : Impossible17 t1271 := a17 u1271 [t1271] ⟨b18x35,trivial⟩
theorem b17x76 : Impossible17 t1326 := a17 u1326 [t1326] ⟨b18x36,trivial⟩
theorem b17x77 : Impossible17 t1327 := a17 u1327 [t1327] ⟨b18x37,trivial⟩
theorem b17x78 : Impossible17 t1375 := a17 u1375 [t1375] ⟨b18x38,trivial⟩
theorem b17x79 : Impossible17 t1328 := a17 u1328 [t1328] ⟨b18x39,trivial⟩
theorem b17x80 : Impossible17 t1376 := a17 u1376 [t1376] ⟨b18x40,trivial⟩
theorem b17x81 : Impossible17 t1377 := a17 u1377 [t1377] ⟨b18x41,trivial⟩
theorem b17x82 : Impossible17 t1329 := a17 u1329 [t1329] ⟨b18x42,trivial⟩
theorem b17x83 : Impossible17 t1330 := a17 u1330 [t1330] ⟨b18x43,trivial⟩
theorem b17x84 : Impossible17 t1378 := a17 u1378 [t1378] ⟨b18x44,trivial⟩
theorem b17x85 : Impossible17 t1379 := a17 u1379 [t1379] ⟨b18x45,trivial⟩
theorem b17x86 : Impossible17 t1331 := a17 u1331 [t1331] ⟨b18x46,trivial⟩
theorem b17x87 : Impossible17 t1380 := a17 u1380 [t1380] ⟨b18x47,trivial⟩
theorem b17x88 : Impossible17 t1381 := a17 u1381 [t1381] ⟨b18x48,trivial⟩
theorem b17x89 : Impossible17 t1239 := a17 u1239 [] trivial
theorem b17x90 : Impossible17 t1274 := a17 u1274 [] trivial
theorem b17x91 : Impossible17 t1382 := a17 u1382 [] trivial
theorem b17x92 : Impossible17 t1383 := a17 u1383 [] trivial
theorem b17x93 : Impossible17 t1341 := a17 u1341 [] trivial
theorem b17x94 : Impossible17 t1342 := a17 u1342 [] trivial
end OzanSearch.Flat

namespace OzanSearch.Flat
open ReplayData
abbrev Impossible16 (T : Finset ℕ) := ¬feasible 35848192 T
theorem a16 {T : Finset ℕ} (us : List ℕ) (C : List (Finset ℕ)) (h : rejectedAt 71696384 C) (c : entryCheck w l16 35848192 ⟨T,us,C⟩ = true := by decide +kernel) : Impossible16 T := directRow _ _ _ (by decide) (by decide +kernel) _ _ _ h c
theorem b16x0 : Impossible16 t1024 := a16 u1024 [t1024,t1351] ⟨b17x0,b17x12,trivial⟩
theorem b16x1 : Impossible16 t1220 := a16 u1220 [t1220,t1347] ⟨b17x1,b17x5,trivial⟩
theorem b16x2 : Impossible16 t1256 := a16 u1256 [t1256] ⟨b17x2,trivial⟩
theorem b16x3 : Impossible16 t1283 := a16 u1283 [t1283,t1346] ⟨b17x3,b17x4,trivial⟩
theorem b16x4 : Impossible16 t1257 := a16 u1257 [t1257,t1349] ⟨b17x6,b17x9,trivial⟩
theorem b16x5 : Impossible16 t1284 := a16 u1284 [t1284,t1348] ⟨b17x7,b17x8,trivial⟩
theorem b16x6 : Impossible16 t1285 := a16 u1285 [t1285,t1350] ⟨b17x10,b17x11,trivial⟩
theorem b16x7 : Impossible16 t1025 := a16 u1025 [t1355] ⟨b17x19,trivial⟩
theorem b16x8 : Impossible16 t1258 := a16 u1258 [t1258,t1353] ⟨b17x13,b17x16,trivial⟩
theorem b16x9 : Impossible16 t1286 := a16 u1286 [t1286,t1352] ⟨b17x14,b17x15,trivial⟩
theorem b16x10 : Impossible16 t1287 := a16 u1287 [t1287,t1354] ⟨b17x17,b17x18,trivial⟩
theorem b16x11 : Impossible16 t1154 := a16 u1154 [] trivial
theorem b16x12 : Impossible16 t1221 := a16 u1221 [t1221,t1359] ⟨b17x20,b17x27,trivial⟩
theorem b16x13 : Impossible16 t1259 := a16 u1259 [t1259,t1357] ⟨b17x21,b17x24,trivial⟩
theorem b16x14 : Impossible16 t1288 := a16 u1288 [t1288,t1356] ⟨b17x22,b17x23,trivial⟩
theorem b16x15 : Impossible16 t1289 := a16 u1289 [t1289,t1358] ⟨b17x25,b17x26,trivial⟩
theorem b16x16 : Impossible16 t1260 := a16 u1260 [] trivial
theorem b16x17 : Impossible16 t1290 := a16 u1290 [t1360] ⟨b17x28,trivial⟩
theorem b16x18 : Impossible16 t1291 := a16 u1291 [] trivial
theorem b16x19 : Impossible16 t1155 := a16 u1155 [] trivial
theorem b16x20 : Impossible16 t1222 := a16 u1222 [] trivial
theorem b16x21 : Impossible16 t1261 := a16 u1261 [t1261,t1361] ⟨b17x29,b17x30,trivial⟩
theorem b16x22 : Impossible16 t1262 := a16 u1262 [] trivial
theorem b16x23 : Impossible16 t1292 := a16 u1292 [] trivial
theorem b16x24 : Impossible16 t936 := a16 u936 [] trivial
theorem b16x25 : Impossible16 t1030 := a16 u1030 [t1030] ⟨b17x31,trivial⟩
theorem b16x26 : Impossible16 t1293 := a16 u1293 [t1293] ⟨b17x32,trivial⟩
theorem b16x27 : Impossible16 t1225 := a16 u1225 [] trivial
theorem b16x28 : Impossible16 t1294 := a16 u1294 [] trivial
theorem b16x29 : Impossible16 t1295 := a16 u1295 [] trivial
theorem b16x30 : Impossible16 t1071 := a16 u1071 [] trivial
theorem b16x31 : Impossible16 t1191 := a16 u1191 [t1191,t1362] ⟨b17x33,b17x34,trivial⟩
theorem b16x32 : Impossible16 t1192 := a16 u1192 [t1192] ⟨b17x35,trivial⟩
theorem b16x33 : Impossible16 t1296 := a16 u1296 [t1296] ⟨b17x36,trivial⟩
theorem b16x34 : Impossible16 t1297 := a16 u1297 [t1297] ⟨b17x37,trivial⟩
theorem b16x35 : Impossible16 t1298 := a16 u1298 [t1298] ⟨b17x38,trivial⟩
theorem b16x36 : Impossible16 t1299 := a16 u1299 [] trivial
theorem b16x37 : Impossible16 t1193 := a16 u1193 [] trivial
theorem b16x38 : Impossible16 t1231 := a16 u1231 [t1231] ⟨b17x39,trivial⟩
theorem b16x39 : Impossible16 t1300 := a16 u1300 [t1300] ⟨b17x40,trivial⟩
theorem b16x40 : Impossible16 t1301 := a16 u1301 [t1301] ⟨b17x41,trivial⟩
theorem b16x41 : Impossible16 t1302 := a16 u1302 [t1302] ⟨b17x42,trivial⟩
theorem b16x42 : Impossible16 t1303 := a16 u1303 [t1303] ⟨b17x43,trivial⟩
theorem b16x43 : Impossible16 t1304 := a16 u1304 [t1304] ⟨b17x44,trivial⟩
theorem b16x44 : Impossible16 t1305 := a16 u1305 [t1305] ⟨b17x45,trivial⟩
theorem b16x45 : Impossible16 t1306 := a16 u1306 [t1306] ⟨b17x46,trivial⟩
theorem b16x46 : Impossible16 t1307 := a16 u1307 [t1307] ⟨b17x47,trivial⟩
theorem b16x47 : Impossible16 t1308 := a16 u1308 [t1308] ⟨b17x48,trivial⟩
theorem b16x48 : Impossible16 t1309 := a16 u1309 [t1309] ⟨b17x49,trivial⟩
theorem b16x49 : Impossible16 t1232 := a16 u1232 [] trivial
theorem b16x50 : Impossible16 t1310 := a16 u1310 [] trivial
theorem b16x51 : Impossible16 t1311 := a16 u1311 [] trivial
theorem b16x52 : Impossible16 t1312 := a16 u1312 [] trivial
theorem b16x53 : Impossible16 t1313 := a16 u1313 [] trivial
theorem b16x54 : Impossible16 t1233 := a16 u1233 [] trivial
theorem b16x55 : Impossible16 t1314 := a16 u1314 [] trivial
theorem b16x56 : Impossible16 t1315 := a16 u1315 [] trivial
theorem b16x57 : Impossible16 t1316 := a16 u1316 [] trivial
theorem b16x58 : Impossible16 t1317 := a16 u1317 [] trivial
theorem b16x59 : Impossible16 t971 := a16 u971 [t971,t1368] ⟨b17x50,b17x61,trivial⟩
theorem b16x60 : Impossible16 t1237 := a16 u1237 [t1237,t1364] ⟨b17x51,b17x54,trivial⟩
theorem b16x61 : Impossible16 t1318 := a16 u1318 [t1318,t1363] ⟨b17x52,b17x53,trivial⟩
theorem b16x62 : Impossible16 t1319 := a16 u1319 [t1319,t1366] ⟨b17x55,b17x58,trivial⟩
theorem b16x63 : Impossible16 t1320 := a16 u1320 [t1320,t1365] ⟨b17x56,b17x57,trivial⟩
theorem b16x64 : Impossible16 t1321 := a16 u1321 [t1321,t1367] ⟨b17x59,b17x60,trivial⟩
theorem b16x65 : Impossible16 t1073 := a16 u1073 [] trivial
theorem b16x66 : Impossible16 t1074 := a16 u1074 [t1074,t1372] ⟨b17x62,b17x69,trivial⟩
theorem b16x67 : Impossible16 t1268 := a16 u1268 [t1268,t1370] ⟨b17x63,b17x66,trivial⟩
theorem b16x68 : Impossible16 t1322 := a16 u1322 [t1322,t1369] ⟨b17x64,b17x65,trivial⟩
theorem b16x69 : Impossible16 t1323 := a16 u1323 [t1323,t1371] ⟨b17x67,b17x68,trivial⟩
theorem b16x70 : Impossible16 t1197 := a16 u1197 [t1197,t1374] ⟨b17x70,b17x73,trivial⟩
theorem b16x71 : Impossible16 t1269 := a16 u1269 [t1269,t1373] ⟨b17x71,b17x72,trivial⟩
theorem b16x72 : Impossible16 t1270 := a16 u1270 [] trivial
theorem b16x73 : Impossible16 t1324 := a16 u1324 [] trivial
theorem b16x74 : Impossible16 t1325 := a16 u1325 [] trivial
theorem b16x75 : Impossible16 t1076 := a16 u1076 [t1076,t1381] ⟨b17x74,b17x88,trivial⟩
theorem b16x76 : Impossible16 t1271 := a16 u1271 [t1271,t1377] ⟨b17x75,b17x81,trivial⟩
theorem b16x77 : Impossible16 t1326 := a16 u1326 [t1326,t1375] ⟨b17x76,b17x78,trivial⟩
theorem b16x78 : Impossible16 t1327 := a16 u1327 [t1327] ⟨b17x77,trivial⟩
theorem b16x79 : Impossible16 t1328 := a16 u1328 [t1328,t1376] ⟨b17x79,b17x80,trivial⟩
theorem b16x80 : Impossible16 t1329 := a16 u1329 [t1329,t1379] ⟨b17x82,b17x85,trivial⟩
theorem b16x81 : Impossible16 t1330 := a16 u1330 [t1330,t1378] ⟨b17x83,b17x84,trivial⟩
theorem b16x82 : Impossible16 t1331 := a16 u1331 [t1331,t1380] ⟨b17x86,b17x87,trivial⟩
theorem b16x83 : Impossible16 t1238 := a16 u1238 [] trivial
theorem b16x84 : Impossible16 t1272 := a16 u1272 [] trivial
theorem b16x85 : Impossible16 t1332 := a16 u1332 [] trivial
theorem b16x86 : Impossible16 t1333 := a16 u1333 [] trivial
theorem b16x87 : Impossible16 t1334 := a16 u1334 [] trivial
theorem b16x88 : Impossible16 t1335 := a16 u1335 [] trivial
theorem b16x89 : Impossible16 t1336 := a16 u1336 [] trivial
theorem b16x90 : Impossible16 t1198 := a16 u1198 [] trivial
theorem b16x91 : Impossible16 t1239 := a16 u1239 [t1239,t1383] ⟨b17x89,b17x92,trivial⟩
theorem b16x92 : Impossible16 t1274 := a16 u1274 [t1274,t1382] ⟨b17x90,b17x91,trivial⟩
theorem b16x93 : Impossible16 t1275 := a16 u1275 [] trivial
theorem b16x94 : Impossible16 t1337 := a16 u1337 [] trivial
theorem b16x95 : Impossible16 t1338 := a16 u1338 [] trivial
theorem b16x96 : Impossible16 t1240 := a16 u1240 [] trivial
theorem b16x97 : Impossible16 t1276 := a16 u1276 [] trivial
theorem b16x98 : Impossible16 t1339 := a16 u1339 [] trivial
theorem b16x99 : Impossible16 t1340 := a16 u1340 [] trivial
theorem b16x100 : Impossible16 t1088 := a16 u1088 [] trivial
theorem b16x101 : Impossible16 t1341 := a16 u1341 [t1341] ⟨b17x93,trivial⟩
theorem b16x102 : Impossible16 t1089 := a16 u1089 [] trivial
theorem b16x103 : Impossible16 t1245 := a16 u1245 [] trivial
theorem b16x104 : Impossible16 t1342 := a16 u1342 [t1342] ⟨b17x94,trivial⟩
theorem b16x105 : Impossible16 t1343 := a16 u1343 [] trivial
theorem b16x106 : Impossible16 t1344 := a16 u1344 [] trivial
theorem b16x107 : Impossible16 t1345 := a16 u1345 [] trivial
end OzanSearch.Flat

namespace OzanSearch.Flat
open ReplayData
abbrev Impossible15 (T : Finset ℕ) := ¬feasible 17924096 T
theorem a15 {T : Finset ℕ} (us : List ℕ) (C : List (Finset ℕ)) (h : rejectedAt 35848192 C) (c : entryCheck w l15 17924096 ⟨T,us,C⟩ = true := by decide +kernel) : Impossible15 T := directRow _ _ _ (by decide) (by decide +kernel) _ _ _ h c
theorem b15x0 : Impossible15 t815 := a15 u815 [] trivial
theorem b15x1 : Impossible15 t1024 := a15 u1024 [t1024,t1285] ⟨b16x0,b16x6,trivial⟩
theorem b15x2 : Impossible15 t1220 := a15 u1220 [t1220,t1283] ⟨b16x1,b16x3,trivial⟩
theorem b15x3 : Impossible15 t1256 := a15 u1256 [t1256] ⟨b16x2,trivial⟩
theorem b15x4 : Impossible15 t1257 := a15 u1257 [t1257,t1284] ⟨b16x4,b16x5,trivial⟩
theorem b15x5 : Impossible15 t1025 := a15 u1025 [t1025,t1287] ⟨b16x7,b16x10,trivial⟩
theorem b15x6 : Impossible15 t1258 := a15 u1258 [t1258,t1286] ⟨b16x8,b16x9,trivial⟩
theorem b15x7 : Impossible15 t1154 := a15 u1154 [t1154,t1291] ⟨b16x11,b16x18,trivial⟩
theorem b15x8 : Impossible15 t1221 := a15 u1221 [t1221,t1289] ⟨b16x12,b16x15,trivial⟩
theorem b15x9 : Impossible15 t1259 := a15 u1259 [t1259,t1288] ⟨b16x13,b16x14,trivial⟩
theorem b15x10 : Impossible15 t1260 := a15 u1260 [t1260,t1290] ⟨b16x16,b16x17,trivial⟩
theorem b15x11 : Impossible15 t1155 := a15 u1155 [t1155] ⟨b16x19,trivial⟩
theorem b15x12 : Impossible15 t1222 := a15 u1222 [t1222] ⟨b16x20,trivial⟩
theorem b15x13 : Impossible15 t1261 := a15 u1261 [t1261] ⟨b16x21,trivial⟩
theorem b15x14 : Impossible15 t1262 := a15 u1262 [t1262] ⟨b16x22,trivial⟩
theorem b15x15 : Impossible15 t1223 := a15 u1223 [] trivial
theorem b15x16 : Impossible15 t1263 := a15 u1263 [t1292] ⟨b16x23,trivial⟩
theorem b15x17 : Impossible15 t1264 := a15 u1264 [] trivial
theorem b15x18 : Impossible15 t1265 := a15 u1265 [] trivial
theorem b15x19 : Impossible15 t1266 := a15 u1266 [] trivial
theorem b15x20 : Impossible15 t1026 := a15 u1026 [] trivial
theorem b15x21 : Impossible15 t936 := a15 u936 [t936,t1295] ⟨b16x24,b16x29,trivial⟩
theorem b15x22 : Impossible15 t1030 := a15 u1030 [t1030,t1293] ⟨b16x25,b16x26,trivial⟩
theorem b15x23 : Impossible15 t1225 := a15 u1225 [t1225,t1294] ⟨b16x27,b16x28,trivial⟩
theorem b15x24 : Impossible15 t1031 := a15 u1031 [] trivial
theorem b15x25 : Impossible15 t1267 := a15 u1267 [] trivial
theorem b15x26 : Impossible15 t1033 := a15 u1033 [] trivial
theorem b15x27 : Impossible15 t1160 := a15 u1160 [] trivial
theorem b15x28 : Impossible15 t1161 := a15 u1161 [] trivial
theorem b15x29 : Impossible15 t634 := a15 u634 [] trivial
theorem b15x30 : Impossible15 t1071 := a15 u1071 [t1071,t1299] ⟨b16x30,b16x36,trivial⟩
theorem b15x31 : Impossible15 t1191 := a15 u1191 [t1191] ⟨b16x31,trivial⟩
theorem b15x32 : Impossible15 t1192 := a15 u1192 [t1192,t1296,t1297,t1298] ⟨b16x32,b16x33,b16x34,b16x35,trivial⟩
theorem b15x33 : Impossible15 t1072 := a15 u1072 [t1311,t1312,t1313] ⟨b16x51,b16x52,b16x53,trivial⟩
theorem b15x34 : Impossible15 t1193 := a15 u1193 [t1193,t1303,t1304,t1305,t1306,t1307,t1308,t1309] ⟨b16x37,b16x42,b16x43,b16x44,b16x45,b16x46,b16x47,b16x48,trivial⟩
theorem b15x35 : Impossible15 t1231 := a15 u1231 [t1231,t1300,t1301,t1302] ⟨b16x38,b16x39,b16x40,b16x41,trivial⟩
theorem b15x36 : Impossible15 t1232 := a15 u1232 [t1232,t1310] ⟨b16x49,b16x50,trivial⟩
theorem b15x37 : Impossible15 t1194 := a15 u1194 [] trivial
theorem b15x38 : Impossible15 t1195 := a15 u1195 [t1315,t1316,t1317] ⟨b16x56,b16x57,b16x58,trivial⟩
theorem b15x39 : Impossible15 t1233 := a15 u1233 [t1233,t1314] ⟨b16x54,b16x55,trivial⟩
theorem b15x40 : Impossible15 t1234 := a15 u1234 [] trivial
theorem b15x41 : Impossible15 t1196 := a15 u1196 [] trivial
theorem b15x42 : Impossible15 t1235 := a15 u1235 [] trivial
theorem b15x43 : Impossible15 t1236 := a15 u1236 [] trivial
theorem b15x44 : Impossible15 t971 := a15 u971 [t971,t1319,t1320,t1321] ⟨b16x59,b16x62,b16x63,b16x64,trivial⟩
theorem b15x45 : Impossible15 t1237 := a15 u1237 [t1237,t1318] ⟨b16x60,b16x61,trivial⟩
theorem b15x46 : Impossible15 t1073 := a15 u1073 [t1073,t1325] ⟨b16x65,b16x74,trivial⟩
theorem b15x47 : Impossible15 t1074 := a15 u1074 [t1074,t1323] ⟨b16x66,b16x69,trivial⟩
theorem b15x48 : Impossible15 t1268 := a15 u1268 [t1268,t1322] ⟨b16x67,b16x68,trivial⟩
theorem b15x49 : Impossible15 t1197 := a15 u1197 [t1197] ⟨b16x70,trivial⟩
theorem b15x50 : Impossible15 t1269 := a15 u1269 [t1269] ⟨b16x71,trivial⟩
theorem b15x51 : Impossible15 t1270 := a15 u1270 [t1270,t1324] ⟨b16x72,b16x73,trivial⟩
theorem b15x52 : Impossible15 t1075 := a15 u1075 [] trivial
theorem b15x53 : Impossible15 t1076 := a15 u1076 [t1076,t1329,t1330,t1331] ⟨b16x75,b16x80,b16x81,b16x82,trivial⟩
theorem b15x54 : Impossible15 t1271 := a15 u1271 [t1271,t1326,t1327,t1328] ⟨b16x76,b16x77,b16x78,b16x79,trivial⟩
theorem b15x55 : Impossible15 t1238 := a15 u1238 [t1238,t1333] ⟨b16x83,b16x86,trivial⟩
theorem b15x56 : Impossible15 t1272 := a15 u1272 [t1272,t1332] ⟨b16x84,b16x85,trivial⟩
theorem b15x57 : Impossible15 t1273 := a15 u1273 [t1334,t1335,t1336] ⟨b16x87,b16x88,b16x89,trivial⟩
theorem b15x58 : Impossible15 t1077 := a15 u1077 [] trivial
theorem b15x59 : Impossible15 t1198 := a15 u1198 [t1198,t1338] ⟨b16x90,b16x95,trivial⟩
theorem b15x60 : Impossible15 t1239 := a15 u1239 [t1239] ⟨b16x91,trivial⟩
theorem b15x61 : Impossible15 t1274 := a15 u1274 [t1274] ⟨b16x92,trivial⟩
theorem b15x62 : Impossible15 t1275 := a15 u1275 [t1275,t1337] ⟨b16x93,b16x94,trivial⟩
theorem b15x63 : Impossible15 t1240 := a15 u1240 [t1240,t1340] ⟨b16x96,b16x99,trivial⟩
theorem b15x64 : Impossible15 t1276 := a15 u1276 [t1276,t1339] ⟨b16x97,b16x98,trivial⟩
theorem b15x65 : Impossible15 t1277 := a15 u1277 [] trivial
theorem b15x66 : Impossible15 t1199 := a15 u1199 [] trivial
theorem b15x67 : Impossible15 t1241 := a15 u1241 [] trivial
theorem b15x68 : Impossible15 t1278 := a15 u1278 [] trivial
theorem b15x69 : Impossible15 t1279 := a15 u1279 [] trivial
theorem b15x70 : Impossible15 t1242 := a15 u1242 [] trivial
theorem b15x71 : Impossible15 t1280 := a15 u1280 [] trivial
theorem b15x72 : Impossible15 t1281 := a15 u1281 [] trivial
theorem b15x73 : Impossible15 t1079 := a15 u1079 [] trivial
theorem b15x74 : Impossible15 t974 := a15 u974 [] trivial
theorem b15x75 : Impossible15 t1088 := a15 u1088 [t1088,t1341] ⟨b16x100,b16x101,trivial⟩
theorem b15x76 : Impossible15 t1089 := a15 u1089 [t1089,t1343,t1344,t1345] ⟨b16x102,b16x105,b16x106,b16x107,trivial⟩
theorem b15x77 : Impossible15 t1245 := a15 u1245 [t1245,t1342] ⟨b16x103,b16x104,trivial⟩
theorem b15x78 : Impossible15 t1246 := a15 u1246 [] trivial
theorem b15x79 : Impossible15 t1091 := a15 u1091 [] trivial
theorem b15x80 : Impossible15 t1282 := a15 u1282 [] trivial
theorem b15x81 : Impossible15 t1095 := a15 u1095 [] trivial
theorem b15x82 : Impossible15 t1204 := a15 u1204 [] trivial
end OzanSearch.Flat

namespace OzanSearch.Flat
open ReplayData
abbrev Impossible14 (T : Finset ℕ) := ¬feasible 8962048 T
theorem a14 {T : Finset ℕ} (us : List ℕ) (C : List (Finset ℕ)) (h : rejectedAt 17924096 C) (c : entryCheck w l14 8962048 ⟨T,us,C⟩ = true := by decide +kernel) : Impossible14 T := directRow _ _ _ (by decide) (by decide +kernel) _ _ _ h c
theorem b14x0 : Impossible14 t815 := a14 u815 [t815,t1264,t1265,t1266] ⟨b15x0,b15x17,b15x18,b15x19,trivial⟩
theorem b14x1 : Impossible14 t1024 := a14 u1024 [t1024,t1257] ⟨b15x1,b15x4,trivial⟩
theorem b14x2 : Impossible14 t1220 := a14 u1220 [t1220,t1256] ⟨b15x2,b15x3,trivial⟩
theorem b14x3 : Impossible14 t1025 := a14 u1025 [t1025,t1258] ⟨b15x5,b15x6,trivial⟩
theorem b14x4 : Impossible14 t1154 := a14 u1154 [t1154,t1260] ⟨b15x7,b15x10,trivial⟩
theorem b14x5 : Impossible14 t1221 := a14 u1221 [t1221,t1259] ⟨b15x8,b15x9,trivial⟩
theorem b14x6 : Impossible14 t1155 := a14 u1155 [t1155,t1262] ⟨b15x11,b15x14,trivial⟩
theorem b14x7 : Impossible14 t1222 := a14 u1222 [t1222,t1261] ⟨b15x12,b15x13,trivial⟩
theorem b14x8 : Impossible14 t1223 := a14 u1223 [t1223,t1263] ⟨b15x15,b15x16,trivial⟩
theorem b14x9 : Impossible14 t934 := a14 u934 [] trivial
theorem b14x10 : Impossible14 t1026 := a14 u1026 [t1026] ⟨b15x20,trivial⟩
theorem b14x11 : Impossible14 t1224 := a14 u1224 [] trivial
theorem b14x12 : Impossible14 t1028 := a14 u1028 [] trivial
theorem b14x13 : Impossible14 t1156 := a14 u1156 [] trivial
theorem b14x14 : Impossible14 t935 := a14 u935 [] trivial
theorem b14x15 : Impossible14 t936 := a14 u936 [t936] ⟨b15x21,trivial⟩
theorem b14x16 : Impossible14 t1030 := a14 u1030 [t1030] ⟨b15x22,trivial⟩
theorem b14x17 : Impossible14 t1225 := a14 u1225 [t1225] ⟨b15x23,trivial⟩
theorem b14x18 : Impossible14 t1031 := a14 u1031 [t1031,t1267] ⟨b15x24,b15x25,trivial⟩
theorem b14x19 : Impossible14 t1226 := a14 u1226 [] trivial
theorem b14x20 : Impossible14 t937 := a14 u937 [] trivial
theorem b14x21 : Impossible14 t1032 := a14 u1032 [] trivial
theorem b14x22 : Impossible14 t1033 := a14 u1033 [t1033] ⟨b15x26,trivial⟩
theorem b14x23 : Impossible14 t1227 := a14 u1227 [] trivial
theorem b14x24 : Impossible14 t1034 := a14 u1034 [] trivial
theorem b14x25 : Impossible14 t1160 := a14 u1160 [t1160] ⟨b15x27,trivial⟩
theorem b14x26 : Impossible14 t1161 := a14 u1161 [t1161] ⟨b15x28,trivial⟩
theorem b14x27 : Impossible14 t1162 := a14 u1162 [] trivial
theorem b14x28 : Impossible14 t1228 := a14 u1228 [] trivial
theorem b14x29 : Impossible14 t1163 := a14 u1163 [] trivial
theorem b14x30 : Impossible14 t1229 := a14 u1229 [] trivial
theorem b14x31 : Impossible14 t1230 := a14 u1230 [] trivial
theorem b14x32 : Impossible14 t1036 := a14 u1036 [] trivial
theorem b14x33 : Impossible14 t1164 := a14 u1164 [] trivial
theorem b14x34 : Impossible14 t1165 := a14 u1165 [] trivial
theorem b14x35 : Impossible14 t940 := a14 u940 [] trivial
theorem b14x36 : Impossible14 t1168 := a14 u1168 [] trivial
theorem b14x37 : Impossible14 t634 := a14 u634 [t634] ⟨b15x29,trivial⟩
theorem b14x38 : Impossible14 t1071 := a14 u1071 [t1071] ⟨b15x30,trivial⟩
theorem b14x39 : Impossible14 t1191 := a14 u1191 [t1191] ⟨b15x31,trivial⟩
theorem b14x40 : Impossible14 t1192 := a14 u1192 [t1192] ⟨b15x32,trivial⟩
theorem b14x41 : Impossible14 t1072 := a14 u1072 [t1072] ⟨b15x33,trivial⟩
theorem b14x42 : Impossible14 t1193 := a14 u1193 [t1193] ⟨b15x34,trivial⟩
theorem b14x43 : Impossible14 t1231 := a14 u1231 [t1231] ⟨b15x35,trivial⟩
theorem b14x44 : Impossible14 t1232 := a14 u1232 [t1232] ⟨b15x36,trivial⟩
theorem b14x45 : Impossible14 t1194 := a14 u1194 [t1194] ⟨b15x37,trivial⟩
theorem b14x46 : Impossible14 t1195 := a14 u1195 [t1195] ⟨b15x38,trivial⟩
theorem b14x47 : Impossible14 t1233 := a14 u1233 [t1233] ⟨b15x39,trivial⟩
theorem b14x48 : Impossible14 t1234 := a14 u1234 [t1234] ⟨b15x40,trivial⟩
theorem b14x49 : Impossible14 t1196 := a14 u1196 [t1196] ⟨b15x41,trivial⟩
theorem b14x50 : Impossible14 t1235 := a14 u1235 [t1235] ⟨b15x42,trivial⟩
theorem b14x51 : Impossible14 t1236 := a14 u1236 [t1236] ⟨b15x43,trivial⟩
theorem b14x52 : Impossible14 t854 := a14 u854 [t1281] ⟨b15x72,trivial⟩
theorem b14x53 : Impossible14 t971 := a14 u971 [t971] ⟨b15x44,trivial⟩
theorem b14x54 : Impossible14 t1237 := a14 u1237 [t1237] ⟨b15x45,trivial⟩
theorem b14x55 : Impossible14 t1073 := a14 u1073 [t1073,t1270] ⟨b15x46,b15x51,trivial⟩
theorem b14x56 : Impossible14 t1074 := a14 u1074 [t1074,t1268] ⟨b15x47,b15x48,trivial⟩
theorem b14x57 : Impossible14 t1197 := a14 u1197 [t1197,t1269] ⟨b15x49,b15x50,trivial⟩
theorem b14x58 : Impossible14 t1075 := a14 u1075 [t1075,t1273] ⟨b15x52,b15x57,trivial⟩
theorem b14x59 : Impossible14 t1076 := a14 u1076 [t1076,t1271] ⟨b15x53,b15x54,trivial⟩
theorem b14x60 : Impossible14 t1238 := a14 u1238 [t1238,t1272] ⟨b15x55,b15x56,trivial⟩
theorem b14x61 : Impossible14 t1077 := a14 u1077 [t1077,t1277] ⟨b15x58,b15x65,trivial⟩
theorem b14x62 : Impossible14 t1198 := a14 u1198 [t1198,t1275] ⟨b15x59,b15x62,trivial⟩
theorem b14x63 : Impossible14 t1239 := a14 u1239 [t1239,t1274] ⟨b15x60,b15x61,trivial⟩
theorem b14x64 : Impossible14 t1240 := a14 u1240 [t1240,t1276] ⟨b15x63,b15x64,trivial⟩
theorem b14x65 : Impossible14 t1199 := a14 u1199 [t1199,t1279] ⟨b15x66,b15x69,trivial⟩
theorem b14x66 : Impossible14 t1241 := a14 u1241 [t1241,t1278] ⟨b15x67,b15x68,trivial⟩
theorem b14x67 : Impossible14 t1242 := a14 u1242 [t1242,t1280] ⟨b15x70,b15x71,trivial⟩
theorem b14x68 : Impossible14 t972 := a14 u972 [] trivial
theorem b14x69 : Impossible14 t1078 := a14 u1078 [] trivial
theorem b14x70 : Impossible14 t1079 := a14 u1079 [t1079] ⟨b15x73,trivial⟩
theorem b14x71 : Impossible14 t1080 := a14 u1080 [] trivial
theorem b14x72 : Impossible14 t1243 := a14 u1243 [] trivial
theorem b14x73 : Impossible14 t1244 := a14 u1244 [] trivial
theorem b14x74 : Impossible14 t1083 := a14 u1083 [] trivial
theorem b14x75 : Impossible14 t1084 := a14 u1084 [] trivial
theorem b14x76 : Impossible14 t1200 := a14 u1200 [] trivial
theorem b14x77 : Impossible14 t973 := a14 u973 [] trivial
theorem b14x78 : Impossible14 t974 := a14 u974 [t974] ⟨b15x74,trivial⟩
theorem b14x79 : Impossible14 t1088 := a14 u1088 [t1088] ⟨b15x75,trivial⟩
theorem b14x80 : Impossible14 t1089 := a14 u1089 [t1089] ⟨b15x76,trivial⟩
theorem b14x81 : Impossible14 t1245 := a14 u1245 [t1245] ⟨b15x77,trivial⟩
theorem b14x82 : Impossible14 t1246 := a14 u1246 [t1246] ⟨b15x78,trivial⟩
theorem b14x83 : Impossible14 t1090 := a14 u1090 [] trivial
theorem b14x84 : Impossible14 t1091 := a14 u1091 [t1091,t1282] ⟨b15x79,b15x80,trivial⟩
theorem b14x85 : Impossible14 t1092 := a14 u1092 [] trivial
theorem b14x86 : Impossible14 t1247 := a14 u1247 [] trivial
theorem b14x87 : Impossible14 t1248 := a14 u1248 [] trivial
theorem b14x88 : Impossible14 t975 := a14 u975 [] trivial
theorem b14x89 : Impossible14 t1093 := a14 u1093 [] trivial
theorem b14x90 : Impossible14 t1094 := a14 u1094 [] trivial
theorem b14x91 : Impossible14 t1095 := a14 u1095 [t1095] ⟨b15x81,trivial⟩
theorem b14x92 : Impossible14 t1096 := a14 u1096 [] trivial
theorem b14x93 : Impossible14 t1204 := a14 u1204 [t1204] ⟨b15x82,trivial⟩
theorem b14x94 : Impossible14 t1205 := a14 u1205 [] trivial
theorem b14x95 : Impossible14 t1097 := a14 u1097 [] trivial
theorem b14x96 : Impossible14 t1098 := a14 u1098 [] trivial
theorem b14x97 : Impossible14 t1249 := a14 u1249 [] trivial
theorem b14x98 : Impossible14 t1250 := a14 u1250 [] trivial
theorem b14x99 : Impossible14 t1099 := a14 u1099 [] trivial
theorem b14x100 : Impossible14 t1206 := a14 u1206 [] trivial
theorem b14x101 : Impossible14 t1251 := a14 u1251 [] trivial
theorem b14x102 : Impossible14 t1252 := a14 u1252 [] trivial
theorem b14x103 : Impossible14 t1207 := a14 u1207 [] trivial
theorem b14x104 : Impossible14 t1253 := a14 u1253 [] trivial
theorem b14x105 : Impossible14 t1254 := a14 u1254 [] trivial
theorem b14x106 : Impossible14 t1101 := a14 u1101 [] trivial
theorem b14x107 : Impossible14 t1102 := a14 u1102 [] trivial
theorem b14x108 : Impossible14 t1103 := a14 u1103 [] trivial
theorem b14x109 : Impossible14 t1208 := a14 u1208 [] trivial
theorem b14x110 : Impossible14 t1255 := a14 u1255 [] trivial
theorem b14x111 : Impossible14 t1117 := a14 u1117 [] trivial
theorem b14x112 : Impossible14 t1215 := a14 u1215 [] trivial
end OzanSearch.Flat

namespace OzanSearch.Flat
open ReplayData
abbrev Impossible13 (T : Finset ℕ) := ¬feasible 4481024 T
theorem a13 {T : Finset ℕ} (us : List ℕ) (C : List (Finset ℕ)) (h : rejectedAt 8962048 C) (c : entryCheck w l13 4481024 ⟨T,us,C⟩ = true := by decide +kernel) : Impossible13 T := directRow _ _ _ (by decide) (by decide +kernel) _ _ _ h c
theorem b13x0 : Impossible13 t814 := a13 u814 [] trivial
theorem b13x1 : Impossible13 t815 := a13 u815 [t815,t1223] ⟨b14x0,b14x8,trivial⟩
theorem b13x2 : Impossible13 t1024 := a13 u1024 [t1024,t1220] ⟨b14x1,b14x2,trivial⟩
theorem b13x3 : Impossible13 t1025 := a13 u1025 [t1025] ⟨b14x3,trivial⟩
theorem b13x4 : Impossible13 t1154 := a13 u1154 [t1154,t1221] ⟨b14x4,b14x5,trivial⟩
theorem b13x5 : Impossible13 t1155 := a13 u1155 [t1155,t1222] ⟨b14x6,b14x7,trivial⟩
theorem b13x6 : Impossible13 t934 := a13 u934 [t934,t1224] ⟨b14x9,b14x11,trivial⟩
theorem b13x7 : Impossible13 t1026 := a13 u1026 [t1026] ⟨b14x10,trivial⟩
theorem b13x8 : Impossible13 t1027 := a13 u1027 [] trivial
theorem b13x9 : Impossible13 t1028 := a13 u1028 [t1028] ⟨b14x12,trivial⟩
theorem b13x10 : Impossible13 t1029 := a13 u1029 [] trivial
theorem b13x11 : Impossible13 t1156 := a13 u1156 [t1156] ⟨b14x13,trivial⟩
theorem b13x12 : Impossible13 t1157 := a13 u1157 [] trivial
theorem b13x13 : Impossible13 t1158 := a13 u1158 [] trivial
theorem b13x14 : Impossible13 t1159 := a13 u1159 [] trivial
theorem b13x15 : Impossible13 t816 := a13 u816 [] trivial
theorem b13x16 : Impossible13 t935 := a13 u935 [t935,t1226] ⟨b14x14,b14x19,trivial⟩
theorem b13x17 : Impossible13 t936 := a13 u936 [t936,t1225] ⟨b14x15,b14x17,trivial⟩
theorem b13x18 : Impossible13 t1030 := a13 u1030 [t1030] ⟨b14x16,trivial⟩
theorem b13x19 : Impossible13 t1031 := a13 u1031 [t1031] ⟨b14x18,trivial⟩
theorem b13x20 : Impossible13 t937 := a13 u937 [t937,t1230] ⟨b14x20,b14x31,trivial⟩
theorem b13x21 : Impossible13 t1032 := a13 u1032 [t1032,t1227] ⟨b14x21,b14x23,trivial⟩
theorem b13x22 : Impossible13 t1033 := a13 u1033 [t1033] ⟨b14x22,trivial⟩
theorem b13x23 : Impossible13 t1034 := a13 u1034 [t1034] ⟨b14x24,trivial⟩
theorem b13x24 : Impossible13 t1160 := a13 u1160 [t1160] ⟨b14x25,trivial⟩
theorem b13x25 : Impossible13 t1161 := a13 u1161 [t1161] ⟨b14x26,trivial⟩
theorem b13x26 : Impossible13 t1162 := a13 u1162 [t1162,t1228] ⟨b14x27,b14x28,trivial⟩
theorem b13x27 : Impossible13 t1163 := a13 u1163 [t1163,t1229] ⟨b14x29,b14x30,trivial⟩
theorem b13x28 : Impossible13 t1035 := a13 u1035 [] trivial
theorem b13x29 : Impossible13 t1036 := a13 u1036 [t1036] ⟨b14x32,trivial⟩
theorem b13x30 : Impossible13 t1037 := a13 u1037 [] trivial
theorem b13x31 : Impossible13 t1164 := a13 u1164 [t1164] ⟨b14x33,trivial⟩
theorem b13x32 : Impossible13 t1165 := a13 u1165 [t1165] ⟨b14x34,trivial⟩
theorem b13x33 : Impossible13 t1166 := a13 u1166 [] trivial
theorem b13x34 : Impossible13 t1167 := a13 u1167 [] trivial
theorem b13x35 : Impossible13 t938 := a13 u938 [] trivial
theorem b13x36 : Impossible13 t1038 := a13 u1038 [] trivial
theorem b13x37 : Impossible13 t1040 := a13 u1040 [] trivial
theorem b13x38 : Impossible13 t818 := a13 u818 [] trivial
theorem b13x39 : Impossible13 t939 := a13 u939 [] trivial
theorem b13x40 : Impossible13 t940 := a13 u940 [t940] ⟨b14x35,trivial⟩
theorem b13x41 : Impossible13 t1168 := a13 u1168 [t1168] ⟨b14x36,trivial⟩
theorem b13x42 : Impossible13 t1169 := a13 u1169 [] trivial
theorem b13x43 : Impossible13 t941 := a13 u941 [] trivial
theorem b13x44 : Impossible13 t1042 := a13 u1042 [] trivial
theorem b13x45 : Impossible13 t1170 := a13 u1170 [] trivial
theorem b13x46 : Impossible13 t1171 := a13 u1171 [] trivial
theorem b13x47 : Impossible13 t1172 := a13 u1172 [] trivial
theorem b13x48 : Impossible13 t1173 := a13 u1173 [] trivial
theorem b13x49 : Impossible13 t1174 := a13 u1174 [] trivial
theorem b13x50 : Impossible13 t1175 := a13 u1175 [] trivial
theorem b13x51 : Impossible13 t1043 := a13 u1043 [] trivial
theorem b13x52 : Impossible13 t1176 := a13 u1176 [] trivial
theorem b13x53 : Impossible13 t1177 := a13 u1177 [] trivial
theorem b13x54 : Impossible13 t1178 := a13 u1178 [] trivial
theorem b13x55 : Impossible13 t1179 := a13 u1179 [] trivial
theorem b13x56 : Impossible13 t1180 := a13 u1180 [] trivial
theorem b13x57 : Impossible13 t1181 := a13 u1181 [] trivial
theorem b13x58 : Impossible13 t1182 := a13 u1182 [] trivial
theorem b13x59 : Impossible13 t943 := a13 u943 [] trivial
theorem b13x60 : Impossible13 t944 := a13 u944 [] trivial
theorem b13x61 : Impossible13 t1183 := a13 u1183 [] trivial
theorem b13x62 : Impossible13 t1184 := a13 u1184 [] trivial
theorem b13x63 : Impossible13 t1185 := a13 u1185 [] trivial
theorem b13x64 : Impossible13 t1186 := a13 u1186 [] trivial
theorem b13x65 : Impossible13 t1048 := a13 u1048 [] trivial
theorem b13x66 : Impossible13 t1187 := a13 u1187 [] trivial
theorem b13x67 : Impossible13 t1188 := a13 u1188 [] trivial
theorem b13x68 : Impossible13 t1189 := a13 u1189 [] trivial
theorem b13x69 : Impossible13 t1190 := a13 u1190 [] trivial
theorem b13x70 : Impossible13 t634 := a13 u634 [t634,t1236] ⟨b14x37,b14x51,trivial⟩
theorem b13x71 : Impossible13 t1071 := a13 u1071 [t1071] ⟨b14x38,trivial⟩
theorem b13x72 : Impossible13 t1191 := a13 u1191 [t1191] ⟨b14x39,trivial⟩
theorem b13x73 : Impossible13 t1192 := a13 u1192 [t1192] ⟨b14x40,trivial⟩
theorem b13x74 : Impossible13 t1072 := a13 u1072 [t1072,t1232] ⟨b14x41,b14x44,trivial⟩
theorem b13x75 : Impossible13 t1193 := a13 u1193 [t1193,t1231] ⟨b14x42,b14x43,trivial⟩
theorem b13x76 : Impossible13 t1194 := a13 u1194 [t1194,t1234] ⟨b14x45,b14x48,trivial⟩
theorem b13x77 : Impossible13 t1195 := a13 u1195 [t1195,t1233] ⟨b14x46,b14x47,trivial⟩
theorem b13x78 : Impossible13 t1196 := a13 u1196 [t1196,t1235] ⟨b14x49,b14x50,trivial⟩
theorem b13x79 : Impossible13 t853 := a13 u853 [] trivial
theorem b13x80 : Impossible13 t854 := a13 u854 [t854,t1242] ⟨b14x52,b14x67,trivial⟩
theorem b13x81 : Impossible13 t971 := a13 u971 [t971,t1237] ⟨b14x53,b14x54,trivial⟩
theorem b13x82 : Impossible13 t1073 := a13 u1073 [t1073] ⟨b14x55,trivial⟩
theorem b13x83 : Impossible13 t1074 := a13 u1074 [t1074] ⟨b14x56,trivial⟩
theorem b13x84 : Impossible13 t1197 := a13 u1197 [t1197] ⟨b14x57,trivial⟩
theorem b13x85 : Impossible13 t1075 := a13 u1075 [t1075,t1238] ⟨b14x58,b14x60,trivial⟩
theorem b13x86 : Impossible13 t1076 := a13 u1076 [t1076] ⟨b14x59,trivial⟩
theorem b13x87 : Impossible13 t1077 := a13 u1077 [t1077,t1240] ⟨b14x61,b14x64,trivial⟩
theorem b13x88 : Impossible13 t1198 := a13 u1198 [t1198,t1239] ⟨b14x62,b14x63,trivial⟩
theorem b13x89 : Impossible13 t1199 := a13 u1199 [t1199,t1241] ⟨b14x65,b14x66,trivial⟩
theorem b13x90 : Impossible13 t972 := a13 u972 [t972,t1244] ⟨b14x68,b14x73,trivial⟩
theorem b13x91 : Impossible13 t1078 := a13 u1078 [t1078] ⟨b14x69,trivial⟩
theorem b13x92 : Impossible13 t1079 := a13 u1079 [t1079] ⟨b14x70,trivial⟩
theorem b13x93 : Impossible13 t1080 := a13 u1080 [t1080,t1243] ⟨b14x71,b14x72,trivial⟩
theorem b13x94 : Impossible13 t1081 := a13 u1081 [] trivial
theorem b13x95 : Impossible13 t1082 := a13 u1082 [] trivial
theorem b13x96 : Impossible13 t1083 := a13 u1083 [t1083] ⟨b14x74,trivial⟩
theorem b13x97 : Impossible13 t1084 := a13 u1084 [t1084] ⟨b14x75,trivial⟩
theorem b13x98 : Impossible13 t1200 := a13 u1200 [t1200] ⟨b14x76,trivial⟩
theorem b13x99 : Impossible13 t1201 := a13 u1201 [] trivial
theorem b13x100 : Impossible13 t1085 := a13 u1085 [] trivial
theorem b13x101 : Impossible13 t1086 := a13 u1086 [] trivial
theorem b13x102 : Impossible13 t1087 := a13 u1087 [] trivial
theorem b13x103 : Impossible13 t1202 := a13 u1202 [] trivial
theorem b13x104 : Impossible13 t1203 := a13 u1203 [] trivial
theorem b13x105 : Impossible13 t855 := a13 u855 [] trivial
theorem b13x106 : Impossible13 t973 := a13 u973 [t973,t1248] ⟨b14x77,b14x87,trivial⟩
theorem b13x107 : Impossible13 t974 := a13 u974 [t974,t1246] ⟨b14x78,b14x82,trivial⟩
theorem b13x108 : Impossible13 t1088 := a13 u1088 [t1088] ⟨b14x79,trivial⟩
theorem b13x109 : Impossible13 t1089 := a13 u1089 [t1089,t1245] ⟨b14x80,b14x81,trivial⟩
theorem b13x110 : Impossible13 t1090 := a13 u1090 [t1090] ⟨b14x83,trivial⟩
theorem b13x111 : Impossible13 t1091 := a13 u1091 [t1091] ⟨b14x84,trivial⟩
theorem b13x112 : Impossible13 t1092 := a13 u1092 [t1092,t1247] ⟨b14x85,b14x86,trivial⟩
theorem b13x113 : Impossible13 t975 := a13 u975 [t975,t1254] ⟨b14x88,b14x105,trivial⟩
theorem b13x114 : Impossible13 t1093 := a13 u1093 [t1093] ⟨b14x89,trivial⟩
theorem b13x115 : Impossible13 t1094 := a13 u1094 [t1094] ⟨b14x90,trivial⟩
theorem b13x116 : Impossible13 t1095 := a13 u1095 [t1095] ⟨b14x91,trivial⟩
theorem b13x117 : Impossible13 t1096 := a13 u1096 [t1096] ⟨b14x92,trivial⟩
theorem b13x118 : Impossible13 t1204 := a13 u1204 [t1204] ⟨b14x93,trivial⟩
theorem b13x119 : Impossible13 t1205 := a13 u1205 [t1205] ⟨b14x94,trivial⟩
theorem b13x120 : Impossible13 t1097 := a13 u1097 [t1097,t1250] ⟨b14x95,b14x98,trivial⟩
theorem b13x121 : Impossible13 t1098 := a13 u1098 [t1098,t1249] ⟨b14x96,b14x97,trivial⟩
theorem b13x122 : Impossible13 t1099 := a13 u1099 [t1099,t1252] ⟨b14x99,b14x102,trivial⟩
theorem b13x123 : Impossible13 t1206 := a13 u1206 [t1206,t1251] ⟨b14x100,b14x101,trivial⟩
theorem b13x124 : Impossible13 t1207 := a13 u1207 [t1207,t1253] ⟨b14x103,b14x104,trivial⟩
theorem b13x125 : Impossible13 t1100 := a13 u1100 [] trivial
theorem b13x126 : Impossible13 t1101 := a13 u1101 [t1101] ⟨b14x106,trivial⟩
theorem b13x127 : Impossible13 t1102 := a13 u1102 [t1102] ⟨b14x107,trivial⟩
theorem b13x128 : Impossible13 t1103 := a13 u1103 [t1103] ⟨b14x108,trivial⟩
theorem b13x129 : Impossible13 t1208 := a13 u1208 [t1208] ⟨b14x109,trivial⟩
theorem b13x130 : Impossible13 t1209 := a13 u1209 [] trivial
theorem b13x131 : Impossible13 t1104 := a13 u1104 [] trivial
theorem b13x132 : Impossible13 t1105 := a13 u1105 [t1255] ⟨b14x110,trivial⟩
theorem b13x133 : Impossible13 t1106 := a13 u1106 [] trivial
theorem b13x134 : Impossible13 t1210 := a13 u1210 [] trivial
theorem b13x135 : Impossible13 t1211 := a13 u1211 [] trivial
theorem b13x136 : Impossible13 t976 := a13 u976 [] trivial
theorem b13x137 : Impossible13 t1107 := a13 u1107 [] trivial
theorem b13x138 : Impossible13 t1108 := a13 u1108 [] trivial
theorem b13x139 : Impossible13 t1109 := a13 u1109 [] trivial
theorem b13x140 : Impossible13 t1112 := a13 u1112 [] trivial
theorem b13x141 : Impossible13 t1113 := a13 u1113 [] trivial
theorem b13x142 : Impossible13 t977 := a13 u977 [] trivial
theorem b13x143 : Impossible13 t978 := a13 u978 [] trivial
theorem b13x144 : Impossible13 t1117 := a13 u1117 [t1117] ⟨b14x111,trivial⟩
theorem b13x145 : Impossible13 t1118 := a13 u1118 [] trivial
theorem b13x146 : Impossible13 t979 := a13 u979 [] trivial
theorem b13x147 : Impossible13 t1119 := a13 u1119 [] trivial
theorem b13x148 : Impossible13 t1120 := a13 u1120 [] trivial
theorem b13x149 : Impossible13 t1212 := a13 u1212 [] trivial
theorem b13x150 : Impossible13 t1121 := a13 u1121 [] trivial
theorem b13x151 : Impossible13 t1213 := a13 u1213 [] trivial
theorem b13x152 : Impossible13 t1122 := a13 u1122 [] trivial
theorem b13x153 : Impossible13 t1123 := a13 u1123 [] trivial
theorem b13x154 : Impossible13 t1214 := a13 u1214 [] trivial
theorem b13x155 : Impossible13 t1129 := a13 u1129 [] trivial
theorem b13x156 : Impossible13 t873 := a13 u873 [] trivial
theorem b13x157 : Impossible13 t1001 := a13 u1001 [] trivial
theorem b13x158 : Impossible13 t1140 := a13 u1140 [] trivial
theorem b13x159 : Impossible13 t1215 := a13 u1215 [t1215] ⟨b14x112,trivial⟩
theorem b13x160 : Impossible13 t1216 := a13 u1216 [] trivial
theorem b13x161 : Impossible13 t1141 := a13 u1141 [] trivial
theorem b13x162 : Impossible13 t1217 := a13 u1217 [] trivial
theorem b13x163 : Impossible13 t1218 := a13 u1218 [] trivial
theorem b13x164 : Impossible13 t1143 := a13 u1143 [] trivial
theorem b13x165 : Impossible13 t1219 := a13 u1219 [] trivial
end OzanSearch.Flat

namespace OzanSearch.Flat
open ReplayData
abbrev Impossible12 (T : Finset ℕ) := ¬feasible 2240512 T
theorem a12 {T : Finset ℕ} (us : List ℕ) (C : List (Finset ℕ)) (h : rejectedAt 4481024 C) (c : entryCheck w l12 2240512 ⟨T,us,C⟩ = true := by decide +kernel) : Impossible12 T := directRow _ _ _ (by decide) (by decide +kernel) _ _ _ h c
theorem b12x0 : Impossible12 t503 := a12 u503 [] trivial
theorem b12x1 : Impossible12 t814 := a12 u814 [t814,t1158,t1159] ⟨b13x0,b13x13,b13x14,trivial⟩
theorem b12x2 : Impossible12 t815 := a12 u815 [t815,t1154,t1155] ⟨b13x1,b13x4,b13x5,trivial⟩
theorem b12x3 : Impossible12 t1024 := a12 u1024 [t1024] ⟨b13x2,trivial⟩
theorem b12x4 : Impossible12 t1025 := a12 u1025 [t1025] ⟨b13x3,trivial⟩
theorem b12x5 : Impossible12 t934 := a12 u934 [t934] ⟨b13x6,trivial⟩
theorem b12x6 : Impossible12 t1026 := a12 u1026 [t1026] ⟨b13x7,trivial⟩
theorem b12x7 : Impossible12 t1027 := a12 u1027 [t1027] ⟨b13x8,trivial⟩
theorem b12x8 : Impossible12 t1028 := a12 u1028 [t1028] ⟨b13x9,trivial⟩
theorem b12x9 : Impossible12 t1029 := a12 u1029 [t1029,t1156,t1157] ⟨b13x10,b13x11,b13x12,trivial⟩
theorem b12x10 : Impossible12 t816 := a12 u816 [t816,t1166,t1167] ⟨b13x15,b13x33,b13x34,trivial⟩
theorem b12x11 : Impossible12 t935 := a12 u935 [t935] ⟨b13x16,trivial⟩
theorem b12x12 : Impossible12 t936 := a12 u936 [t936] ⟨b13x17,trivial⟩
theorem b12x13 : Impossible12 t1030 := a12 u1030 [t1030] ⟨b13x18,trivial⟩
theorem b12x14 : Impossible12 t1031 := a12 u1031 [t1031] ⟨b13x19,trivial⟩
theorem b12x15 : Impossible12 t937 := a12 u937 [t937,t1162,t1163] ⟨b13x20,b13x26,b13x27,trivial⟩
theorem b12x16 : Impossible12 t1032 := a12 u1032 [t1032] ⟨b13x21,trivial⟩
theorem b12x17 : Impossible12 t1033 := a12 u1033 [t1033] ⟨b13x22,trivial⟩
theorem b12x18 : Impossible12 t1034 := a12 u1034 [t1034,t1160,t1161] ⟨b13x23,b13x24,b13x25,trivial⟩
theorem b12x19 : Impossible12 t1035 := a12 u1035 [t1035] ⟨b13x28,trivial⟩
theorem b12x20 : Impossible12 t1036 := a12 u1036 [t1036] ⟨b13x29,trivial⟩
theorem b12x21 : Impossible12 t1037 := a12 u1037 [t1037,t1164,t1165] ⟨b13x30,b13x31,b13x32,trivial⟩
theorem b12x22 : Impossible12 t938 := a12 u938 [t938] ⟨b13x35,trivial⟩
theorem b12x23 : Impossible12 t1038 := a12 u1038 [t1038] ⟨b13x36,trivial⟩
theorem b12x24 : Impossible12 t1039 := a12 u1039 [] trivial
theorem b12x25 : Impossible12 t1040 := a12 u1040 [t1040] ⟨b13x37,trivial⟩
theorem b12x26 : Impossible12 t1041 := a12 u1041 [] trivial
theorem b12x27 : Impossible12 t755 := a12 u755 [] trivial
theorem b12x28 : Impossible12 t817 := a12 u817 [] trivial
theorem b12x29 : Impossible12 t818 := a12 u818 [t818,t1177,t1178,t1179,t1180,t1181] ⟨b13x38,b13x53,b13x54,b13x55,b13x56,b13x57,trivial⟩
theorem b12x30 : Impossible12 t939 := a12 u939 [t939,t1169] ⟨b13x39,b13x42,trivial⟩
theorem b12x31 : Impossible12 t940 := a12 u940 [t940,t1168] ⟨b13x40,b13x41,trivial⟩
theorem b12x32 : Impossible12 t941 := a12 u941 [t941,t1171,t1172,t1173,t1174,t1175] ⟨b13x43,b13x46,b13x47,b13x48,b13x49,b13x50,trivial⟩
theorem b12x33 : Impossible12 t1042 := a12 u1042 [t1042,t1170] ⟨b13x44,b13x45,trivial⟩
theorem b12x34 : Impossible12 t1043 := a12 u1043 [t1043,t1176] ⟨b13x51,b13x52,trivial⟩
theorem b12x35 : Impossible12 t942 := a12 u942 [t1182] ⟨b13x58,trivial⟩
theorem b12x36 : Impossible12 t1044 := a12 u1044 [] trivial
theorem b12x37 : Impossible12 t819 := a12 u819 [] trivial
theorem b12x38 : Impossible12 t943 := a12 u943 [t943,t1184] ⟨b13x59,b13x62,trivial⟩
theorem b12x39 : Impossible12 t944 := a12 u944 [t944,t1183] ⟨b13x60,b13x61,trivial⟩
theorem b12x40 : Impossible12 t945 := a12 u945 [t1186] ⟨b13x64,trivial⟩
theorem b12x41 : Impossible12 t1045 := a12 u1045 [t1185] ⟨b13x63,trivial⟩
theorem b12x42 : Impossible12 t1046 := a12 u1046 [] trivial
theorem b12x43 : Impossible12 t946 := a12 u946 [] trivial
theorem b12x44 : Impossible12 t1047 := a12 u1047 [] trivial
theorem b12x45 : Impossible12 t820 := a12 u820 [] trivial
theorem b12x46 : Impossible12 t821 := a12 u821 [] trivial
theorem b12x47 : Impossible12 t947 := a12 u947 [] trivial
theorem b12x48 : Impossible12 t948 := a12 u948 [t1190] ⟨b13x69,trivial⟩
theorem b12x49 : Impossible12 t1048 := a12 u1048 [t1048,t1187,t1188,t1189] ⟨b13x65,b13x66,b13x67,b13x68,trivial⟩
theorem b12x50 : Impossible12 t1049 := a12 u1049 [] trivial
theorem b12x51 : Impossible12 t949 := a12 u949 [] trivial
theorem b12x52 : Impossible12 t1050 := a12 u1050 [] trivial
theorem b12x53 : Impossible12 t1051 := a12 u1051 [] trivial
theorem b12x54 : Impossible12 t1052 := a12 u1052 [] trivial
theorem b12x55 : Impossible12 t1053 := a12 u1053 [] trivial
theorem b12x56 : Impossible12 t1054 := a12 u1054 [] trivial
theorem b12x57 : Impossible12 t1055 := a12 u1055 [] trivial
theorem b12x58 : Impossible12 t950 := a12 u950 [] trivial
theorem b12x59 : Impossible12 t1056 := a12 u1056 [] trivial
theorem b12x60 : Impossible12 t1057 := a12 u1057 [] trivial
theorem b12x61 : Impossible12 t822 := a12 u822 [] trivial
theorem b12x62 : Impossible12 t951 := a12 u951 [] trivial
theorem b12x63 : Impossible12 t952 := a12 u952 [] trivial
theorem b12x64 : Impossible12 t1058 := a12 u1058 [] trivial
theorem b12x65 : Impossible12 t1059 := a12 u1059 [] trivial
theorem b12x66 : Impossible12 t1060 := a12 u1060 [] trivial
theorem b12x67 : Impossible12 t1061 := a12 u1061 [] trivial
theorem b12x68 : Impossible12 t953 := a12 u953 [] trivial
theorem b12x69 : Impossible12 t1062 := a12 u1062 [] trivial
theorem b12x70 : Impossible12 t1063 := a12 u1063 [] trivial
theorem b12x71 : Impossible12 t1064 := a12 u1064 [] trivial
theorem b12x72 : Impossible12 t1065 := a12 u1065 [] trivial
theorem b12x73 : Impossible12 t1066 := a12 u1066 [] trivial
theorem b12x74 : Impossible12 t1067 := a12 u1067 [] trivial
theorem b12x75 : Impossible12 t1068 := a12 u1068 [] trivial
theorem b12x76 : Impossible12 t1069 := a12 u1069 [] trivial
theorem b12x77 : Impossible12 t1070 := a12 u1070 [] trivial
theorem b12x78 : Impossible12 t634 := a12 u634 [t634,t1194,t1195,t1196] ⟨b13x70,b13x76,b13x77,b13x78,trivial⟩
theorem b12x79 : Impossible12 t1071 := a12 u1071 [t1071,t1191,t1192] ⟨b13x71,b13x72,b13x73,trivial⟩
theorem b12x80 : Impossible12 t1072 := a12 u1072 [t1072,t1193] ⟨b13x74,b13x75,trivial⟩
theorem b12x81 : Impossible12 t784 := a12 u784 [] trivial
theorem b12x82 : Impossible12 t853 := a12 u853 [t853,t1203] ⟨b13x79,b13x104,trivial⟩
theorem b12x83 : Impossible12 t854 := a12 u854 [t854,t1199] ⟨b13x80,b13x89,trivial⟩
theorem b12x84 : Impossible12 t971 := a12 u971 [t971] ⟨b13x81,trivial⟩
theorem b12x85 : Impossible12 t1073 := a12 u1073 [t1073,t1197] ⟨b13x82,b13x84,trivial⟩
theorem b12x86 : Impossible12 t1074 := a12 u1074 [t1074] ⟨b13x83,trivial⟩
theorem b12x87 : Impossible12 t1075 := a12 u1075 [t1075] ⟨b13x85,trivial⟩
theorem b12x88 : Impossible12 t1076 := a12 u1076 [t1076] ⟨b13x86,trivial⟩
theorem b12x89 : Impossible12 t1077 := a12 u1077 [t1077,t1198] ⟨b13x87,b13x88,trivial⟩
theorem b12x90 : Impossible12 t972 := a12 u972 [t972] ⟨b13x90,trivial⟩
theorem b12x91 : Impossible12 t1078 := a12 u1078 [t1078] ⟨b13x91,trivial⟩
theorem b12x92 : Impossible12 t1079 := a12 u1079 [t1079] ⟨b13x92,trivial⟩
theorem b12x93 : Impossible12 t1080 := a12 u1080 [t1080] ⟨b13x93,trivial⟩
theorem b12x94 : Impossible12 t1081 := a12 u1081 [t1081,t1201] ⟨b13x94,b13x99,trivial⟩
theorem b12x95 : Impossible12 t1082 := a12 u1082 [t1082] ⟨b13x95,trivial⟩
theorem b12x96 : Impossible12 t1083 := a12 u1083 [t1083] ⟨b13x96,trivial⟩
theorem b12x97 : Impossible12 t1084 := a12 u1084 [t1084,t1200] ⟨b13x97,b13x98,trivial⟩
theorem b12x98 : Impossible12 t1085 := a12 u1085 [t1085] ⟨b13x100,trivial⟩
theorem b12x99 : Impossible12 t1086 := a12 u1086 [t1086] ⟨b13x101,trivial⟩
theorem b12x100 : Impossible12 t1087 := a12 u1087 [t1087,t1202] ⟨b13x102,b13x103,trivial⟩
theorem b12x101 : Impossible12 t855 := a12 u855 [t855,t1211] ⟨b13x105,b13x135,trivial⟩
theorem b12x102 : Impossible12 t973 := a12 u973 [t973] ⟨b13x106,trivial⟩
theorem b12x103 : Impossible12 t974 := a12 u974 [t974] ⟨b13x107,trivial⟩
theorem b12x104 : Impossible12 t1088 := a12 u1088 [t1088] ⟨b13x108,trivial⟩
theorem b12x105 : Impossible12 t1089 := a12 u1089 [t1089] ⟨b13x109,trivial⟩
theorem b12x106 : Impossible12 t1090 := a12 u1090 [t1090] ⟨b13x110,trivial⟩
theorem b12x107 : Impossible12 t1091 := a12 u1091 [t1091] ⟨b13x111,trivial⟩
theorem b12x108 : Impossible12 t1092 := a12 u1092 [t1092] ⟨b13x112,trivial⟩
theorem b12x109 : Impossible12 t975 := a12 u975 [t975,t1207] ⟨b13x113,b13x124,trivial⟩
theorem b12x110 : Impossible12 t1093 := a12 u1093 [t1093,t1205] ⟨b13x114,b13x119,trivial⟩
theorem b12x111 : Impossible12 t1094 := a12 u1094 [t1094] ⟨b13x115,trivial⟩
theorem b12x112 : Impossible12 t1095 := a12 u1095 [t1095] ⟨b13x116,trivial⟩
theorem b12x113 : Impossible12 t1096 := a12 u1096 [t1096,t1204] ⟨b13x117,b13x118,trivial⟩
theorem b12x114 : Impossible12 t1097 := a12 u1097 [t1097] ⟨b13x120,trivial⟩
theorem b12x115 : Impossible12 t1098 := a12 u1098 [t1098] ⟨b13x121,trivial⟩
theorem b12x116 : Impossible12 t1099 := a12 u1099 [t1099,t1206] ⟨b13x122,b13x123,trivial⟩
theorem b12x117 : Impossible12 t1100 := a12 u1100 [t1100,t1209] ⟨b13x125,b13x130,trivial⟩
theorem b12x118 : Impossible12 t1101 := a12 u1101 [t1101] ⟨b13x126,trivial⟩
theorem b12x119 : Impossible12 t1102 := a12 u1102 [t1102] ⟨b13x127,trivial⟩
theorem b12x120 : Impossible12 t1103 := a12 u1103 [t1103,t1208] ⟨b13x128,b13x129,trivial⟩
theorem b12x121 : Impossible12 t1104 := a12 u1104 [t1104] ⟨b13x131,trivial⟩
theorem b12x122 : Impossible12 t1105 := a12 u1105 [t1105] ⟨b13x132,trivial⟩
theorem b12x123 : Impossible12 t1106 := a12 u1106 [t1106,t1210] ⟨b13x133,b13x134,trivial⟩
theorem b12x124 : Impossible12 t976 := a12 u976 [t976] ⟨b13x136,trivial⟩
theorem b12x125 : Impossible12 t1107 := a12 u1107 [t1107] ⟨b13x137,trivial⟩
theorem b12x126 : Impossible12 t1108 := a12 u1108 [t1108] ⟨b13x138,trivial⟩
theorem b12x127 : Impossible12 t1109 := a12 u1109 [t1109] ⟨b13x139,trivial⟩
theorem b12x128 : Impossible12 t1110 := a12 u1110 [] trivial
theorem b12x129 : Impossible12 t1111 := a12 u1111 [] trivial
theorem b12x130 : Impossible12 t1112 := a12 u1112 [t1112] ⟨b13x140,trivial⟩
theorem b12x131 : Impossible12 t1113 := a12 u1113 [t1113] ⟨b13x141,trivial⟩
theorem b12x132 : Impossible12 t1114 := a12 u1114 [] trivial
theorem b12x133 : Impossible12 t1115 := a12 u1115 [] trivial
theorem b12x134 : Impossible12 t1116 := a12 u1116 [] trivial
theorem b12x135 : Impossible12 t856 := a12 u856 [] trivial
theorem b12x136 : Impossible12 t857 := a12 u857 [] trivial
theorem b12x137 : Impossible12 t977 := a12 u977 [t977] ⟨b13x142,trivial⟩
theorem b12x138 : Impossible12 t978 := a12 u978 [t978] ⟨b13x143,trivial⟩
theorem b12x139 : Impossible12 t1117 := a12 u1117 [t1117] ⟨b13x144,trivial⟩
theorem b12x140 : Impossible12 t1118 := a12 u1118 [t1118] ⟨b13x145,trivial⟩
theorem b12x141 : Impossible12 t979 := a12 u979 [t979,t1213] ⟨b13x146,b13x151,trivial⟩
theorem b12x142 : Impossible12 t1119 := a12 u1119 [t1119,t1212] ⟨b13x147,b13x149,trivial⟩
theorem b12x143 : Impossible12 t1120 := a12 u1120 [t1120] ⟨b13x148,trivial⟩
theorem b12x144 : Impossible12 t1121 := a12 u1121 [t1121] ⟨b13x150,trivial⟩
theorem b12x145 : Impossible12 t1122 := a12 u1122 [t1122,t1214] ⟨b13x152,b13x154,trivial⟩
theorem b12x146 : Impossible12 t1123 := a12 u1123 [t1123] ⟨b13x153,trivial⟩
theorem b12x147 : Impossible12 t1124 := a12 u1124 [] trivial
theorem b12x148 : Impossible12 t980 := a12 u980 [] trivial
theorem b12x149 : Impossible12 t1125 := a12 u1125 [] trivial
theorem b12x150 : Impossible12 t1126 := a12 u1126 [] trivial
theorem b12x151 : Impossible12 t1127 := a12 u1127 [] trivial
theorem b12x152 : Impossible12 t1128 := a12 u1128 [] trivial
theorem b12x153 : Impossible12 t858 := a12 u858 [] trivial
theorem b12x154 : Impossible12 t981 := a12 u981 [] trivial
theorem b12x155 : Impossible12 t982 := a12 u982 [] trivial
theorem b12x156 : Impossible12 t1129 := a12 u1129 [t1129] ⟨b13x155,trivial⟩
theorem b12x157 : Impossible12 t1130 := a12 u1130 [] trivial
theorem b12x158 : Impossible12 t983 := a12 u983 [] trivial
theorem b12x159 : Impossible12 t1131 := a12 u1131 [] trivial
theorem b12x160 : Impossible12 t1132 := a12 u1132 [] trivial
theorem b12x161 : Impossible12 t1133 := a12 u1133 [] trivial
theorem b12x162 : Impossible12 t1134 := a12 u1134 [] trivial
theorem b12x163 : Impossible12 t1135 := a12 u1135 [] trivial
theorem b12x164 : Impossible12 t1136 := a12 u1136 [] trivial
theorem b12x165 : Impossible12 t984 := a12 u984 [] trivial
theorem b12x166 : Impossible12 t1137 := a12 u1137 [] trivial
theorem b12x167 : Impossible12 t1138 := a12 u1138 [] trivial
theorem b12x168 : Impossible12 t1139 := a12 u1139 [] trivial
theorem b12x169 : Impossible12 t871 := a12 u871 [] trivial
theorem b12x170 : Impossible12 t872 := a12 u872 [] trivial
theorem b12x171 : Impossible12 t873 := a12 u873 [t873,t1218] ⟨b13x156,b13x163,trivial⟩
theorem b12x172 : Impossible12 t1001 := a12 u1001 [t1001,t1216] ⟨b13x157,b13x160,trivial⟩
theorem b12x173 : Impossible12 t1140 := a12 u1140 [t1140,t1215] ⟨b13x158,b13x159,trivial⟩
theorem b12x174 : Impossible12 t1141 := a12 u1141 [t1141,t1217] ⟨b13x161,b13x162,trivial⟩
theorem b12x175 : Impossible12 t1142 := a12 u1142 [] trivial
theorem b12x176 : Impossible12 t874 := a12 u874 [] trivial
theorem b12x177 : Impossible12 t1002 := a12 u1002 [] trivial
theorem b12x178 : Impossible12 t1143 := a12 u1143 [t1143,t1219] ⟨b13x164,b13x165,trivial⟩
theorem b12x179 : Impossible12 t1144 := a12 u1144 [] trivial
theorem b12x180 : Impossible12 t1145 := a12 u1145 [] trivial
theorem b12x181 : Impossible12 t876 := a12 u876 [] trivial
theorem b12x182 : Impossible12 t1003 := a12 u1003 [] trivial
theorem b12x183 : Impossible12 t1146 := a12 u1146 [] trivial
theorem b12x184 : Impossible12 t1147 := a12 u1147 [] trivial
theorem b12x185 : Impossible12 t1148 := a12 u1148 [] trivial
theorem b12x186 : Impossible12 t877 := a12 u877 [] trivial
theorem b12x187 : Impossible12 t1004 := a12 u1004 [] trivial
theorem b12x188 : Impossible12 t1149 := a12 u1149 [] trivial
theorem b12x189 : Impossible12 t1150 := a12 u1150 [] trivial
theorem b12x190 : Impossible12 t907 := a12 u907 [] trivial
theorem b12x191 : Impossible12 t1018 := a12 u1018 [] trivial
theorem b12x192 : Impossible12 t1151 := a12 u1151 [] trivial
theorem b12x193 : Impossible12 t1152 := a12 u1152 [] trivial
theorem b12x194 : Impossible12 t1153 := a12 u1153 [] trivial
end OzanSearch.Flat

namespace OzanSearch.Flat
open ReplayData
abbrev Impossible11 (T : Finset ℕ) := ¬feasible 1120256 T
theorem a11 {T : Finset ℕ} (us : List ℕ) (C : List (Finset ℕ)) (h : rejectedAt 2240512 C) (c : entryCheck w l11 1120256 ⟨T,us,C⟩ = true := by decide +kernel) : Impossible11 T := directRow _ _ _ (by decide) (by decide +kernel) _ _ _ h c
theorem b11x0 : Impossible11 t503 := a11 u503 [t503,t1039,t1040,t1041] ⟨b12x0,b12x24,b12x25,b12x26,trivial⟩
theorem b11x1 : Impossible11 t814 := a11 u814 [t814,t1027,t1028,t1029] ⟨b12x1,b12x7,b12x8,b12x9,trivial⟩
theorem b11x2 : Impossible11 t815 := a11 u815 [t815,t1024,t1025] ⟨b12x2,b12x3,b12x4,trivial⟩
theorem b11x3 : Impossible11 t934 := a11 u934 [t934,t1026] ⟨b12x5,b12x6,trivial⟩
theorem b11x4 : Impossible11 t816 := a11 u816 [t816,t1035,t1036,t1037] ⟨b12x10,b12x19,b12x20,b12x21,trivial⟩
theorem b11x5 : Impossible11 t935 := a11 u935 [t935,t1031] ⟨b12x11,b12x14,trivial⟩
theorem b11x6 : Impossible11 t936 := a11 u936 [t936,t1030] ⟨b12x12,b12x13,trivial⟩
theorem b11x7 : Impossible11 t937 := a11 u937 [t937,t1032,t1033,t1034] ⟨b12x15,b12x16,b12x17,b12x18,trivial⟩
theorem b11x8 : Impossible11 t938 := a11 u938 [t938,t1038] ⟨b12x22,b12x23,trivial⟩
theorem b11x9 : Impossible11 t621 := a11 u621 [] trivial
theorem b11x10 : Impossible11 t755 := a11 u755 [t755,t1047] ⟨b12x27,b12x44,trivial⟩
theorem b11x11 : Impossible11 t817 := a11 u817 [t817,t1044] ⟨b12x28,b12x36,trivial⟩
theorem b11x12 : Impossible11 t818 := a11 u818 [t818,t1043] ⟨b12x29,b12x34,trivial⟩
theorem b11x13 : Impossible11 t939 := a11 u939 [t939] ⟨b12x30,trivial⟩
theorem b11x14 : Impossible11 t940 := a11 u940 [t940] ⟨b12x31,trivial⟩
theorem b11x15 : Impossible11 t941 := a11 u941 [t941,t1042] ⟨b12x32,b12x33,trivial⟩
theorem b11x16 : Impossible11 t942 := a11 u942 [t942] ⟨b12x35,trivial⟩
theorem b11x17 : Impossible11 t819 := a11 u819 [t819,t1046] ⟨b12x37,b12x42,trivial⟩
theorem b11x18 : Impossible11 t943 := a11 u943 [t943] ⟨b12x38,trivial⟩
theorem b11x19 : Impossible11 t944 := a11 u944 [t944] ⟨b12x39,trivial⟩
theorem b11x20 : Impossible11 t945 := a11 u945 [t945,t1045] ⟨b12x40,b12x41,trivial⟩
theorem b11x21 : Impossible11 t946 := a11 u946 [t946] ⟨b12x43,trivial⟩
theorem b11x22 : Impossible11 t820 := a11 u820 [t820,t1057] ⟨b12x45,b12x60,trivial⟩
theorem b11x23 : Impossible11 t821 := a11 u821 [t821,t1053,t1054,t1055] ⟨b12x46,b12x55,b12x56,b12x57,trivial⟩
theorem b11x24 : Impossible11 t947 := a11 u947 [t947,t1049] ⟨b12x47,b12x50,trivial⟩
theorem b11x25 : Impossible11 t948 := a11 u948 [t948,t1048] ⟨b12x48,b12x49,trivial⟩
theorem b11x26 : Impossible11 t949 := a11 u949 [t949,t1050,t1051,t1052] ⟨b12x51,b12x52,b12x53,b12x54,trivial⟩
theorem b11x27 : Impossible11 t950 := a11 u950 [t950,t1056] ⟨b12x58,b12x59,trivial⟩
theorem b11x28 : Impossible11 t822 := a11 u822 [t822,t1067,t1068,t1069,t1070] ⟨b12x61,b12x74,b12x75,b12x76,b12x77,trivial⟩
theorem b11x29 : Impossible11 t951 := a11 u951 [t951,t1060,t1061] ⟨b12x62,b12x66,b12x67,trivial⟩
theorem b11x30 : Impossible11 t952 := a11 u952 [t952,t1058,t1059] ⟨b12x63,b12x64,b12x65,trivial⟩
theorem b11x31 : Impossible11 t953 := a11 u953 [t953,t1062,t1063,t1064,t1065,t1066] ⟨b12x68,b12x69,b12x70,b12x71,b12x72,b12x73,trivial⟩
theorem b11x32 : Impossible11 t954 := a11 u954 [] trivial
theorem b11x33 : Impossible11 t756 := a11 u756 [] trivial
theorem b11x34 : Impossible11 t823 := a11 u823 [] trivial
theorem b11x35 : Impossible11 t824 := a11 u824 [] trivial
theorem b11x36 : Impossible11 t955 := a11 u955 [] trivial
theorem b11x37 : Impossible11 t956 := a11 u956 [] trivial
theorem b11x38 : Impossible11 t957 := a11 u957 [] trivial
theorem b11x39 : Impossible11 t958 := a11 u958 [] trivial
theorem b11x40 : Impossible11 t825 := a11 u825 [] trivial
theorem b11x41 : Impossible11 t959 := a11 u959 [] trivial
theorem b11x42 : Impossible11 t960 := a11 u960 [] trivial
theorem b11x43 : Impossible11 t961 := a11 u961 [] trivial
theorem b11x44 : Impossible11 t962 := a11 u962 [] trivial
theorem b11x45 : Impossible11 t826 := a11 u826 [] trivial
theorem b11x46 : Impossible11 t827 := a11 u827 [] trivial
theorem b11x47 : Impossible11 t963 := a11 u963 [] trivial
theorem b11x48 : Impossible11 t964 := a11 u964 [] trivial
theorem b11x49 : Impossible11 t965 := a11 u965 [] trivial
theorem b11x50 : Impossible11 t966 := a11 u966 [] trivial
theorem b11x51 : Impossible11 t828 := a11 u828 [] trivial
theorem b11x52 : Impossible11 t967 := a11 u967 [] trivial
theorem b11x53 : Impossible11 t968 := a11 u968 [] trivial
theorem b11x54 : Impossible11 t969 := a11 u969 [] trivial
theorem b11x55 : Impossible11 t970 := a11 u970 [] trivial
theorem b11x56 : Impossible11 t510 := a11 u510 [t1138] ⟨b12x167,trivial⟩
theorem b11x57 : Impossible11 t634 := a11 u634 [t634,t1071,t1072] ⟨b12x78,b12x79,b12x80,trivial⟩
theorem b11x58 : Impossible11 t784 := a11 u784 [t784,t1110,t1111,t1112,t1113,t1114,t1115,t1116] ⟨b12x81,b12x128,b12x129,b12x130,b12x131,b12x132,b12x133,b12x134,trivial⟩
theorem b11x59 : Impossible11 t853 := a11 u853 [t853,t1081,t1082,t1083,t1084,t1085,t1086,t1087] ⟨b12x82,b12x94,b12x95,b12x96,b12x97,b12x98,b12x99,b12x100,trivial⟩
theorem b11x60 : Impossible11 t854 := a11 u854 [t854,t1073,t1074,t1075,t1076,t1077] ⟨b12x83,b12x85,b12x86,b12x87,b12x88,b12x89,trivial⟩
theorem b11x61 : Impossible11 t971 := a11 u971 [t971] ⟨b12x84,trivial⟩
theorem b11x62 : Impossible11 t972 := a11 u972 [t972,t1078,t1079,t1080] ⟨b12x90,b12x91,b12x92,b12x93,trivial⟩
theorem b11x63 : Impossible11 t855 := a11 u855 [t855,t1100,t1101,t1102,t1103,t1104,t1105,t1106] ⟨b12x101,b12x117,b12x118,b12x119,b12x120,b12x121,b12x122,b12x123,trivial⟩
theorem b11x64 : Impossible11 t973 := a11 u973 [t973,t1090,t1091,t1092] ⟨b12x102,b12x106,b12x107,b12x108,trivial⟩
theorem b11x65 : Impossible11 t974 := a11 u974 [t974,t1088,t1089] ⟨b12x103,b12x104,b12x105,trivial⟩
theorem b11x66 : Impossible11 t975 := a11 u975 [t975,t1093,t1094,t1095,t1096,t1097,t1098,t1099] ⟨b12x109,b12x110,b12x111,b12x112,b12x113,b12x114,b12x115,b12x116,trivial⟩
theorem b11x67 : Impossible11 t976 := a11 u976 [t976,t1107,t1108,t1109] ⟨b12x124,b12x125,b12x126,b12x127,trivial⟩
theorem b11x68 : Impossible11 t856 := a11 u856 [t856,t1126,t1127,t1128] ⟨b12x135,b12x150,b12x151,b12x152,trivial⟩
theorem b11x69 : Impossible11 t857 := a11 u857 [t857,t1122,t1123,t1124] ⟨b12x136,b12x145,b12x146,b12x147,trivial⟩
theorem b11x70 : Impossible11 t977 := a11 u977 [t977,t1118] ⟨b12x137,b12x140,trivial⟩
theorem b11x71 : Impossible11 t978 := a11 u978 [t978,t1117] ⟨b12x138,b12x139,trivial⟩
theorem b11x72 : Impossible11 t979 := a11 u979 [t979,t1119,t1120,t1121] ⟨b12x141,b12x142,b12x143,b12x144,trivial⟩
theorem b11x73 : Impossible11 t980 := a11 u980 [t980,t1125] ⟨b12x148,b12x149,trivial⟩
theorem b11x74 : Impossible11 t858 := a11 u858 [t858,t1134,t1135,t1136] ⟨b12x153,b12x162,b12x163,b12x164,trivial⟩
theorem b11x75 : Impossible11 t981 := a11 u981 [t981,t1130] ⟨b12x154,b12x157,trivial⟩
theorem b11x76 : Impossible11 t982 := a11 u982 [t982,t1129] ⟨b12x155,b12x156,trivial⟩
theorem b11x77 : Impossible11 t983 := a11 u983 [t983,t1131,t1132,t1133] ⟨b12x158,b12x159,b12x160,b12x161,trivial⟩
theorem b11x78 : Impossible11 t984 := a11 u984 [t984,t1137] ⟨b12x165,b12x166,trivial⟩
theorem b11x79 : Impossible11 t785 := a11 u785 [] trivial
theorem b11x80 : Impossible11 t859 := a11 u859 [] trivial
theorem b11x81 : Impossible11 t860 := a11 u860 [] trivial
theorem b11x82 : Impossible11 t985 := a11 u985 [] trivial
theorem b11x83 : Impossible11 t986 := a11 u986 [t1139] ⟨b12x168,trivial⟩
theorem b11x84 : Impossible11 t987 := a11 u987 [] trivial
theorem b11x85 : Impossible11 t988 := a11 u988 [] trivial
theorem b11x86 : Impossible11 t861 := a11 u861 [] trivial
theorem b11x87 : Impossible11 t989 := a11 u989 [] trivial
theorem b11x88 : Impossible11 t990 := a11 u990 [] trivial
theorem b11x89 : Impossible11 t991 := a11 u991 [] trivial
theorem b11x90 : Impossible11 t992 := a11 u992 [] trivial
theorem b11x91 : Impossible11 t863 := a11 u863 [] trivial
theorem b11x92 : Impossible11 t993 := a11 u993 [] trivial
theorem b11x93 : Impossible11 t994 := a11 u994 [] trivial
theorem b11x94 : Impossible11 t995 := a11 u995 [] trivial
theorem b11x95 : Impossible11 t996 := a11 u996 [] trivial
theorem b11x96 : Impossible11 t864 := a11 u864 [] trivial
theorem b11x97 : Impossible11 t997 := a11 u997 [] trivial
theorem b11x98 : Impossible11 t998 := a11 u998 [] trivial
theorem b11x99 : Impossible11 t999 := a11 u999 [] trivial
theorem b11x100 : Impossible11 t1000 := a11 u1000 [] trivial
theorem b11x101 : Impossible11 t636 := a11 u636 [] trivial
theorem b11x102 : Impossible11 t871 := a11 u871 [t871,t1145] ⟨b12x169,b12x180,trivial⟩
theorem b11x103 : Impossible11 t872 := a11 u872 [t872,t1142] ⟨b12x170,b12x175,trivial⟩
theorem b11x104 : Impossible11 t873 := a11 u873 [t873,t1141] ⟨b12x171,b12x174,trivial⟩
theorem b11x105 : Impossible11 t1001 := a11 u1001 [t1001,t1140] ⟨b12x172,b12x173,trivial⟩
theorem b11x106 : Impossible11 t874 := a11 u874 [t874,t1144] ⟨b12x176,b12x179,trivial⟩
theorem b11x107 : Impossible11 t1002 := a11 u1002 [t1002,t1143] ⟨b12x177,b12x178,trivial⟩
theorem b11x108 : Impossible11 t875 := a11 u875 [t1148] ⟨b12x185,trivial⟩
theorem b11x109 : Impossible11 t876 := a11 u876 [t876,t1147] ⟨b12x181,b12x184,trivial⟩
theorem b11x110 : Impossible11 t1003 := a11 u1003 [t1003,t1146] ⟨b12x182,b12x183,trivial⟩
theorem b11x111 : Impossible11 t877 := a11 u877 [t877,t1150] ⟨b12x186,b12x189,trivial⟩
theorem b11x112 : Impossible11 t1004 := a11 u1004 [t1004,t1149] ⟨b12x187,b12x188,trivial⟩
theorem b11x113 : Impossible11 t879 := a11 u879 [] trivial
theorem b11x114 : Impossible11 t880 := a11 u880 [] trivial
theorem b11x115 : Impossible11 t1005 := a11 u1005 [] trivial
theorem b11x116 : Impossible11 t881 := a11 u881 [] trivial
theorem b11x117 : Impossible11 t1006 := a11 u1006 [] trivial
theorem b11x118 : Impossible11 t883 := a11 u883 [] trivial
theorem b11x119 : Impossible11 t1007 := a11 u1007 [] trivial
theorem b11x120 : Impossible11 t884 := a11 u884 [] trivial
theorem b11x121 : Impossible11 t1008 := a11 u1008 [] trivial
theorem b11x122 : Impossible11 t668 := a11 u668 [] trivial
theorem b11x123 : Impossible11 t898 := a11 u898 [] trivial
theorem b11x124 : Impossible11 t899 := a11 u899 [] trivial
theorem b11x125 : Impossible11 t1009 := a11 u1009 [] trivial
theorem b11x126 : Impossible11 t1010 := a11 u1010 [] trivial
theorem b11x127 : Impossible11 t1011 := a11 u1011 [] trivial
theorem b11x128 : Impossible11 t1012 := a11 u1012 [] trivial
theorem b11x129 : Impossible11 t900 := a11 u900 [] trivial
theorem b11x130 : Impossible11 t1013 := a11 u1013 [] trivial
theorem b11x131 : Impossible11 t1014 := a11 u1014 [] trivial
theorem b11x132 : Impossible11 t1015 := a11 u1015 [] trivial
theorem b11x133 : Impossible11 t1016 := a11 u1016 [] trivial
theorem b11x134 : Impossible11 t1017 := a11 u1017 [] trivial
theorem b11x135 : Impossible11 t679 := a11 u679 [] trivial
theorem b11x136 : Impossible11 t803 := a11 u803 [] trivial
theorem b11x137 : Impossible11 t906 := a11 u906 [] trivial
theorem b11x138 : Impossible11 t907 := a11 u907 [t907,t1152] ⟨b12x190,b12x193,trivial⟩
theorem b11x139 : Impossible11 t1018 := a11 u1018 [t1018,t1151] ⟨b12x191,b12x192,trivial⟩
theorem b11x140 : Impossible11 t908 := a11 u908 [] trivial
theorem b11x141 : Impossible11 t1019 := a11 u1019 [t1153] ⟨b12x194,trivial⟩
theorem b11x142 : Impossible11 t909 := a11 u909 [] trivial
theorem b11x143 : Impossible11 t910 := a11 u910 [] trivial
theorem b11x144 : Impossible11 t1020 := a11 u1020 [] trivial
theorem b11x145 : Impossible11 t911 := a11 u911 [] trivial
theorem b11x146 : Impossible11 t1021 := a11 u1021 [] trivial
theorem b11x147 : Impossible11 t913 := a11 u913 [] trivial
theorem b11x148 : Impossible11 t1022 := a11 u1022 [] trivial
theorem b11x149 : Impossible11 t1023 := a11 u1023 [] trivial
end OzanSearch.Flat

namespace OzanSearch.Flat
open ReplayData
abbrev Impossible10 (T : Finset ℕ) := ¬feasible 560128 T
theorem a10 {T : Finset ℕ} (us : List ℕ) (C : List (Finset ℕ)) (h : rejectedAt 1120256 C) (c : entryCheck w l10 560128 ⟨T,us,C⟩ = true := by decide +kernel) : Impossible10 T := directRow _ _ _ (by decide) (by decide +kernel) _ _ _ h c
theorem b10x0 : Impossible10 t185 := a10 u185 [t970] ⟨b11x55,trivial⟩
theorem b10x1 : Impossible10 t503 := a10 u503 [t503,t938] ⟨b11x0,b11x8,trivial⟩
theorem b10x2 : Impossible10 t814 := a10 u814 [t814,t934] ⟨b11x1,b11x3,trivial⟩
theorem b10x3 : Impossible10 t815 := a10 u815 [t815] ⟨b11x2,trivial⟩
theorem b10x4 : Impossible10 t816 := a10 u816 [t816,t935,t936,t937] ⟨b11x4,b11x5,b11x6,b11x7,trivial⟩
theorem b10x5 : Impossible10 t621 := a10 u621 [t621,t954] ⟨b11x9,b11x32,trivial⟩
theorem b10x6 : Impossible10 t755 := a10 u755 [t755,t946] ⟨b11x10,b11x21,trivial⟩
theorem b10x7 : Impossible10 t817 := a10 u817 [t817,t942] ⟨b11x11,b11x16,trivial⟩
theorem b10x8 : Impossible10 t818 := a10 u818 [t818,t939,t940,t941] ⟨b11x12,b11x13,b11x14,b11x15,trivial⟩
theorem b10x9 : Impossible10 t819 := a10 u819 [t819,t943,t944,t945] ⟨b11x17,b11x18,b11x19,b11x20,trivial⟩
theorem b10x10 : Impossible10 t820 := a10 u820 [t820,t950] ⟨b11x22,b11x27,trivial⟩
theorem b10x11 : Impossible10 t821 := a10 u821 [t821,t947,t948,t949] ⟨b11x23,b11x24,b11x25,b11x26,trivial⟩
theorem b10x12 : Impossible10 t822 := a10 u822 [t822,t951,t952,t953] ⟨b11x28,b11x29,b11x30,b11x31,trivial⟩
theorem b10x13 : Impossible10 t756 := a10 u756 [t756,t962] ⟨b11x33,b11x44,trivial⟩
theorem b10x14 : Impossible10 t823 := a10 u823 [t823,t958] ⟨b11x34,b11x39,trivial⟩
theorem b10x15 : Impossible10 t824 := a10 u824 [t824,t955,t956,t957] ⟨b11x35,b11x36,b11x37,b11x38,trivial⟩
theorem b10x16 : Impossible10 t825 := a10 u825 [t825,t959,t960,t961] ⟨b11x40,b11x41,b11x42,b11x43,trivial⟩
theorem b10x17 : Impossible10 t826 := a10 u826 [t826,t966] ⟨b11x45,b11x50,trivial⟩
theorem b10x18 : Impossible10 t827 := a10 u827 [t827,t963,t964,t965] ⟨b11x46,b11x47,b11x48,b11x49,trivial⟩
theorem b10x19 : Impossible10 t828 := a10 u828 [t828,t967,t968,t969] ⟨b11x51,b11x52,b11x53,b11x54,trivial⟩
theorem b10x20 : Impossible10 t758 := a10 u758 [] trivial
theorem b10x21 : Impossible10 t829 := a10 u829 [] trivial
theorem b10x22 : Impossible10 t830 := a10 u830 [] trivial
theorem b10x23 : Impossible10 t831 := a10 u831 [] trivial
theorem b10x24 : Impossible10 t832 := a10 u832 [] trivial
theorem b10x25 : Impossible10 t833 := a10 u833 [] trivial
theorem b10x26 : Impossible10 t834 := a10 u834 [] trivial
theorem b10x27 : Impossible10 t835 := a10 u835 [] trivial
theorem b10x28 : Impossible10 t836 := a10 u836 [] trivial
theorem b10x29 : Impossible10 t837 := a10 u837 [] trivial
theorem b10x30 : Impossible10 t838 := a10 u838 [] trivial
theorem b10x31 : Impossible10 t839 := a10 u839 [] trivial
theorem b10x32 : Impossible10 t840 := a10 u840 [] trivial
theorem b10x33 : Impossible10 t841 := a10 u841 [] trivial
theorem b10x34 : Impossible10 t842 := a10 u842 [] trivial
theorem b10x35 : Impossible10 t843 := a10 u843 [] trivial
theorem b10x36 : Impossible10 t844 := a10 u844 [] trivial
theorem b10x37 : Impossible10 t845 := a10 u845 [] trivial
theorem b10x38 : Impossible10 t846 := a10 u846 [] trivial
theorem b10x39 : Impossible10 t847 := a10 u847 [] trivial
theorem b10x40 : Impossible10 t848 := a10 u848 [] trivial
theorem b10x41 : Impossible10 t771 := a10 u771 [] trivial
theorem b10x42 : Impossible10 t849 := a10 u849 [] trivial
theorem b10x43 : Impossible10 t850 := a10 u850 [] trivial
theorem b10x44 : Impossible10 t851 := a10 u851 [] trivial
theorem b10x45 : Impossible10 t852 := a10 u852 [] trivial
theorem b10x46 : Impossible10 t341 := a10 u341 [] trivial
theorem b10x47 : Impossible10 t510 := a10 u510 [t510,t984] ⟨b11x56,b11x78,trivial⟩
theorem b10x48 : Impossible10 t634 := a10 u634 [t634] ⟨b11x57,trivial⟩
theorem b10x49 : Impossible10 t784 := a10 u784 [t784,t976] ⟨b11x58,b11x67,trivial⟩
theorem b10x50 : Impossible10 t853 := a10 u853 [t853,t972] ⟨b11x59,b11x62,trivial⟩
theorem b10x51 : Impossible10 t854 := a10 u854 [t854,t971] ⟨b11x60,b11x61,trivial⟩
theorem b10x52 : Impossible10 t855 := a10 u855 [t855,t973,t974,t975] ⟨b11x63,b11x64,b11x65,b11x66,trivial⟩
theorem b10x53 : Impossible10 t856 := a10 u856 [t856,t980] ⟨b11x68,b11x73,trivial⟩
theorem b10x54 : Impossible10 t857 := a10 u857 [t857,t977,t978,t979] ⟨b11x69,b11x70,b11x71,b11x72,trivial⟩
theorem b10x55 : Impossible10 t858 := a10 u858 [t858,t981,t982,t983] ⟨b11x74,b11x75,b11x76,b11x77,trivial⟩
theorem b10x56 : Impossible10 t635 := a10 u635 [] trivial
theorem b10x57 : Impossible10 t785 := a10 u785 [t785,t992] ⟨b11x79,b11x90,trivial⟩
theorem b10x58 : Impossible10 t859 := a10 u859 [t859,t988] ⟨b11x80,b11x85,trivial⟩
theorem b10x59 : Impossible10 t860 := a10 u860 [t860,t985,t986,t987] ⟨b11x81,b11x82,b11x83,b11x84,trivial⟩
theorem b10x60 : Impossible10 t861 := a10 u861 [t861,t989,t990,t991] ⟨b11x86,b11x87,b11x88,b11x89,trivial⟩
theorem b10x61 : Impossible10 t862 := a10 u862 [t996] ⟨b11x95,trivial⟩
theorem b10x62 : Impossible10 t863 := a10 u863 [t863,t993,t994,t995] ⟨b11x91,b11x92,b11x93,b11x94,trivial⟩
theorem b10x63 : Impossible10 t864 := a10 u864 [t864,t997,t998,t999] ⟨b11x96,b11x97,b11x98,b11x99,trivial⟩
theorem b10x64 : Impossible10 t786 := a10 u786 [] trivial
theorem b10x65 : Impossible10 t865 := a10 u865 [] trivial
theorem b10x66 : Impossible10 t866 := a10 u866 [t1000] ⟨b11x100,trivial⟩
theorem b10x67 : Impossible10 t867 := a10 u867 [] trivial
theorem b10x68 : Impossible10 t868 := a10 u868 [] trivial
theorem b10x69 : Impossible10 t869 := a10 u869 [] trivial
theorem b10x70 : Impossible10 t870 := a10 u870 [] trivial
theorem b10x71 : Impossible10 t512 := a10 u512 [] trivial
theorem b10x72 : Impossible10 t636 := a10 u636 [t636] ⟨b11x101,trivial⟩
theorem b10x73 : Impossible10 t871 := a10 u871 [t871] ⟨b11x102,trivial⟩
theorem b10x74 : Impossible10 t872 := a10 u872 [t872] ⟨b11x103,trivial⟩
theorem b10x75 : Impossible10 t873 := a10 u873 [t873,t1001] ⟨b11x104,b11x105,trivial⟩
theorem b10x76 : Impossible10 t874 := a10 u874 [t874,t1002] ⟨b11x106,b11x107,trivial⟩
theorem b10x77 : Impossible10 t875 := a10 u875 [t875] ⟨b11x108,trivial⟩
theorem b10x78 : Impossible10 t876 := a10 u876 [t876,t1003] ⟨b11x109,b11x110,trivial⟩
theorem b10x79 : Impossible10 t877 := a10 u877 [t877,t1004] ⟨b11x111,b11x112,trivial⟩
theorem b10x80 : Impossible10 t878 := a10 u878 [] trivial
theorem b10x81 : Impossible10 t879 := a10 u879 [t879] ⟨b11x113,trivial⟩
theorem b10x82 : Impossible10 t880 := a10 u880 [t880,t1005] ⟨b11x114,b11x115,trivial⟩
theorem b10x83 : Impossible10 t881 := a10 u881 [t881,t1006] ⟨b11x116,b11x117,trivial⟩
theorem b10x84 : Impossible10 t882 := a10 u882 [] trivial
theorem b10x85 : Impossible10 t883 := a10 u883 [t883,t1007] ⟨b11x118,b11x119,trivial⟩
theorem b10x86 : Impossible10 t884 := a10 u884 [t884,t1008] ⟨b11x120,b11x121,trivial⟩
theorem b10x87 : Impossible10 t637 := a10 u637 [] trivial
theorem b10x88 : Impossible10 t885 := a10 u885 [] trivial
theorem b10x89 : Impossible10 t886 := a10 u886 [] trivial
theorem b10x90 : Impossible10 t887 := a10 u887 [] trivial
theorem b10x91 : Impossible10 t888 := a10 u888 [] trivial
theorem b10x92 : Impossible10 t889 := a10 u889 [] trivial
theorem b10x93 : Impossible10 t890 := a10 u890 [] trivial
theorem b10x94 : Impossible10 t891 := a10 u891 [] trivial
theorem b10x95 : Impossible10 t892 := a10 u892 [] trivial
theorem b10x96 : Impossible10 t638 := a10 u638 [] trivial
theorem b10x97 : Impossible10 t893 := a10 u893 [] trivial
theorem b10x98 : Impossible10 t894 := a10 u894 [] trivial
theorem b10x99 : Impossible10 t895 := a10 u895 [] trivial
theorem b10x100 : Impossible10 t896 := a10 u896 [] trivial
theorem b10x101 : Impossible10 t897 := a10 u897 [] trivial
theorem b10x102 : Impossible10 t193 := a10 u193 [] trivial
theorem b10x103 : Impossible10 t668 := a10 u668 [t668,t1016] ⟨b11x122,b11x133,trivial⟩
theorem b10x104 : Impossible10 t898 := a10 u898 [t898,t1012] ⟨b11x123,b11x128,trivial⟩
theorem b10x105 : Impossible10 t899 := a10 u899 [t899,t1009,t1010,t1011] ⟨b11x124,b11x125,b11x126,b11x127,trivial⟩
theorem b10x106 : Impossible10 t900 := a10 u900 [t900,t1013,t1014,t1015] ⟨b11x129,b11x130,b11x131,b11x132,trivial⟩
theorem b10x107 : Impossible10 t901 := a10 u901 [] trivial
theorem b10x108 : Impossible10 t902 := a10 u902 [t1017] ⟨b11x134,trivial⟩
theorem b10x109 : Impossible10 t903 := a10 u903 [] trivial
theorem b10x110 : Impossible10 t904 := a10 u904 [] trivial
theorem b10x111 : Impossible10 t905 := a10 u905 [] trivial
theorem b10x112 : Impossible10 t356 := a10 u356 [] trivial
theorem b10x113 : Impossible10 t679 := a10 u679 [t679] ⟨b11x135,trivial⟩
theorem b10x114 : Impossible10 t803 := a10 u803 [t803] ⟨b11x136,trivial⟩
theorem b10x115 : Impossible10 t906 := a10 u906 [t906] ⟨b11x137,trivial⟩
theorem b10x116 : Impossible10 t907 := a10 u907 [t907,t1018] ⟨b11x138,b11x139,trivial⟩
theorem b10x117 : Impossible10 t908 := a10 u908 [t908,t1019] ⟨b11x140,b11x141,trivial⟩
theorem b10x118 : Impossible10 t909 := a10 u909 [t909] ⟨b11x142,trivial⟩
theorem b10x119 : Impossible10 t910 := a10 u910 [t910,t1020] ⟨b11x143,b11x144,trivial⟩
theorem b10x120 : Impossible10 t911 := a10 u911 [t911,t1021] ⟨b11x145,b11x146,trivial⟩
theorem b10x121 : Impossible10 t804 := a10 u804 [] trivial
theorem b10x122 : Impossible10 t912 := a10 u912 [] trivial
theorem b10x123 : Impossible10 t913 := a10 u913 [t913,t1022] ⟨b11x147,b11x148,trivial⟩
theorem b10x124 : Impossible10 t914 := a10 u914 [t1023] ⟨b11x149,trivial⟩
theorem b10x125 : Impossible10 t915 := a10 u915 [] trivial
theorem b10x126 : Impossible10 t916 := a10 u916 [] trivial
theorem b10x127 : Impossible10 t917 := a10 u917 [] trivial
theorem b10x128 : Impossible10 t680 := a10 u680 [] trivial
theorem b10x129 : Impossible10 t918 := a10 u918 [] trivial
theorem b10x130 : Impossible10 t919 := a10 u919 [] trivial
theorem b10x131 : Impossible10 t920 := a10 u920 [] trivial
theorem b10x132 : Impossible10 t689 := a10 u689 [] trivial
theorem b10x133 : Impossible10 t808 := a10 u808 [] trivial
theorem b10x134 : Impossible10 t921 := a10 u921 [] trivial
theorem b10x135 : Impossible10 t922 := a10 u922 [] trivial
theorem b10x136 : Impossible10 t923 := a10 u923 [] trivial
theorem b10x137 : Impossible10 t924 := a10 u924 [] trivial
theorem b10x138 : Impossible10 t925 := a10 u925 [] trivial
theorem b10x139 : Impossible10 t926 := a10 u926 [] trivial
theorem b10x140 : Impossible10 t927 := a10 u927 [] trivial
theorem b10x141 : Impossible10 t811 := a10 u811 [] trivial
theorem b10x142 : Impossible10 t928 := a10 u928 [] trivial
theorem b10x143 : Impossible10 t929 := a10 u929 [] trivial
theorem b10x144 : Impossible10 t930 := a10 u930 [] trivial
theorem b10x145 : Impossible10 t931 := a10 u931 [] trivial
theorem b10x146 : Impossible10 t932 := a10 u932 [] trivial
theorem b10x147 : Impossible10 t734 := a10 u734 [] trivial
theorem b10x148 : Impossible10 t933 := a10 u933 [] trivial
end OzanSearch.Flat

namespace OzanSearch.Flat
open ReplayData
abbrev Impossible9 (T : Finset ℕ) := ¬feasible 280064 T
theorem a9 {T : Finset ℕ} (us : List ℕ) (C : List (Finset ℕ)) (h : rejectedAt 560128 C) (c : entryCheck w l9 280064 ⟨T,us,C⟩ = true := by decide +kernel) : Impossible9 T := directRow _ _ _ (by decide) (by decide +kernel) _ _ _ h c
theorem b9x0 : Impossible9 t185 := a9 u185 [t185,t826,t827,t828] ⟨b10x0,b10x17,b10x18,b10x19,trivial⟩
theorem b9x1 : Impossible9 t503 := a9 u503 [t503,t814,t815,t816] ⟨b10x1,b10x2,b10x3,b10x4,trivial⟩
theorem b9x2 : Impossible9 t621 := a9 u621 [t621,t820,t821,t822] ⟨b10x5,b10x10,b10x11,b10x12,trivial⟩
theorem b9x3 : Impossible9 t755 := a9 u755 [t755,t817,t818,t819] ⟨b10x6,b10x7,b10x8,b10x9,trivial⟩
theorem b9x4 : Impossible9 t756 := a9 u756 [t756,t823,t824,t825] ⟨b10x13,b10x14,b10x15,b10x16,trivial⟩
theorem b9x5 : Impossible9 t337 := a9 u337 [] trivial
theorem b9x6 : Impossible9 t622 := a9 u622 [t846,t847] ⟨b10x38,b10x39,trivial⟩
theorem b9x7 : Impossible9 t757 := a9 u757 [t836,t837,t838,t839,t840,t841,t842] ⟨b10x28,b10x29,b10x30,b10x31,b10x32,b10x33,b10x34,trivial⟩
theorem b9x8 : Impossible9 t758 := a9 u758 [t758,t829,t830,t831,t832,t833,t834,t835] ⟨b10x20,b10x21,b10x22,b10x23,b10x24,b10x25,b10x26,b10x27,trivial⟩
theorem b9x9 : Impossible9 t759 := a9 u759 [t843,t844,t845] ⟨b10x35,b10x36,b10x37,trivial⟩
theorem b9x10 : Impossible9 t760 := a9 u760 [] trivial
theorem b9x11 : Impossible9 t761 := a9 u761 [t848] ⟨b10x40,trivial⟩
theorem b9x12 : Impossible9 t762 := a9 u762 [] trivial
theorem b9x13 : Impossible9 t504 := a9 u504 [] trivial
theorem b9x14 : Impossible9 t623 := a9 u623 [] trivial
theorem b9x15 : Impossible9 t763 := a9 u763 [] trivial
theorem b9x16 : Impossible9 t764 := a9 u764 [] trivial
theorem b9x17 : Impossible9 t624 := a9 u624 [] trivial
theorem b9x18 : Impossible9 t765 := a9 u765 [] trivial
theorem b9x19 : Impossible9 t766 := a9 u766 [] trivial
theorem b9x20 : Impossible9 t625 := a9 u625 [] trivial
theorem b9x21 : Impossible9 t767 := a9 u767 [] trivial
theorem b9x22 : Impossible9 t768 := a9 u768 [] trivial
theorem b9x23 : Impossible9 t769 := a9 u769 [] trivial
theorem b9x24 : Impossible9 t338 := a9 u338 [] trivial
theorem b9x25 : Impossible9 t626 := a9 u626 [] trivial
theorem b9x26 : Impossible9 t770 := a9 u770 [t850] ⟨b10x43,trivial⟩
theorem b9x27 : Impossible9 t771 := a9 u771 [t771,t849] ⟨b10x41,b10x42,trivial⟩
theorem b9x28 : Impossible9 t772 := a9 u772 [t851,t852] ⟨b10x44,b10x45,trivial⟩
theorem b9x29 : Impossible9 t773 := a9 u773 [] trivial
theorem b9x30 : Impossible9 t774 := a9 u774 [] trivial
theorem b9x31 : Impossible9 t775 := a9 u775 [] trivial
theorem b9x32 : Impossible9 t506 := a9 u506 [] trivial
theorem b9x33 : Impossible9 t627 := a9 u627 [] trivial
theorem b9x34 : Impossible9 t776 := a9 u776 [] trivial
theorem b9x35 : Impossible9 t777 := a9 u777 [] trivial
theorem b9x36 : Impossible9 t628 := a9 u628 [] trivial
theorem b9x37 : Impossible9 t778 := a9 u778 [] trivial
theorem b9x38 : Impossible9 t779 := a9 u779 [] trivial
theorem b9x39 : Impossible9 t629 := a9 u629 [] trivial
theorem b9x40 : Impossible9 t780 := a9 u780 [] trivial
theorem b9x41 : Impossible9 t781 := a9 u781 [] trivial
theorem b9x42 : Impossible9 t782 := a9 u782 [] trivial
theorem b9x43 : Impossible9 t783 := a9 u783 [] trivial
theorem b9x44 : Impossible9 t340 := a9 u340 [] trivial
theorem b9x45 : Impossible9 t341 := a9 u341 [t341,t868,t869,t870] ⟨b10x46,b10x68,b10x69,b10x70,trivial⟩
theorem b9x46 : Impossible9 t510 := a9 u510 [t510,t856,t857,t858] ⟨b10x47,b10x53,b10x54,b10x55,trivial⟩
theorem b9x47 : Impossible9 t634 := a9 u634 [t634] ⟨b10x48,trivial⟩
theorem b9x48 : Impossible9 t784 := a9 u784 [t784,t853,t854,t855] ⟨b10x49,b10x50,b10x51,b10x52,trivial⟩
theorem b9x49 : Impossible9 t635 := a9 u635 [t635,t862,t863,t864] ⟨b10x56,b10x61,b10x62,b10x63,trivial⟩
theorem b9x50 : Impossible9 t785 := a9 u785 [t785,t859,t860,t861] ⟨b10x57,b10x58,b10x59,b10x60,trivial⟩
theorem b9x51 : Impossible9 t786 := a9 u786 [t786,t865,t866,t867] ⟨b10x64,b10x65,b10x66,b10x67,trivial⟩
theorem b9x52 : Impossible9 t511 := a9 u511 [t892] ⟨b10x95,trivial⟩
theorem b9x53 : Impossible9 t512 := a9 u512 [t512,t878,t879,t880,t881,t882,t883,t884] ⟨b10x71,b10x80,b10x81,b10x82,b10x83,b10x84,b10x85,b10x86,trivial⟩
theorem b9x54 : Impossible9 t636 := a9 u636 [t636,t871,t872,t873,t874,t875,t876,t877] ⟨b10x72,b10x73,b10x74,b10x75,b10x76,b10x77,b10x78,b10x79,trivial⟩
theorem b9x55 : Impossible9 t637 := a9 u637 [t637,t885,t886,t887,t888,t889,t890,t891] ⟨b10x87,b10x88,b10x89,b10x90,b10x91,b10x92,b10x93,b10x94,trivial⟩
theorem b9x56 : Impossible9 t513 := a9 u513 [t896,t897] ⟨b10x100,b10x101,trivial⟩
theorem b9x57 : Impossible9 t638 := a9 u638 [t638,t893,t894,t895] ⟨b10x96,b10x97,b10x98,b10x99,trivial⟩
theorem b9x58 : Impossible9 t639 := a9 u639 [] trivial
theorem b9x59 : Impossible9 t342 := a9 u342 [] trivial
theorem b9x60 : Impossible9 t640 := a9 u640 [] trivial
theorem b9x61 : Impossible9 t787 := a9 u787 [] trivial
theorem b9x62 : Impossible9 t788 := a9 u788 [] trivial
theorem b9x63 : Impossible9 t789 := a9 u789 [] trivial
theorem b9x64 : Impossible9 t790 := a9 u790 [] trivial
theorem b9x65 : Impossible9 t791 := a9 u791 [] trivial
theorem b9x66 : Impossible9 t792 := a9 u792 [] trivial
theorem b9x67 : Impossible9 t641 := a9 u641 [] trivial
theorem b9x68 : Impossible9 t793 := a9 u793 [] trivial
theorem b9x69 : Impossible9 t642 := a9 u642 [] trivial
theorem b9x70 : Impossible9 t794 := a9 u794 [] trivial
theorem b9x71 : Impossible9 t645 := a9 u645 [] trivial
theorem b9x72 : Impossible9 t795 := a9 u795 [] trivial
theorem b9x73 : Impossible9 t796 := a9 u796 [] trivial
theorem b9x74 : Impossible9 t797 := a9 u797 [] trivial
theorem b9x75 : Impossible9 t798 := a9 u798 [] trivial
theorem b9x76 : Impossible9 t656 := a9 u656 [] trivial
theorem b9x77 : Impossible9 t799 := a9 u799 [] trivial
theorem b9x78 : Impossible9 t800 := a9 u800 [] trivial
theorem b9x79 : Impossible9 t801 := a9 u801 [] trivial
theorem b9x80 : Impossible9 t802 := a9 u802 [] trivial
theorem b9x81 : Impossible9 t193 := a9 u193 [t193,t901,t902,t903] ⟨b10x102,b10x107,b10x108,b10x109,trivial⟩
theorem b9x82 : Impossible9 t668 := a9 u668 [t668,t898,t899,t900] ⟨b10x103,b10x104,b10x105,b10x106,trivial⟩
theorem b9x83 : Impossible9 t538 := a9 u538 [] trivial
theorem b9x84 : Impossible9 t672 := a9 u672 [t904,t905] ⟨b10x110,b10x111,trivial⟩
theorem b9x85 : Impossible9 t673 := a9 u673 [] trivial
theorem b9x86 : Impossible9 t201 := a9 u201 [] trivial
theorem b9x87 : Impossible9 t356 := a9 u356 [t356,t915,t916,t917] ⟨b10x112,b10x125,b10x126,b10x127,trivial⟩
theorem b9x88 : Impossible9 t679 := a9 u679 [t679,t909,t910,t911] ⟨b10x113,b10x118,b10x119,b10x120,trivial⟩
theorem b9x89 : Impossible9 t803 := a9 u803 [t803,t906,t907,t908] ⟨b10x114,b10x115,b10x116,b10x117,trivial⟩
theorem b9x90 : Impossible9 t804 := a9 u804 [t804,t912,t913,t914] ⟨b10x121,b10x122,b10x123,b10x124,trivial⟩
theorem b9x91 : Impossible9 t542 := a9 u542 [] trivial
theorem b9x92 : Impossible9 t680 := a9 u680 [t680,t918,t919,t920] ⟨b10x128,b10x129,b10x130,b10x131,trivial⟩
theorem b9x93 : Impossible9 t681 := a9 u681 [] trivial
theorem b9x94 : Impossible9 t805 := a9 u805 [] trivial
theorem b9x95 : Impossible9 t806 := a9 u806 [] trivial
theorem b9x96 : Impossible9 t807 := a9 u807 [] trivial
theorem b9x97 : Impossible9 t361 := a9 u361 [] trivial
theorem b9x98 : Impossible9 t689 := a9 u689 [t689,t924,t925,t926] ⟨b10x132,b10x137,b10x138,b10x139,trivial⟩
theorem b9x99 : Impossible9 t808 := a9 u808 [t808,t921,t922,t923] ⟨b10x133,b10x134,b10x135,b10x136,trivial⟩
theorem b9x100 : Impossible9 t809 := a9 u809 [t927] ⟨b10x140,trivial⟩
theorem b9x101 : Impossible9 t546 := a9 u546 [] trivial
theorem b9x102 : Impossible9 t690 := a9 u690 [] trivial
theorem b9x103 : Impossible9 t691 := a9 u691 [] trivial
theorem b9x104 : Impossible9 t810 := a9 u810 [] trivial
theorem b9x105 : Impossible9 t558 := a9 u558 [] trivial
theorem b9x106 : Impossible9 t712 := a9 u712 [t931,t932] ⟨b10x145,b10x146,trivial⟩
theorem b9x107 : Impossible9 t811 := a9 u811 [t811,t928,t929,t930] ⟨b10x141,b10x142,b10x143,b10x144,trivial⟩
theorem b9x108 : Impossible9 t812 := a9 u812 [] trivial
theorem b9x109 : Impossible9 t713 := a9 u713 [] trivial
theorem b9x110 : Impossible9 t813 := a9 u813 [] trivial
theorem b9x111 : Impossible9 t714 := a9 u714 [] trivial
theorem b9x112 : Impossible9 t231 := a9 u231 [] trivial
theorem b9x113 : Impossible9 t734 := a9 u734 [t734,t933] ⟨b10x147,b10x148,trivial⟩
theorem b9x114 : Impossible9 t736 := a9 u736 [] trivial
theorem b9x115 : Impossible9 t235 := a9 u235 [] trivial
theorem b9x116 : Impossible9 t740 := a9 u740 [] trivial
end OzanSearch.Flat

namespace OzanSearch.Flat
open ReplayData
abbrev Impossible8 (T : Finset ℕ) := ¬feasible 140032 T
theorem a8 {T : Finset ℕ} (us : List ℕ) (C : List (Finset ℕ)) (h : rejectedAt 280064 C) (c : entryCheck w l8 140032 ⟨T,us,C⟩ = true := by decide +kernel) : Impossible8 T := directRow _ _ _ (by decide) (by decide +kernel) _ _ _ h c
theorem b8x0 : Impossible8 t183 := a8 u183 [] trivial
theorem b8x1 : Impossible8 t184 := a8 u184 [] trivial
theorem b8x2 : Impossible8 t185 := a8 u185 [t185,t756] ⟨b9x0,b9x4,trivial⟩
theorem b8x3 : Impossible8 t503 := a8 u503 [t503] ⟨b9x1,trivial⟩
theorem b8x4 : Impossible8 t621 := a8 u621 [t621,t755] ⟨b9x2,b9x3,trivial⟩
theorem b8x5 : Impossible8 t337 := a8 u337 [t337,t760,t761,t762] ⟨b9x5,b9x10,b9x11,b9x12,trivial⟩
theorem b8x6 : Impossible8 t622 := a8 u622 [t622,t757,t758,t759] ⟨b9x6,b9x7,b9x8,b9x9,trivial⟩
theorem b8x7 : Impossible8 t504 := a8 u504 [t504,t764] ⟨b9x13,b9x16,trivial⟩
theorem b8x8 : Impossible8 t623 := a8 u623 [t623,t763] ⟨b9x14,b9x15,trivial⟩
theorem b8x9 : Impossible8 t505 := a8 u505 [t766] ⟨b9x19,trivial⟩
theorem b8x10 : Impossible8 t624 := a8 u624 [t624,t765] ⟨b9x17,b9x18,trivial⟩
theorem b8x11 : Impossible8 t625 := a8 u625 [t625,t767,t768,t769] ⟨b9x20,b9x21,b9x22,b9x23,trivial⟩
theorem b8x12 : Impossible8 t186 := a8 u186 [] trivial
theorem b8x13 : Impossible8 t338 := a8 u338 [t338,t773,t774,t775] ⟨b9x24,b9x29,b9x30,b9x31,trivial⟩
theorem b8x14 : Impossible8 t626 := a8 u626 [t626,t770,t771,t772] ⟨b9x25,b9x26,b9x27,b9x28,trivial⟩
theorem b8x15 : Impossible8 t506 := a8 u506 [t506,t777] ⟨b9x32,b9x35,trivial⟩
theorem b8x16 : Impossible8 t627 := a8 u627 [t627,t776] ⟨b9x33,b9x34,trivial⟩
theorem b8x17 : Impossible8 t507 := a8 u507 [t779] ⟨b9x38,trivial⟩
theorem b8x18 : Impossible8 t628 := a8 u628 [t628,t778] ⟨b9x36,b9x37,trivial⟩
theorem b8x19 : Impossible8 t629 := a8 u629 [t629,t780,t781,t782,t783] ⟨b9x39,b9x40,b9x41,b9x42,b9x43,trivial⟩
theorem b8x20 : Impossible8 t339 := a8 u339 [] trivial
theorem b8x21 : Impossible8 t630 := a8 u630 [] trivial
theorem b8x22 : Impossible8 t508 := a8 u508 [] trivial
theorem b8x23 : Impossible8 t631 := a8 u631 [] trivial
theorem b8x24 : Impossible8 t509 := a8 u509 [] trivial
theorem b8x25 : Impossible8 t632 := a8 u632 [] trivial
theorem b8x26 : Impossible8 t633 := a8 u633 [] trivial
theorem b8x27 : Impossible8 t188 := a8 u188 [] trivial
theorem b8x28 : Impossible8 t340 := a8 u340 [t340] ⟨b9x44,trivial⟩
theorem b8x29 : Impossible8 t341 := a8 u341 [t341,t786] ⟨b9x45,b9x51,trivial⟩
theorem b8x30 : Impossible8 t510 := a8 u510 [t510,t784] ⟨b9x46,b9x48,trivial⟩
theorem b8x31 : Impossible8 t634 := a8 u634 [t634] ⟨b9x47,trivial⟩
theorem b8x32 : Impossible8 t635 := a8 u635 [t635,t785] ⟨b9x49,b9x50,trivial⟩
theorem b8x33 : Impossible8 t511 := a8 u511 [t511] ⟨b9x52,trivial⟩
theorem b8x34 : Impossible8 t512 := a8 u512 [t512] ⟨b9x53,trivial⟩
theorem b8x35 : Impossible8 t636 := a8 u636 [t636] ⟨b9x54,trivial⟩
theorem b8x36 : Impossible8 t637 := a8 u637 [t637] ⟨b9x55,trivial⟩
theorem b8x37 : Impossible8 t513 := a8 u513 [t513] ⟨b9x56,trivial⟩
theorem b8x38 : Impossible8 t638 := a8 u638 [t638] ⟨b9x57,trivial⟩
theorem b8x39 : Impossible8 t639 := a8 u639 [t639] ⟨b9x58,trivial⟩
theorem b8x40 : Impossible8 t342 := a8 u342 [t342,t790,t791,t792] ⟨b9x59,b9x64,b9x65,b9x66,trivial⟩
theorem b8x41 : Impossible8 t640 := a8 u640 [t640,t787,t788,t789] ⟨b9x60,b9x61,b9x62,b9x63,trivial⟩
theorem b8x42 : Impossible8 t514 := a8 u514 [] trivial
theorem b8x43 : Impossible8 t641 := a8 u641 [t641,t793] ⟨b9x67,b9x68,trivial⟩
theorem b8x44 : Impossible8 t515 := a8 u515 [] trivial
theorem b8x45 : Impossible8 t642 := a8 u642 [t642] ⟨b9x69,trivial⟩
theorem b8x46 : Impossible8 t516 := a8 u516 [] trivial
theorem b8x47 : Impossible8 t643 := a8 u643 [t794] ⟨b9x70,trivial⟩
theorem b8x48 : Impossible8 t644 := a8 u644 [] trivial
theorem b8x49 : Impossible8 t343 := a8 u343 [] trivial
theorem b8x50 : Impossible8 t344 := a8 u344 [] trivial
theorem b8x51 : Impossible8 t517 := a8 u517 [t798] ⟨b9x75,trivial⟩
theorem b8x52 : Impossible8 t645 := a8 u645 [t645,t795,t796,t797] ⟨b9x71,b9x72,b9x73,b9x74,trivial⟩
theorem b8x53 : Impossible8 t646 := a8 u646 [] trivial
theorem b8x54 : Impossible8 t518 := a8 u518 [] trivial
theorem b8x55 : Impossible8 t519 := a8 u519 [] trivial
theorem b8x56 : Impossible8 t647 := a8 u647 [] trivial
theorem b8x57 : Impossible8 t648 := a8 u648 [] trivial
theorem b8x58 : Impossible8 t520 := a8 u520 [] trivial
theorem b8x59 : Impossible8 t649 := a8 u649 [] trivial
theorem b8x60 : Impossible8 t650 := a8 u650 [] trivial
theorem b8x61 : Impossible8 t345 := a8 u345 [] trivial
theorem b8x62 : Impossible8 t651 := a8 u651 [] trivial
theorem b8x63 : Impossible8 t652 := a8 u652 [] trivial
theorem b8x64 : Impossible8 t653 := a8 u653 [] trivial
theorem b8x65 : Impossible8 t654 := a8 u654 [] trivial
theorem b8x66 : Impossible8 t655 := a8 u655 [] trivial
theorem b8x67 : Impossible8 t346 := a8 u346 [] trivial
theorem b8x68 : Impossible8 t347 := a8 u347 [] trivial
theorem b8x69 : Impossible8 t524 := a8 u524 [t802] ⟨b9x80,trivial⟩
theorem b8x70 : Impossible8 t656 := a8 u656 [t656,t799,t800,t801] ⟨b9x76,b9x77,b9x78,b9x79,trivial⟩
theorem b8x71 : Impossible8 t657 := a8 u657 [] trivial
theorem b8x72 : Impossible8 t525 := a8 u525 [] trivial
theorem b8x73 : Impossible8 t526 := a8 u526 [] trivial
theorem b8x74 : Impossible8 t658 := a8 u658 [] trivial
theorem b8x75 : Impossible8 t659 := a8 u659 [] trivial
theorem b8x76 : Impossible8 t527 := a8 u527 [] trivial
theorem b8x77 : Impossible8 t660 := a8 u660 [] trivial
theorem b8x78 : Impossible8 t661 := a8 u661 [] trivial
theorem b8x79 : Impossible8 t348 := a8 u348 [] trivial
theorem b8x80 : Impossible8 t662 := a8 u662 [] trivial
theorem b8x81 : Impossible8 t663 := a8 u663 [] trivial
theorem b8x82 : Impossible8 t664 := a8 u664 [] trivial
theorem b8x83 : Impossible8 t665 := a8 u665 [] trivial
theorem b8x84 : Impossible8 t666 := a8 u666 [] trivial
theorem b8x85 : Impossible8 t667 := a8 u667 [] trivial
theorem b8x86 : Impossible8 t192 := a8 u192 [] trivial
theorem b8x87 : Impossible8 t193 := a8 u193 [t193] ⟨b9x81,trivial⟩
theorem b8x88 : Impossible8 t668 := a8 u668 [t668] ⟨b9x82,trivial⟩
theorem b8x89 : Impossible8 t669 := a8 u669 [] trivial
theorem b8x90 : Impossible8 t194 := a8 u194 [] trivial
theorem b8x91 : Impossible8 t670 := a8 u670 [] trivial
theorem b8x92 : Impossible8 t671 := a8 u671 [] trivial
theorem b8x93 : Impossible8 t196 := a8 u196 [] trivial
theorem b8x94 : Impossible8 t352 := a8 u352 [] trivial
theorem b8x95 : Impossible8 t538 := a8 u538 [t538] ⟨b9x83,trivial⟩
theorem b8x96 : Impossible8 t672 := a8 u672 [t672] ⟨b9x84,trivial⟩
theorem b8x97 : Impossible8 t673 := a8 u673 [t673] ⟨b9x85,trivial⟩
theorem b8x98 : Impossible8 t674 := a8 u674 [] trivial
theorem b8x99 : Impossible8 t539 := a8 u539 [] trivial
theorem b8x100 : Impossible8 t675 := a8 u675 [] trivial
theorem b8x101 : Impossible8 t676 := a8 u676 [] trivial
theorem b8x102 : Impossible8 t540 := a8 u540 [] trivial
theorem b8x103 : Impossible8 t677 := a8 u677 [] trivial
theorem b8x104 : Impossible8 t678 := a8 u678 [] trivial
theorem b8x105 : Impossible8 t200 := a8 u200 [] trivial
theorem b8x106 : Impossible8 t201 := a8 u201 [t201,t806] ⟨b9x86,b9x95,trivial⟩
theorem b8x107 : Impossible8 t356 := a8 u356 [t356,t804] ⟨b9x87,b9x90,trivial⟩
theorem b8x108 : Impossible8 t679 := a8 u679 [t679,t803] ⟨b9x88,b9x89,trivial⟩
theorem b8x109 : Impossible8 t542 := a8 u542 [t542] ⟨b9x91,trivial⟩
theorem b8x110 : Impossible8 t680 := a8 u680 [t680] ⟨b9x92,trivial⟩
theorem b8x111 : Impossible8 t681 := a8 u681 [t681,t805] ⟨b9x93,b9x94,trivial⟩
theorem b8x112 : Impossible8 t357 := a8 u357 [] trivial
theorem b8x113 : Impossible8 t682 := a8 u682 [t807] ⟨b9x96,trivial⟩
theorem b8x114 : Impossible8 t543 := a8 u543 [] trivial
theorem b8x115 : Impossible8 t683 := a8 u683 [] trivial
theorem b8x116 : Impossible8 t684 := a8 u684 [] trivial
theorem b8x117 : Impossible8 t202 := a8 u202 [] trivial
theorem b8x118 : Impossible8 t358 := a8 u358 [] trivial
theorem b8x119 : Impossible8 t685 := a8 u685 [] trivial
theorem b8x120 : Impossible8 t544 := a8 u544 [] trivial
theorem b8x121 : Impossible8 t686 := a8 u686 [] trivial
theorem b8x122 : Impossible8 t687 := a8 u687 [] trivial
theorem b8x123 : Impossible8 t688 := a8 u688 [] trivial
theorem b8x124 : Impossible8 t204 := a8 u204 [] trivial
theorem b8x125 : Impossible8 t360 := a8 u360 [] trivial
theorem b8x126 : Impossible8 t361 := a8 u361 [t361,t809] ⟨b9x97,b9x100,trivial⟩
theorem b8x127 : Impossible8 t689 := a8 u689 [t689,t808] ⟨b9x98,b9x99,trivial⟩
theorem b8x128 : Impossible8 t546 := a8 u546 [t546] ⟨b9x101,trivial⟩
theorem b8x129 : Impossible8 t690 := a8 u690 [t690] ⟨b9x102,trivial⟩
theorem b8x130 : Impossible8 t691 := a8 u691 [t691] ⟨b9x103,trivial⟩
theorem b8x131 : Impossible8 t362 := a8 u362 [] trivial
theorem b8x132 : Impossible8 t692 := a8 u692 [] trivial
theorem b8x133 : Impossible8 t693 := a8 u693 [] trivial
theorem b8x134 : Impossible8 t694 := a8 u694 [t810] ⟨b9x104,trivial⟩
theorem b8x135 : Impossible8 t547 := a8 u547 [] trivial
theorem b8x136 : Impossible8 t695 := a8 u695 [] trivial
theorem b8x137 : Impossible8 t696 := a8 u696 [] trivial
theorem b8x138 : Impossible8 t697 := a8 u697 [] trivial
theorem b8x139 : Impossible8 t548 := a8 u548 [] trivial
theorem b8x140 : Impossible8 t698 := a8 u698 [] trivial
theorem b8x141 : Impossible8 t699 := a8 u699 [] trivial
theorem b8x142 : Impossible8 t700 := a8 u700 [] trivial
theorem b8x143 : Impossible8 t701 := a8 u701 [] trivial
theorem b8x144 : Impossible8 t364 := a8 u364 [] trivial
theorem b8x145 : Impossible8 t702 := a8 u702 [] trivial
theorem b8x146 : Impossible8 t549 := a8 u549 [] trivial
theorem b8x147 : Impossible8 t703 := a8 u703 [] trivial
theorem b8x148 : Impossible8 t704 := a8 u704 [] trivial
theorem b8x149 : Impossible8 t705 := a8 u705 [] trivial
theorem b8x150 : Impossible8 t706 := a8 u706 [] trivial
theorem b8x151 : Impossible8 t367 := a8 u367 [] trivial
theorem b8x152 : Impossible8 t707 := a8 u707 [] trivial
theorem b8x153 : Impossible8 t708 := a8 u708 [] trivial
theorem b8x154 : Impossible8 t709 := a8 u709 [] trivial
theorem b8x155 : Impossible8 t710 := a8 u710 [] trivial
theorem b8x156 : Impossible8 t711 := a8 u711 [] trivial
theorem b8x157 : Impossible8 t208 := a8 u208 [] trivial
theorem b8x158 : Impossible8 t372 := a8 u372 [] trivial
theorem b8x159 : Impossible8 t373 := a8 u373 [] trivial
theorem b8x160 : Impossible8 t558 := a8 u558 [t558,t812] ⟨b9x105,b9x108,trivial⟩
theorem b8x161 : Impossible8 t712 := a8 u712 [t712,t811] ⟨b9x106,b9x107,trivial⟩
theorem b8x162 : Impossible8 t713 := a8 u713 [t713,t813] ⟨b9x109,b9x110,trivial⟩
theorem b8x163 : Impossible8 t559 := a8 u559 [] trivial
theorem b8x164 : Impossible8 t714 := a8 u714 [t714] ⟨b9x111,trivial⟩
theorem b8x165 : Impossible8 t715 := a8 u715 [] trivial
theorem b8x166 : Impossible8 t374 := a8 u374 [] trivial
theorem b8x167 : Impossible8 t716 := a8 u716 [] trivial
theorem b8x168 : Impossible8 t560 := a8 u560 [] trivial
theorem b8x169 : Impossible8 t717 := a8 u717 [] trivial
theorem b8x170 : Impossible8 t561 := a8 u561 [] trivial
theorem b8x171 : Impossible8 t718 := a8 u718 [] trivial
theorem b8x172 : Impossible8 t719 := a8 u719 [] trivial
theorem b8x173 : Impossible8 t562 := a8 u562 [] trivial
theorem b8x174 : Impossible8 t720 := a8 u720 [] trivial
theorem b8x175 : Impossible8 t721 := a8 u721 [] trivial
theorem b8x176 : Impossible8 t722 := a8 u722 [] trivial
theorem b8x177 : Impossible8 t566 := a8 u566 [] trivial
theorem b8x178 : Impossible8 t723 := a8 u723 [] trivial
theorem b8x179 : Impossible8 t724 := a8 u724 [] trivial
theorem b8x180 : Impossible8 t725 := a8 u725 [] trivial
theorem b8x181 : Impossible8 t385 := a8 u385 [] trivial
theorem b8x182 : Impossible8 t726 := a8 u726 [] trivial
theorem b8x183 : Impossible8 t727 := a8 u727 [] trivial
theorem b8x184 : Impossible8 t728 := a8 u728 [] trivial
theorem b8x185 : Impossible8 t729 := a8 u729 [] trivial
theorem b8x186 : Impossible8 t574 := a8 u574 [] trivial
theorem b8x187 : Impossible8 t730 := a8 u730 [] trivial
theorem b8x188 : Impossible8 t731 := a8 u731 [] trivial
theorem b8x189 : Impossible8 t732 := a8 u732 [] trivial
theorem b8x190 : Impossible8 t733 := a8 u733 [] trivial
theorem b8x191 : Impossible8 t230 := a8 u230 [] trivial
theorem b8x192 : Impossible8 t231 := a8 u231 [t231] ⟨b9x112,trivial⟩
theorem b8x193 : Impossible8 t734 := a8 u734 [t734] ⟨b9x113,trivial⟩
theorem b8x194 : Impossible8 t735 := a8 u735 [] trivial
theorem b8x195 : Impossible8 t232 := a8 u232 [] trivial
theorem b8x196 : Impossible8 t438 := a8 u438 [] trivial
theorem b8x197 : Impossible8 t605 := a8 u605 [] trivial
theorem b8x198 : Impossible8 t736 := a8 u736 [t736] ⟨b9x114,trivial⟩
theorem b8x199 : Impossible8 t737 := a8 u737 [] trivial
theorem b8x200 : Impossible8 t738 := a8 u738 [] trivial
theorem b8x201 : Impossible8 t739 := a8 u739 [] trivial
theorem b8x202 : Impossible8 t234 := a8 u234 [] trivial
theorem b8x203 : Impossible8 t235 := a8 u235 [t235] ⟨b9x115,trivial⟩
theorem b8x204 : Impossible8 t740 := a8 u740 [t740] ⟨b9x116,trivial⟩
theorem b8x205 : Impossible8 t741 := a8 u741 [] trivial
theorem b8x206 : Impossible8 t236 := a8 u236 [] trivial
theorem b8x207 : Impossible8 t440 := a8 u440 [] trivial
theorem b8x208 : Impossible8 t742 := a8 u742 [] trivial
theorem b8x209 : Impossible8 t743 := a8 u743 [] trivial
theorem b8x210 : Impossible8 t744 := a8 u744 [] trivial
theorem b8x211 : Impossible8 t745 := a8 u745 [] trivial
theorem b8x212 : Impossible8 t607 := a8 u607 [] trivial
theorem b8x213 : Impossible8 t746 := a8 u746 [] trivial
theorem b8x214 : Impossible8 t747 := a8 u747 [] trivial
theorem b8x215 : Impossible8 t748 := a8 u748 [] trivial
theorem b8x216 : Impossible8 t448 := a8 u448 [] trivial
theorem b8x217 : Impossible8 t749 := a8 u749 [] trivial
theorem b8x218 : Impossible8 t750 := a8 u750 [] trivial
theorem b8x219 : Impossible8 t751 := a8 u751 [] trivial
theorem b8x220 : Impossible8 t247 := a8 u247 [] trivial
theorem b8x221 : Impossible8 t752 := a8 u752 [] trivial
theorem b8x222 : Impossible8 t753 := a8 u753 [] trivial
theorem b8x223 : Impossible8 t754 := a8 u754 [] trivial
end OzanSearch.Flat

namespace OzanSearch.Flat
open ReplayData
abbrev Impossible7 (T : Finset ℕ) := ¬feasible 70016 T
theorem a7 {T : Finset ℕ} (us : List ℕ) (C : List (Finset ℕ)) (h : rejectedAt 140032 C) (c : entryCheck w l7 70016 ⟨T,us,C⟩ = true := by decide +kernel) : Impossible7 T := directRow _ _ _ (by decide) (by decide +kernel) _ _ _ h c
theorem b7x0 : Impossible7 t182 := a7 u182 [] trivial
theorem b7x1 : Impossible7 t183 := a7 u183 [t183,t633] ⟨b8x0,b8x26,trivial⟩
theorem b7x2 : Impossible7 t184 := a7 u184 [t184,t625] ⟨b8x1,b8x11,trivial⟩
theorem b7x3 : Impossible7 t185 := a7 u185 [t185,t621] ⟨b8x2,b8x4,trivial⟩
theorem b7x4 : Impossible7 t503 := a7 u503 [t503] ⟨b8x3,trivial⟩
theorem b7x5 : Impossible7 t337 := a7 u337 [t337,t622] ⟨b8x5,b8x6,trivial⟩
theorem b7x6 : Impossible7 t504 := a7 u504 [t504,t623] ⟨b8x7,b8x8,trivial⟩
theorem b7x7 : Impossible7 t505 := a7 u505 [t505,t624] ⟨b8x9,b8x10,trivial⟩
theorem b7x8 : Impossible7 t186 := a7 u186 [t186,t629] ⟨b8x12,b8x19,trivial⟩
theorem b7x9 : Impossible7 t338 := a7 u338 [t338,t626] ⟨b8x13,b8x14,trivial⟩
theorem b7x10 : Impossible7 t506 := a7 u506 [t506,t627] ⟨b8x15,b8x16,trivial⟩
theorem b7x11 : Impossible7 t507 := a7 u507 [t507,t628] ⟨b8x17,b8x18,trivial⟩
theorem b7x12 : Impossible7 t339 := a7 u339 [t339,t630] ⟨b8x20,b8x21,trivial⟩
theorem b7x13 : Impossible7 t508 := a7 u508 [t508,t631] ⟨b8x22,b8x23,trivial⟩
theorem b7x14 : Impossible7 t509 := a7 u509 [t509,t632] ⟨b8x24,b8x25,trivial⟩
theorem b7x15 : Impossible7 t187 := a7 u187 [t655] ⟨b8x66,trivial⟩
theorem b7x16 : Impossible7 t188 := a7 u188 [t188,t644] ⟨b8x27,b8x48,trivial⟩
theorem b7x17 : Impossible7 t340 := a7 u340 [t340,t639] ⟨b8x28,b8x39,trivial⟩
theorem b7x18 : Impossible7 t341 := a7 u341 [t341,t635] ⟨b8x29,b8x32,trivial⟩
theorem b7x19 : Impossible7 t510 := a7 u510 [t510,t634] ⟨b8x30,b8x31,trivial⟩
theorem b7x20 : Impossible7 t511 := a7 u511 [t511,t637] ⟨b8x33,b8x36,trivial⟩
theorem b7x21 : Impossible7 t512 := a7 u512 [t512,t636] ⟨b8x34,b8x35,trivial⟩
theorem b7x22 : Impossible7 t513 := a7 u513 [t513,t638] ⟨b8x37,b8x38,trivial⟩
theorem b7x23 : Impossible7 t342 := a7 u342 [t342,t640] ⟨b8x40,b8x41,trivial⟩
theorem b7x24 : Impossible7 t514 := a7 u514 [t514,t641] ⟨b8x42,b8x43,trivial⟩
theorem b7x25 : Impossible7 t515 := a7 u515 [t515,t642] ⟨b8x44,b8x45,trivial⟩
theorem b7x26 : Impossible7 t516 := a7 u516 [t516,t643] ⟨b8x46,b8x47,trivial⟩
theorem b7x27 : Impossible7 t343 := a7 u343 [t343,t650] ⟨b8x49,b8x60,trivial⟩
theorem b7x28 : Impossible7 t344 := a7 u344 [t344,t646] ⟨b8x50,b8x53,trivial⟩
theorem b7x29 : Impossible7 t517 := a7 u517 [t517,t645] ⟨b8x51,b8x52,trivial⟩
theorem b7x30 : Impossible7 t518 := a7 u518 [t518,t648] ⟨b8x54,b8x57,trivial⟩
theorem b7x31 : Impossible7 t519 := a7 u519 [t519,t647] ⟨b8x55,b8x56,trivial⟩
theorem b7x32 : Impossible7 t520 := a7 u520 [t520,t649] ⟨b8x58,b8x59,trivial⟩
theorem b7x33 : Impossible7 t345 := a7 u345 [t345,t651] ⟨b8x61,b8x62,trivial⟩
theorem b7x34 : Impossible7 t521 := a7 u521 [t652] ⟨b8x63,trivial⟩
theorem b7x35 : Impossible7 t522 := a7 u522 [t653] ⟨b8x64,trivial⟩
theorem b7x36 : Impossible7 t523 := a7 u523 [t654] ⟨b8x65,trivial⟩
theorem b7x37 : Impossible7 t189 := a7 u189 [t666] ⟨b8x84,trivial⟩
theorem b7x38 : Impossible7 t346 := a7 u346 [t346,t661] ⟨b8x67,b8x78,trivial⟩
theorem b7x39 : Impossible7 t347 := a7 u347 [t347,t657] ⟨b8x68,b8x71,trivial⟩
theorem b7x40 : Impossible7 t524 := a7 u524 [t524,t656] ⟨b8x69,b8x70,trivial⟩
theorem b7x41 : Impossible7 t525 := a7 u525 [t525,t659] ⟨b8x72,b8x75,trivial⟩
theorem b7x42 : Impossible7 t526 := a7 u526 [t526,t658] ⟨b8x73,b8x74,trivial⟩
theorem b7x43 : Impossible7 t527 := a7 u527 [t527,t660] ⟨b8x76,b8x77,trivial⟩
theorem b7x44 : Impossible7 t348 := a7 u348 [t348,t662] ⟨b8x79,b8x80,trivial⟩
theorem b7x45 : Impossible7 t528 := a7 u528 [t663] ⟨b8x81,trivial⟩
theorem b7x46 : Impossible7 t529 := a7 u529 [t664] ⟨b8x82,trivial⟩
theorem b7x47 : Impossible7 t530 := a7 u530 [t665] ⟨b8x83,trivial⟩
theorem b7x48 : Impossible7 t349 := a7 u349 [] trivial
theorem b7x49 : Impossible7 t350 := a7 u350 [] trivial
theorem b7x50 : Impossible7 t531 := a7 u531 [t667] ⟨b8x85,trivial⟩
theorem b7x51 : Impossible7 t532 := a7 u532 [] trivial
theorem b7x52 : Impossible7 t533 := a7 u533 [] trivial
theorem b7x53 : Impossible7 t534 := a7 u534 [] trivial
theorem b7x54 : Impossible7 t351 := a7 u351 [] trivial
theorem b7x55 : Impossible7 t535 := a7 u535 [] trivial
theorem b7x56 : Impossible7 t536 := a7 u536 [] trivial
theorem b7x57 : Impossible7 t537 := a7 u537 [] trivial
theorem b7x58 : Impossible7 t190 := a7 u190 [] trivial
theorem b7x59 : Impossible7 t191 := a7 u191 [t671] ⟨b8x92,trivial⟩
theorem b7x60 : Impossible7 t192 := a7 u192 [t192,t669] ⟨b8x86,b8x89,trivial⟩
theorem b7x61 : Impossible7 t193 := a7 u193 [t193,t668] ⟨b8x87,b8x88,trivial⟩
theorem b7x62 : Impossible7 t194 := a7 u194 [t194,t670] ⟨b8x90,b8x91,trivial⟩
theorem b7x63 : Impossible7 t195 := a7 u195 [] trivial
theorem b7x64 : Impossible7 t196 := a7 u196 [t196,t674] ⟨b8x93,b8x98,trivial⟩
theorem b7x65 : Impossible7 t352 := a7 u352 [t352,t673] ⟨b8x94,b8x97,trivial⟩
theorem b7x66 : Impossible7 t538 := a7 u538 [t538,t672] ⟨b8x95,b8x96,trivial⟩
theorem b7x67 : Impossible7 t353 := a7 u353 [t676] ⟨b8x101,trivial⟩
theorem b7x68 : Impossible7 t539 := a7 u539 [t539,t675] ⟨b8x99,b8x100,trivial⟩
theorem b7x69 : Impossible7 t197 := a7 u197 [] trivial
theorem b7x70 : Impossible7 t354 := a7 u354 [t678] ⟨b8x104,trivial⟩
theorem b7x71 : Impossible7 t540 := a7 u540 [t540,t677] ⟨b8x102,b8x103,trivial⟩
theorem b7x72 : Impossible7 t355 := a7 u355 [] trivial
theorem b7x73 : Impossible7 t541 := a7 u541 [] trivial
theorem b7x74 : Impossible7 t198 := a7 u198 [] trivial
theorem b7x75 : Impossible7 t199 := a7 u199 [] trivial
theorem b7x76 : Impossible7 t200 := a7 u200 [t200,t684] ⟨b8x105,b8x116,trivial⟩
theorem b7x77 : Impossible7 t201 := a7 u201 [t201,t681] ⟨b8x106,b8x111,trivial⟩
theorem b7x78 : Impossible7 t356 := a7 u356 [t356,t679] ⟨b8x107,b8x108,trivial⟩
theorem b7x79 : Impossible7 t542 := a7 u542 [t542,t680] ⟨b8x109,b8x110,trivial⟩
theorem b7x80 : Impossible7 t357 := a7 u357 [t357,t682] ⟨b8x112,b8x113,trivial⟩
theorem b7x81 : Impossible7 t543 := a7 u543 [t543,t683] ⟨b8x114,b8x115,trivial⟩
theorem b7x82 : Impossible7 t202 := a7 u202 [t202,t687] ⟨b8x117,b8x122,trivial⟩
theorem b7x83 : Impossible7 t358 := a7 u358 [t358,t685] ⟨b8x118,b8x119,trivial⟩
theorem b7x84 : Impossible7 t544 := a7 u544 [t544,t686] ⟨b8x120,b8x121,trivial⟩
theorem b7x85 : Impossible7 t359 := a7 u359 [t688] ⟨b8x123,trivial⟩
theorem b7x86 : Impossible7 t545 := a7 u545 [] trivial
theorem b7x87 : Impossible7 t203 := a7 u203 [] trivial
theorem b7x88 : Impossible7 t204 := a7 u204 [t204,t699,t700,t701] ⟨b8x124,b8x141,b8x142,b8x143,trivial⟩
theorem b7x89 : Impossible7 t360 := a7 u360 [t360,t691] ⟨b8x125,b8x130,trivial⟩
theorem b7x90 : Impossible7 t361 := a7 u361 [t361,t689] ⟨b8x126,b8x127,trivial⟩
theorem b7x91 : Impossible7 t546 := a7 u546 [t546,t690] ⟨b8x128,b8x129,trivial⟩
theorem b7x92 : Impossible7 t362 := a7 u362 [t362,t692,t693,t694] ⟨b8x131,b8x132,b8x133,b8x134,trivial⟩
theorem b7x93 : Impossible7 t547 := a7 u547 [t547,t695,t696,t697] ⟨b8x135,b8x136,b8x137,b8x138,trivial⟩
theorem b7x94 : Impossible7 t548 := a7 u548 [t548,t698] ⟨b8x139,b8x140,trivial⟩
theorem b7x95 : Impossible7 t363 := a7 u363 [t704] ⟨b8x148,trivial⟩
theorem b7x96 : Impossible7 t364 := a7 u364 [t364,t702] ⟨b8x144,b8x145,trivial⟩
theorem b7x97 : Impossible7 t549 := a7 u549 [t549,t703] ⟨b8x146,b8x147,trivial⟩
theorem b7x98 : Impossible7 t365 := a7 u365 [t705,t706] ⟨b8x149,b8x150,trivial⟩
theorem b7x99 : Impossible7 t550 := a7 u550 [] trivial
theorem b7x100 : Impossible7 t551 := a7 u551 [] trivial
theorem b7x101 : Impossible7 t205 := a7 u205 [] trivial
theorem b7x102 : Impossible7 t366 := a7 u366 [t709] ⟨b8x154,trivial⟩
theorem b7x103 : Impossible7 t367 := a7 u367 [t367,t707] ⟨b8x151,b8x152,trivial⟩
theorem b7x104 : Impossible7 t552 := a7 u552 [t708] ⟨b8x153,trivial⟩
theorem b7x105 : Impossible7 t368 := a7 u368 [t710,t711] ⟨b8x155,b8x156,trivial⟩
theorem b7x106 : Impossible7 t553 := a7 u553 [] trivial
theorem b7x107 : Impossible7 t554 := a7 u554 [] trivial
theorem b7x108 : Impossible7 t369 := a7 u369 [] trivial
theorem b7x109 : Impossible7 t370 := a7 u370 [] trivial
theorem b7x110 : Impossible7 t555 := a7 u555 [] trivial
theorem b7x111 : Impossible7 t371 := a7 u371 [] trivial
theorem b7x112 : Impossible7 t556 := a7 u556 [] trivial
theorem b7x113 : Impossible7 t557 := a7 u557 [] trivial
theorem b7x114 : Impossible7 t206 := a7 u206 [] trivial
theorem b7x115 : Impossible7 t207 := a7 u207 [] trivial
theorem b7x116 : Impossible7 t208 := a7 u208 [t208,t719] ⟨b8x157,b8x172,trivial⟩
theorem b7x117 : Impossible7 t372 := a7 u372 [t372,t715] ⟨b8x158,b8x165,trivial⟩
theorem b7x118 : Impossible7 t373 := a7 u373 [t373,t713] ⟨b8x159,b8x162,trivial⟩
theorem b7x119 : Impossible7 t558 := a7 u558 [t558,t712] ⟨b8x160,b8x161,trivial⟩
theorem b7x120 : Impossible7 t559 := a7 u559 [t559,t714] ⟨b8x163,b8x164,trivial⟩
theorem b7x121 : Impossible7 t374 := a7 u374 [t374,t716] ⟨b8x166,b8x167,trivial⟩
theorem b7x122 : Impossible7 t560 := a7 u560 [t560,t717] ⟨b8x168,b8x169,trivial⟩
theorem b7x123 : Impossible7 t561 := a7 u561 [t561,t718] ⟨b8x170,b8x171,trivial⟩
theorem b7x124 : Impossible7 t375 := a7 u375 [] trivial
theorem b7x125 : Impossible7 t376 := a7 u376 [t721] ⟨b8x175,trivial⟩
theorem b7x126 : Impossible7 t562 := a7 u562 [t562,t720] ⟨b8x173,b8x174,trivial⟩
theorem b7x127 : Impossible7 t563 := a7 u563 [t722] ⟨b8x176,trivial⟩
theorem b7x128 : Impossible7 t377 := a7 u377 [] trivial
theorem b7x129 : Impossible7 t564 := a7 u564 [] trivial
theorem b7x130 : Impossible7 t565 := a7 u565 [] trivial
theorem b7x131 : Impossible7 t209 := a7 u209 [] trivial
theorem b7x132 : Impossible7 t378 := a7 u378 [] trivial
theorem b7x133 : Impossible7 t379 := a7 u379 [t724] ⟨b8x179,trivial⟩
theorem b7x134 : Impossible7 t566 := a7 u566 [t566,t723] ⟨b8x177,b8x178,trivial⟩
theorem b7x135 : Impossible7 t567 := a7 u567 [t725] ⟨b8x180,trivial⟩
theorem b7x136 : Impossible7 t380 := a7 u380 [] trivial
theorem b7x137 : Impossible7 t568 := a7 u568 [] trivial
theorem b7x138 : Impossible7 t569 := a7 u569 [] trivial
theorem b7x139 : Impossible7 t381 := a7 u381 [] trivial
theorem b7x140 : Impossible7 t382 := a7 u382 [] trivial
theorem b7x141 : Impossible7 t570 := a7 u570 [] trivial
theorem b7x142 : Impossible7 t571 := a7 u571 [] trivial
theorem b7x143 : Impossible7 t383 := a7 u383 [] trivial
theorem b7x144 : Impossible7 t210 := a7 u210 [] trivial
theorem b7x145 : Impossible7 t211 := a7 u211 [] trivial
theorem b7x146 : Impossible7 t384 := a7 u384 [t729] ⟨b8x185,trivial⟩
theorem b7x147 : Impossible7 t385 := a7 u385 [t385,t726] ⟨b8x181,b8x182,trivial⟩
theorem b7x148 : Impossible7 t572 := a7 u572 [t727] ⟨b8x183,trivial⟩
theorem b7x149 : Impossible7 t573 := a7 u573 [t728] ⟨b8x184,trivial⟩
theorem b7x150 : Impossible7 t386 := a7 u386 [] trivial
theorem b7x151 : Impossible7 t387 := a7 u387 [t731] ⟨b8x188,trivial⟩
theorem b7x152 : Impossible7 t574 := a7 u574 [t574,t730] ⟨b8x186,b8x187,trivial⟩
theorem b7x153 : Impossible7 t575 := a7 u575 [] trivial
theorem b7x154 : Impossible7 t576 := a7 u576 [t732] ⟨b8x189,trivial⟩
theorem b7x155 : Impossible7 t577 := a7 u577 [t733] ⟨b8x190,trivial⟩
theorem b7x156 : Impossible7 t388 := a7 u388 [] trivial
theorem b7x157 : Impossible7 t578 := a7 u578 [] trivial
theorem b7x158 : Impossible7 t579 := a7 u579 [] trivial
theorem b7x159 : Impossible7 t580 := a7 u580 [] trivial
theorem b7x160 : Impossible7 t389 := a7 u389 [] trivial
theorem b7x161 : Impossible7 t390 := a7 u390 [] trivial
theorem b7x162 : Impossible7 t581 := a7 u581 [] trivial
theorem b7x163 : Impossible7 t582 := a7 u582 [] trivial
theorem b7x164 : Impossible7 t391 := a7 u391 [] trivial
theorem b7x165 : Impossible7 t392 := a7 u392 [] trivial
theorem b7x166 : Impossible7 t583 := a7 u583 [] trivial
theorem b7x167 : Impossible7 t584 := a7 u584 [] trivial
theorem b7x168 : Impossible7 t585 := a7 u585 [] trivial
theorem b7x169 : Impossible7 t586 := a7 u586 [] trivial
theorem b7x170 : Impossible7 t393 := a7 u393 [] trivial
theorem b7x171 : Impossible7 t587 := a7 u587 [] trivial
theorem b7x172 : Impossible7 t588 := a7 u588 [] trivial
theorem b7x173 : Impossible7 t589 := a7 u589 [] trivial
theorem b7x174 : Impossible7 t212 := a7 u212 [] trivial
theorem b7x175 : Impossible7 t394 := a7 u394 [] trivial
theorem b7x176 : Impossible7 t395 := a7 u395 [] trivial
theorem b7x177 : Impossible7 t590 := a7 u590 [] trivial
theorem b7x178 : Impossible7 t591 := a7 u591 [] trivial
theorem b7x179 : Impossible7 t396 := a7 u396 [] trivial
theorem b7x180 : Impossible7 t397 := a7 u397 [] trivial
theorem b7x181 : Impossible7 t592 := a7 u592 [] trivial
theorem b7x182 : Impossible7 t593 := a7 u593 [] trivial
theorem b7x183 : Impossible7 t594 := a7 u594 [] trivial
theorem b7x184 : Impossible7 t595 := a7 u595 [] trivial
theorem b7x185 : Impossible7 t398 := a7 u398 [] trivial
theorem b7x186 : Impossible7 t596 := a7 u596 [] trivial
theorem b7x187 : Impossible7 t597 := a7 u597 [] trivial
theorem b7x188 : Impossible7 t598 := a7 u598 [] trivial
theorem b7x189 : Impossible7 t400 := a7 u400 [] trivial
theorem b7x190 : Impossible7 t402 := a7 u402 [] trivial
theorem b7x191 : Impossible7 t599 := a7 u599 [] trivial
theorem b7x192 : Impossible7 t215 := a7 u215 [] trivial
theorem b7x193 : Impossible7 t404 := a7 u404 [] trivial
theorem b7x194 : Impossible7 t600 := a7 u600 [] trivial
theorem b7x195 : Impossible7 t601 := a7 u601 [] trivial
theorem b7x196 : Impossible7 t405 := a7 u405 [] trivial
theorem b7x197 : Impossible7 t407 := a7 u407 [] trivial
theorem b7x198 : Impossible7 t602 := a7 u602 [] trivial
theorem b7x199 : Impossible7 t603 := a7 u603 [] trivial
theorem b7x200 : Impossible7 t604 := a7 u604 [] trivial
theorem b7x201 : Impossible7 t408 := a7 u408 [] trivial
theorem b7x202 : Impossible7 t219 := a7 u219 [] trivial
theorem b7x203 : Impossible7 t414 := a7 u414 [] trivial
theorem b7x204 : Impossible7 t417 := a7 u417 [] trivial
theorem b7x205 : Impossible7 t228 := a7 u228 [] trivial
theorem b7x206 : Impossible7 t229 := a7 u229 [] trivial
theorem b7x207 : Impossible7 t230 := a7 u230 [t230,t735] ⟨b8x191,b8x194,trivial⟩
theorem b7x208 : Impossible7 t231 := a7 u231 [t231,t734] ⟨b8x192,b8x193,trivial⟩
theorem b7x209 : Impossible7 t232 := a7 u232 [t232,t738] ⟨b8x195,b8x200,trivial⟩
theorem b7x210 : Impossible7 t438 := a7 u438 [t438,t737] ⟨b8x196,b8x199,trivial⟩
theorem b7x211 : Impossible7 t605 := a7 u605 [t605,t736] ⟨b8x197,b8x198,trivial⟩
theorem b7x212 : Impossible7 t439 := a7 u439 [] trivial
theorem b7x213 : Impossible7 t606 := a7 u606 [t739] ⟨b8x201,trivial⟩
theorem b7x214 : Impossible7 t233 := a7 u233 [] trivial
theorem b7x215 : Impossible7 t234 := a7 u234 [t234,t741] ⟨b8x202,b8x205,trivial⟩
theorem b7x216 : Impossible7 t235 := a7 u235 [t235,t740] ⟨b8x203,b8x204,trivial⟩
theorem b7x217 : Impossible7 t236 := a7 u236 [t236,t743] ⟨b8x206,b8x209,trivial⟩
theorem b7x218 : Impossible7 t440 := a7 u440 [t440,t742] ⟨b8x207,b8x208,trivial⟩
theorem b7x219 : Impossible7 t441 := a7 u441 [t744] ⟨b8x210,trivial⟩
theorem b7x220 : Impossible7 t237 := a7 u237 [] trivial
theorem b7x221 : Impossible7 t238 := a7 u238 [t745] ⟨b8x211,trivial⟩
theorem b7x222 : Impossible7 t239 := a7 u239 [] trivial
theorem b7x223 : Impossible7 t442 := a7 u442 [] trivial
theorem b7x224 : Impossible7 t443 := a7 u443 [t747] ⟨b8x214,trivial⟩
theorem b7x225 : Impossible7 t607 := a7 u607 [t607,t746] ⟨b8x212,b8x213,trivial⟩
theorem b7x226 : Impossible7 t608 := a7 u608 [t748] ⟨b8x215,trivial⟩
theorem b7x227 : Impossible7 t444 := a7 u444 [] trivial
theorem b7x228 : Impossible7 t609 := a7 u609 [] trivial
theorem b7x229 : Impossible7 t445 := a7 u445 [] trivial
theorem b7x230 : Impossible7 t446 := a7 u446 [] trivial
theorem b7x231 : Impossible7 t610 := a7 u610 [] trivial
theorem b7x232 : Impossible7 t611 := a7 u611 [] trivial
theorem b7x233 : Impossible7 t447 := a7 u447 [] trivial
theorem b7x234 : Impossible7 t612 := a7 u612 [] trivial
theorem b7x235 : Impossible7 t241 := a7 u241 [] trivial
theorem b7x236 : Impossible7 t242 := a7 u242 [t750,t751] ⟨b8x218,b8x219,trivial⟩
theorem b7x237 : Impossible7 t448 := a7 u448 [t448,t749] ⟨b8x216,b8x217,trivial⟩
theorem b7x238 : Impossible7 t449 := a7 u449 [] trivial
theorem b7x239 : Impossible7 t243 := a7 u243 [] trivial
theorem b7x240 : Impossible7 t450 := a7 u450 [] trivial
theorem b7x241 : Impossible7 t451 := a7 u451 [] trivial
theorem b7x242 : Impossible7 t613 := a7 u613 [] trivial
theorem b7x243 : Impossible7 t452 := a7 u452 [] trivial
theorem b7x244 : Impossible7 t614 := a7 u614 [] trivial
theorem b7x245 : Impossible7 t245 := a7 u245 [] trivial
theorem b7x246 : Impossible7 t246 := a7 u246 [] trivial
theorem b7x247 : Impossible7 t247 := a7 u247 [t247,t752] ⟨b8x220,b8x221,trivial⟩
theorem b7x248 : Impossible7 t248 := a7 u248 [] trivial
theorem b7x249 : Impossible7 t454 := a7 u454 [t753] ⟨b8x222,trivial⟩
theorem b7x250 : Impossible7 t455 := a7 u455 [] trivial
theorem b7x251 : Impossible7 t249 := a7 u249 [] trivial
theorem b7x252 : Impossible7 t250 := a7 u250 [] trivial
theorem b7x253 : Impossible7 t251 := a7 u251 [] trivial
theorem b7x254 : Impossible7 t456 := a7 u456 [] trivial
theorem b7x255 : Impossible7 t457 := a7 u457 [t754] ⟨b8x223,trivial⟩
theorem b7x256 : Impossible7 t458 := a7 u458 [] trivial
theorem b7x257 : Impossible7 t459 := a7 u459 [] trivial
theorem b7x258 : Impossible7 t460 := a7 u460 [] trivial
theorem b7x259 : Impossible7 t461 := a7 u461 [] trivial
theorem b7x260 : Impossible7 t254 := a7 u254 [] trivial
theorem b7x261 : Impossible7 t255 := a7 u255 [] trivial
theorem b7x262 : Impossible7 t462 := a7 u462 [] trivial
theorem b7x263 : Impossible7 t463 := a7 u463 [] trivial
theorem b7x264 : Impossible7 t615 := a7 u615 [] trivial
theorem b7x265 : Impossible7 t616 := a7 u616 [] trivial
theorem b7x266 : Impossible7 t464 := a7 u464 [] trivial
theorem b7x267 : Impossible7 t617 := a7 u617 [] trivial
theorem b7x268 : Impossible7 t466 := a7 u466 [] trivial
theorem b7x269 : Impossible7 t618 := a7 u618 [] trivial
theorem b7x270 : Impossible7 t257 := a7 u257 [] trivial
theorem b7x271 : Impossible7 t468 := a7 u468 [] trivial
theorem b7x272 : Impossible7 t469 := a7 u469 [] trivial
theorem b7x273 : Impossible7 t471 := a7 u471 [] trivial
theorem b7x274 : Impossible7 t619 := a7 u619 [] trivial
theorem b7x275 : Impossible7 t620 := a7 u620 [] trivial
theorem b7x276 : Impossible7 t472 := a7 u472 [] trivial
theorem b7x277 : Impossible7 t261 := a7 u261 [] trivial
end OzanSearch.Flat

namespace OzanSearch.Flat
open ReplayData
abbrev Impossible6 (T : Finset ℕ) := ¬feasible 35008 T
theorem a6 {T : Finset ℕ} (us : List ℕ) (C : List (Finset ℕ)) (h : rejectedAt 70016 C) (c : entryCheck w l6 35008 ⟨T,us,C⟩ = true := by decide +kernel) : Impossible6 T := directRow _ _ _ (by decide) (by decide +kernel) _ _ _ h c
theorem b6x0 : Impossible6 t152 := a6 u152 [] trivial
theorem b6x1 : Impossible6 t179 := a6 u179 [] trivial
theorem b6x2 : Impossible6 t182 := a6 u182 [t182,t535,t536,t537] ⟨b7x0,b7x55,b7x56,b7x57,trivial⟩
theorem b6x3 : Impossible6 t183 := a6 u183 [t183,t508,t509] ⟨b7x1,b7x13,b7x14,trivial⟩
theorem b6x4 : Impossible6 t184 := a6 u184 [t184,t504,t505] ⟨b7x2,b7x6,b7x7,trivial⟩
theorem b6x5 : Impossible6 t185 := a6 u185 [t185,t503] ⟨b7x3,b7x4,trivial⟩
theorem b6x6 : Impossible6 t337 := a6 u337 [t337] ⟨b7x5,trivial⟩
theorem b6x7 : Impossible6 t186 := a6 u186 [t186,t506,t507] ⟨b7x8,b7x10,b7x11,trivial⟩
theorem b6x8 : Impossible6 t338 := a6 u338 [t338] ⟨b7x9,trivial⟩
theorem b6x9 : Impossible6 t339 := a6 u339 [t339] ⟨b7x12,trivial⟩
theorem b6x10 : Impossible6 t187 := a6 u187 [t187,t521,t522,t523] ⟨b7x15,b7x34,b7x35,b7x36,trivial⟩
theorem b6x11 : Impossible6 t188 := a6 u188 [t188,t514,t515,t516] ⟨b7x16,b7x24,b7x25,b7x26,trivial⟩
theorem b6x12 : Impossible6 t340 := a6 u340 [t340,t511,t512,t513] ⟨b7x17,b7x20,b7x21,b7x22,trivial⟩
theorem b6x13 : Impossible6 t341 := a6 u341 [t341,t510] ⟨b7x18,b7x19,trivial⟩
theorem b6x14 : Impossible6 t342 := a6 u342 [t342] ⟨b7x23,trivial⟩
theorem b6x15 : Impossible6 t343 := a6 u343 [t343,t518,t519,t520] ⟨b7x27,b7x30,b7x31,b7x32,trivial⟩
theorem b6x16 : Impossible6 t344 := a6 u344 [t344,t517] ⟨b7x28,b7x29,trivial⟩
theorem b6x17 : Impossible6 t345 := a6 u345 [t345] ⟨b7x33,trivial⟩
theorem b6x18 : Impossible6 t189 := a6 u189 [t189,t528,t529,t530] ⟨b7x37,b7x45,b7x46,b7x47,trivial⟩
theorem b6x19 : Impossible6 t346 := a6 u346 [t346,t525,t526,t527] ⟨b7x38,b7x41,b7x42,b7x43,trivial⟩
theorem b6x20 : Impossible6 t347 := a6 u347 [t347,t524] ⟨b7x39,b7x40,trivial⟩
theorem b6x21 : Impossible6 t348 := a6 u348 [t348] ⟨b7x44,trivial⟩
theorem b6x22 : Impossible6 t349 := a6 u349 [t349,t532,t533,t534] ⟨b7x48,b7x51,b7x52,b7x53,trivial⟩
theorem b6x23 : Impossible6 t350 := a6 u350 [t350,t531] ⟨b7x49,b7x50,trivial⟩
theorem b6x24 : Impossible6 t351 := a6 u351 [t351] ⟨b7x54,trivial⟩
theorem b6x25 : Impossible6 t190 := a6 u190 [t190] ⟨b7x58,trivial⟩
theorem b6x26 : Impossible6 t191 := a6 u191 [t191] ⟨b7x59,trivial⟩
theorem b6x27 : Impossible6 t192 := a6 u192 [t192] ⟨b7x60,trivial⟩
theorem b6x28 : Impossible6 t193 := a6 u193 [t193] ⟨b7x61,trivial⟩
theorem b6x29 : Impossible6 t194 := a6 u194 [t194] ⟨b7x62,trivial⟩
theorem b6x30 : Impossible6 t195 := a6 u195 [t195] ⟨b7x63,trivial⟩
theorem b6x31 : Impossible6 t196 := a6 u196 [t196] ⟨b7x64,trivial⟩
theorem b6x32 : Impossible6 t352 := a6 u352 [t352,t538] ⟨b7x65,b7x66,trivial⟩
theorem b6x33 : Impossible6 t353 := a6 u353 [t353,t539] ⟨b7x67,b7x68,trivial⟩
theorem b6x34 : Impossible6 t197 := a6 u197 [t197] ⟨b7x69,trivial⟩
theorem b6x35 : Impossible6 t354 := a6 u354 [t354,t540] ⟨b7x70,b7x71,trivial⟩
theorem b6x36 : Impossible6 t355 := a6 u355 [t355,t541] ⟨b7x72,b7x73,trivial⟩
theorem b6x37 : Impossible6 t198 := a6 u198 [t198,t556,t557] ⟨b7x74,b7x112,b7x113,trivial⟩
theorem b6x38 : Impossible6 t199 := a6 u199 [t199,t545] ⟨b7x75,b7x86,trivial⟩
theorem b6x39 : Impossible6 t200 := a6 u200 [t200,t543] ⟨b7x76,b7x81,trivial⟩
theorem b6x40 : Impossible6 t201 := a6 u201 [t201,t542] ⟨b7x77,b7x79,trivial⟩
theorem b6x41 : Impossible6 t356 := a6 u356 [t356] ⟨b7x78,trivial⟩
theorem b6x42 : Impossible6 t357 := a6 u357 [t357] ⟨b7x80,trivial⟩
theorem b6x43 : Impossible6 t202 := a6 u202 [t202,t544] ⟨b7x82,b7x84,trivial⟩
theorem b6x44 : Impossible6 t358 := a6 u358 [t358] ⟨b7x83,trivial⟩
theorem b6x45 : Impossible6 t359 := a6 u359 [t359] ⟨b7x85,trivial⟩
theorem b6x46 : Impossible6 t203 := a6 u203 [t203,t550,t551] ⟨b7x87,b7x99,b7x100,trivial⟩
theorem b6x47 : Impossible6 t204 := a6 u204 [t204,t547,t548] ⟨b7x88,b7x93,b7x94,trivial⟩
theorem b6x48 : Impossible6 t360 := a6 u360 [t360,t546] ⟨b7x89,b7x91,trivial⟩
theorem b6x49 : Impossible6 t361 := a6 u361 [t361] ⟨b7x90,trivial⟩
theorem b6x50 : Impossible6 t362 := a6 u362 [t362] ⟨b7x92,trivial⟩
theorem b6x51 : Impossible6 t363 := a6 u363 [t363,t549] ⟨b7x95,b7x97,trivial⟩
theorem b6x52 : Impossible6 t364 := a6 u364 [t364] ⟨b7x96,trivial⟩
theorem b6x53 : Impossible6 t365 := a6 u365 [t365] ⟨b7x98,trivial⟩
theorem b6x54 : Impossible6 t205 := a6 u205 [t205,t553,t554] ⟨b7x101,b7x106,b7x107,trivial⟩
theorem b6x55 : Impossible6 t366 := a6 u366 [t366,t552] ⟨b7x102,b7x104,trivial⟩
theorem b6x56 : Impossible6 t367 := a6 u367 [t367] ⟨b7x103,trivial⟩
theorem b6x57 : Impossible6 t368 := a6 u368 [t368] ⟨b7x105,trivial⟩
theorem b6x58 : Impossible6 t369 := a6 u369 [t369,t555] ⟨b7x108,b7x110,trivial⟩
theorem b6x59 : Impossible6 t370 := a6 u370 [t370] ⟨b7x109,trivial⟩
theorem b6x60 : Impossible6 t371 := a6 u371 [t371] ⟨b7x111,trivial⟩
theorem b6x61 : Impossible6 t206 := a6 u206 [t206] ⟨b7x114,trivial⟩
theorem b6x62 : Impossible6 t207 := a6 u207 [t207,t564,t565] ⟨b7x115,b7x129,b7x130,trivial⟩
theorem b6x63 : Impossible6 t208 := a6 u208 [t208,t560,t561] ⟨b7x116,b7x122,b7x123,trivial⟩
theorem b6x64 : Impossible6 t372 := a6 u372 [t372,t559] ⟨b7x117,b7x120,trivial⟩
theorem b6x65 : Impossible6 t373 := a6 u373 [t373,t558] ⟨b7x118,b7x119,trivial⟩
theorem b6x66 : Impossible6 t374 := a6 u374 [t374] ⟨b7x121,trivial⟩
theorem b6x67 : Impossible6 t375 := a6 u375 [t375,t563] ⟨b7x124,b7x127,trivial⟩
theorem b6x68 : Impossible6 t376 := a6 u376 [t376,t562] ⟨b7x125,b7x126,trivial⟩
theorem b6x69 : Impossible6 t377 := a6 u377 [t377] ⟨b7x128,trivial⟩
theorem b6x70 : Impossible6 t209 := a6 u209 [t209,t568,t569] ⟨b7x131,b7x137,b7x138,trivial⟩
theorem b6x71 : Impossible6 t378 := a6 u378 [t378,t567] ⟨b7x132,b7x135,trivial⟩
theorem b6x72 : Impossible6 t379 := a6 u379 [t379,t566] ⟨b7x133,b7x134,trivial⟩
theorem b6x73 : Impossible6 t380 := a6 u380 [t380] ⟨b7x136,trivial⟩
theorem b6x74 : Impossible6 t381 := a6 u381 [t381,t571] ⟨b7x139,b7x142,trivial⟩
theorem b6x75 : Impossible6 t382 := a6 u382 [t382,t570] ⟨b7x140,b7x141,trivial⟩
theorem b6x76 : Impossible6 t383 := a6 u383 [t383] ⟨b7x143,trivial⟩
theorem b6x77 : Impossible6 t210 := a6 u210 [t210,t587,t588,t589] ⟨b7x144,b7x171,b7x172,b7x173,trivial⟩
theorem b6x78 : Impossible6 t211 := a6 u211 [t211,t578,t579,t580] ⟨b7x145,b7x157,b7x158,b7x159,trivial⟩
theorem b6x79 : Impossible6 t384 := a6 u384 [t384,t572,t573] ⟨b7x146,b7x148,b7x149,trivial⟩
theorem b6x80 : Impossible6 t385 := a6 u385 [t385] ⟨b7x147,trivial⟩
theorem b6x81 : Impossible6 t386 := a6 u386 [t386,t575,t576,t577] ⟨b7x150,b7x153,b7x154,b7x155,trivial⟩
theorem b6x82 : Impossible6 t387 := a6 u387 [t387,t574] ⟨b7x151,b7x152,trivial⟩
theorem b6x83 : Impossible6 t388 := a6 u388 [t388] ⟨b7x156,trivial⟩
theorem b6x84 : Impossible6 t389 := a6 u389 [t389,t581,t582] ⟨b7x160,b7x162,b7x163,trivial⟩
theorem b6x85 : Impossible6 t390 := a6 u390 [t390] ⟨b7x161,trivial⟩
theorem b6x86 : Impossible6 t391 := a6 u391 [t391,t584,t585,t586] ⟨b7x164,b7x167,b7x168,b7x169,trivial⟩
theorem b6x87 : Impossible6 t392 := a6 u392 [t392,t583] ⟨b7x165,b7x166,trivial⟩
theorem b6x88 : Impossible6 t393 := a6 u393 [t393] ⟨b7x170,trivial⟩
theorem b6x89 : Impossible6 t212 := a6 u212 [t212,t596,t597,t598] ⟨b7x174,b7x186,b7x187,b7x188,trivial⟩
theorem b6x90 : Impossible6 t394 := a6 u394 [t394,t590,t591] ⟨b7x175,b7x177,b7x178,trivial⟩
theorem b6x91 : Impossible6 t395 := a6 u395 [t395] ⟨b7x176,trivial⟩
theorem b6x92 : Impossible6 t396 := a6 u396 [t396,t593,t594,t595] ⟨b7x179,b7x182,b7x183,b7x184,trivial⟩
theorem b6x93 : Impossible6 t397 := a6 u397 [t397,t592] ⟨b7x180,b7x181,trivial⟩
theorem b6x94 : Impossible6 t398 := a6 u398 [t398] ⟨b7x185,trivial⟩
theorem b6x95 : Impossible6 t399 := a6 u399 [] trivial
theorem b6x96 : Impossible6 t400 := a6 u400 [t400] ⟨b7x189,trivial⟩
theorem b6x97 : Impossible6 t401 := a6 u401 [] trivial
theorem b6x98 : Impossible6 t402 := a6 u402 [t402,t599] ⟨b7x190,b7x191,trivial⟩
theorem b6x99 : Impossible6 t403 := a6 u403 [] trivial
theorem b6x100 : Impossible6 t213 := a6 u213 [] trivial
theorem b6x101 : Impossible6 t214 := a6 u214 [] trivial
theorem b6x102 : Impossible6 t215 := a6 u215 [t215,t600,t601] ⟨b7x192,b7x194,b7x195,trivial⟩
theorem b6x103 : Impossible6 t404 := a6 u404 [t404] ⟨b7x193,trivial⟩
theorem b6x104 : Impossible6 t405 := a6 u405 [t405] ⟨b7x196,trivial⟩
theorem b6x105 : Impossible6 t216 := a6 u216 [] trivial
theorem b6x106 : Impossible6 t406 := a6 u406 [t603,t604] ⟨b7x199,b7x200,trivial⟩
theorem b6x107 : Impossible6 t407 := a6 u407 [t407,t602] ⟨b7x197,b7x198,trivial⟩
theorem b6x108 : Impossible6 t408 := a6 u408 [t408] ⟨b7x201,trivial⟩
theorem b6x109 : Impossible6 t409 := a6 u409 [] trivial
theorem b6x110 : Impossible6 t410 := a6 u410 [] trivial
theorem b6x111 : Impossible6 t411 := a6 u411 [] trivial
theorem b6x112 : Impossible6 t217 := a6 u217 [] trivial
theorem b6x113 : Impossible6 t218 := a6 u218 [] trivial
theorem b6x114 : Impossible6 t219 := a6 u219 [t219] ⟨b7x202,trivial⟩
theorem b6x115 : Impossible6 t220 := a6 u220 [] trivial
theorem b6x116 : Impossible6 t412 := a6 u412 [] trivial
theorem b6x117 : Impossible6 t413 := a6 u413 [] trivial
theorem b6x118 : Impossible6 t221 := a6 u221 [] trivial
theorem b6x119 : Impossible6 t222 := a6 u222 [] trivial
theorem b6x120 : Impossible6 t223 := a6 u223 [] trivial
theorem b6x121 : Impossible6 t414 := a6 u414 [t414] ⟨b7x203,trivial⟩
theorem b6x122 : Impossible6 t415 := a6 u415 [] trivial
theorem b6x123 : Impossible6 t224 := a6 u224 [] trivial
theorem b6x124 : Impossible6 t416 := a6 u416 [] trivial
theorem b6x125 : Impossible6 t417 := a6 u417 [t417] ⟨b7x204,trivial⟩
theorem b6x126 : Impossible6 t418 := a6 u418 [] trivial
theorem b6x127 : Impossible6 t419 := a6 u419 [] trivial
theorem b6x128 : Impossible6 t420 := a6 u420 [] trivial
theorem b6x129 : Impossible6 t421 := a6 u421 [] trivial
theorem b6x130 : Impossible6 t225 := a6 u225 [] trivial
theorem b6x131 : Impossible6 t226 := a6 u226 [] trivial
theorem b6x132 : Impossible6 t422 := a6 u422 [] trivial
theorem b6x133 : Impossible6 t423 := a6 u423 [] trivial
theorem b6x134 : Impossible6 t424 := a6 u424 [] trivial
theorem b6x135 : Impossible6 t425 := a6 u425 [] trivial
theorem b6x136 : Impossible6 t426 := a6 u426 [] trivial
theorem b6x137 : Impossible6 t427 := a6 u427 [] trivial
theorem b6x138 : Impossible6 t227 := a6 u227 [] trivial
theorem b6x139 : Impossible6 t428 := a6 u428 [] trivial
theorem b6x140 : Impossible6 t429 := a6 u429 [] trivial
theorem b6x141 : Impossible6 t430 := a6 u430 [] trivial
theorem b6x142 : Impossible6 t431 := a6 u431 [] trivial
theorem b6x143 : Impossible6 t432 := a6 u432 [] trivial
theorem b6x144 : Impossible6 t433 := a6 u433 [] trivial
theorem b6x145 : Impossible6 t434 := a6 u434 [] trivial
theorem b6x146 : Impossible6 t435 := a6 u435 [] trivial
theorem b6x147 : Impossible6 t436 := a6 u436 [] trivial
theorem b6x148 : Impossible6 t437 := a6 u437 [] trivial
theorem b6x149 : Impossible6 t153 := a6 u153 [] trivial
theorem b6x150 : Impossible6 t180 := a6 u180 [] trivial
theorem b6x151 : Impossible6 t228 := a6 u228 [t228,t612] ⟨b7x205,b7x234,trivial⟩
theorem b6x152 : Impossible6 t229 := a6 u229 [t229] ⟨b7x206,trivial⟩
theorem b6x153 : Impossible6 t230 := a6 u230 [t230] ⟨b7x207,trivial⟩
theorem b6x154 : Impossible6 t231 := a6 u231 [t231] ⟨b7x208,trivial⟩
theorem b6x155 : Impossible6 t232 := a6 u232 [t232] ⟨b7x209,trivial⟩
theorem b6x156 : Impossible6 t438 := a6 u438 [t438,t605] ⟨b7x210,b7x211,trivial⟩
theorem b6x157 : Impossible6 t439 := a6 u439 [t439,t606] ⟨b7x212,b7x213,trivial⟩
theorem b6x158 : Impossible6 t233 := a6 u233 [t233] ⟨b7x214,trivial⟩
theorem b6x159 : Impossible6 t234 := a6 u234 [t234] ⟨b7x215,trivial⟩
theorem b6x160 : Impossible6 t235 := a6 u235 [t235] ⟨b7x216,trivial⟩
theorem b6x161 : Impossible6 t236 := a6 u236 [t236] ⟨b7x217,trivial⟩
theorem b6x162 : Impossible6 t440 := a6 u440 [t440] ⟨b7x218,trivial⟩
theorem b6x163 : Impossible6 t441 := a6 u441 [t441] ⟨b7x219,trivial⟩
theorem b6x164 : Impossible6 t237 := a6 u237 [t237] ⟨b7x220,trivial⟩
theorem b6x165 : Impossible6 t238 := a6 u238 [t238] ⟨b7x221,trivial⟩
theorem b6x166 : Impossible6 t239 := a6 u239 [t239,t609] ⟨b7x222,b7x228,trivial⟩
theorem b6x167 : Impossible6 t442 := a6 u442 [t442,t608] ⟨b7x223,b7x226,trivial⟩
theorem b6x168 : Impossible6 t443 := a6 u443 [t443,t607] ⟨b7x224,b7x225,trivial⟩
theorem b6x169 : Impossible6 t444 := a6 u444 [t444] ⟨b7x227,trivial⟩
theorem b6x170 : Impossible6 t445 := a6 u445 [t445,t611] ⟨b7x229,b7x232,trivial⟩
theorem b6x171 : Impossible6 t446 := a6 u446 [t446,t610] ⟨b7x230,b7x231,trivial⟩
theorem b6x172 : Impossible6 t447 := a6 u447 [t447] ⟨b7x233,trivial⟩
theorem b6x173 : Impossible6 t240 := a6 u240 [] trivial
theorem b6x174 : Impossible6 t241 := a6 u241 [t241] ⟨b7x235,trivial⟩
theorem b6x175 : Impossible6 t242 := a6 u242 [t242] ⟨b7x236,trivial⟩
theorem b6x176 : Impossible6 t448 := a6 u448 [t448] ⟨b7x237,trivial⟩
theorem b6x177 : Impossible6 t449 := a6 u449 [t449] ⟨b7x238,trivial⟩
theorem b6x178 : Impossible6 t243 := a6 u243 [t243] ⟨b7x239,trivial⟩
theorem b6x179 : Impossible6 t450 := a6 u450 [t450] ⟨b7x240,trivial⟩
theorem b6x180 : Impossible6 t451 := a6 u451 [t451,t613] ⟨b7x241,b7x242,trivial⟩
theorem b6x181 : Impossible6 t452 := a6 u452 [t452] ⟨b7x243,trivial⟩
theorem b6x182 : Impossible6 t453 := a6 u453 [t614] ⟨b7x244,trivial⟩
theorem b6x183 : Impossible6 t244 := a6 u244 [] trivial
theorem b6x184 : Impossible6 t245 := a6 u245 [t245] ⟨b7x245,trivial⟩
theorem b6x185 : Impossible6 t246 := a6 u246 [t246] ⟨b7x246,trivial⟩
theorem b6x186 : Impossible6 t247 := a6 u247 [t247] ⟨b7x247,trivial⟩
theorem b6x187 : Impossible6 t248 := a6 u248 [t248] ⟨b7x248,trivial⟩
theorem b6x188 : Impossible6 t454 := a6 u454 [t454] ⟨b7x249,trivial⟩
theorem b6x189 : Impossible6 t455 := a6 u455 [t455] ⟨b7x250,trivial⟩
theorem b6x190 : Impossible6 t249 := a6 u249 [t249] ⟨b7x251,trivial⟩
theorem b6x191 : Impossible6 t250 := a6 u250 [t250] ⟨b7x252,trivial⟩
theorem b6x192 : Impossible6 t251 := a6 u251 [t251] ⟨b7x253,trivial⟩
theorem b6x193 : Impossible6 t456 := a6 u456 [t456] ⟨b7x254,trivial⟩
theorem b6x194 : Impossible6 t457 := a6 u457 [t457] ⟨b7x255,trivial⟩
theorem b6x195 : Impossible6 t458 := a6 u458 [t458] ⟨b7x256,trivial⟩
theorem b6x196 : Impossible6 t459 := a6 u459 [t459] ⟨b7x257,trivial⟩
theorem b6x197 : Impossible6 t460 := a6 u460 [t460] ⟨b7x258,trivial⟩
theorem b6x198 : Impossible6 t461 := a6 u461 [t461] ⟨b7x259,trivial⟩
theorem b6x199 : Impossible6 t252 := a6 u252 [] trivial
theorem b6x200 : Impossible6 t253 := a6 u253 [] trivial
theorem b6x201 : Impossible6 t254 := a6 u254 [t254] ⟨b7x260,trivial⟩
theorem b6x202 : Impossible6 t255 := a6 u255 [t255,t617] ⟨b7x261,b7x267,trivial⟩
theorem b6x203 : Impossible6 t462 := a6 u462 [t462,t616] ⟨b7x262,b7x265,trivial⟩
theorem b6x204 : Impossible6 t463 := a6 u463 [t463,t615] ⟨b7x263,b7x264,trivial⟩
theorem b6x205 : Impossible6 t464 := a6 u464 [t464] ⟨b7x266,trivial⟩
theorem b6x206 : Impossible6 t465 := a6 u465 [] trivial
theorem b6x207 : Impossible6 t466 := a6 u466 [t466,t618] ⟨b7x268,b7x269,trivial⟩
theorem b6x208 : Impossible6 t467 := a6 u467 [] trivial
theorem b6x209 : Impossible6 t256 := a6 u256 [] trivial
theorem b6x210 : Impossible6 t257 := a6 u257 [t257] ⟨b7x270,trivial⟩
theorem b6x211 : Impossible6 t258 := a6 u258 [] trivial
theorem b6x212 : Impossible6 t468 := a6 u468 [t468] ⟨b7x271,trivial⟩
theorem b6x213 : Impossible6 t469 := a6 u469 [t469] ⟨b7x272,trivial⟩
theorem b6x214 : Impossible6 t470 := a6 u470 [t620] ⟨b7x275,trivial⟩
theorem b6x215 : Impossible6 t471 := a6 u471 [t471,t619] ⟨b7x273,b7x274,trivial⟩
theorem b6x216 : Impossible6 t472 := a6 u472 [t472] ⟨b7x276,trivial⟩
theorem b6x217 : Impossible6 t473 := a6 u473 [] trivial
theorem b6x218 : Impossible6 t474 := a6 u474 [] trivial
theorem b6x219 : Impossible6 t475 := a6 u475 [] trivial
theorem b6x220 : Impossible6 t476 := a6 u476 [] trivial
theorem b6x221 : Impossible6 t477 := a6 u477 [] trivial
theorem b6x222 : Impossible6 t259 := a6 u259 [] trivial
theorem b6x223 : Impossible6 t260 := a6 u260 [] trivial
theorem b6x224 : Impossible6 t261 := a6 u261 [t261] ⟨b7x277,trivial⟩
theorem b6x225 : Impossible6 t478 := a6 u478 [] trivial
theorem b6x226 : Impossible6 t262 := a6 u262 [] trivial
theorem b6x227 : Impossible6 t263 := a6 u263 [] trivial
theorem b6x228 : Impossible6 t479 := a6 u479 [] trivial
theorem b6x229 : Impossible6 t264 := a6 u264 [] trivial
theorem b6x230 : Impossible6 t480 := a6 u480 [] trivial
theorem b6x231 : Impossible6 t481 := a6 u481 [] trivial
theorem b6x232 : Impossible6 t482 := a6 u482 [] trivial
theorem b6x233 : Impossible6 t265 := a6 u265 [] trivial
theorem b6x234 : Impossible6 t266 := a6 u266 [] trivial
theorem b6x235 : Impossible6 t483 := a6 u483 [] trivial
theorem b6x236 : Impossible6 t484 := a6 u484 [] trivial
theorem b6x237 : Impossible6 t485 := a6 u485 [] trivial
theorem b6x238 : Impossible6 t267 := a6 u267 [] trivial
theorem b6x239 : Impossible6 t268 := a6 u268 [] trivial
theorem b6x240 : Impossible6 t269 := a6 u269 [] trivial
theorem b6x241 : Impossible6 t486 := a6 u486 [] trivial
theorem b6x242 : Impossible6 t270 := a6 u270 [] trivial
theorem b6x243 : Impossible6 t487 := a6 u487 [] trivial
theorem b6x244 : Impossible6 t488 := a6 u488 [] trivial
theorem b6x245 : Impossible6 t489 := a6 u489 [] trivial
theorem b6x246 : Impossible6 t271 := a6 u271 [] trivial
theorem b6x247 : Impossible6 t272 := a6 u272 [] trivial
theorem b6x248 : Impossible6 t490 := a6 u490 [] trivial
theorem b6x249 : Impossible6 t491 := a6 u491 [] trivial
theorem b6x250 : Impossible6 t492 := a6 u492 [] trivial
theorem b6x251 : Impossible6 t273 := a6 u273 [] trivial
theorem b6x252 : Impossible6 t493 := a6 u493 [] trivial
theorem b6x253 : Impossible6 t494 := a6 u494 [] trivial
theorem b6x254 : Impossible6 t495 := a6 u495 [] trivial
theorem b6x255 : Impossible6 t496 := a6 u496 [] trivial
theorem b6x256 : Impossible6 t497 := a6 u497 [] trivial
theorem b6x257 : Impossible6 t277 := a6 u277 [] trivial
theorem b6x258 : Impossible6 t498 := a6 u498 [] trivial
theorem b6x259 : Impossible6 t499 := a6 u499 [] trivial
theorem b6x260 : Impossible6 t500 := a6 u500 [] trivial
theorem b6x261 : Impossible6 t501 := a6 u501 [] trivial
theorem b6x262 : Impossible6 t502 := a6 u502 [] trivial
end OzanSearch.Flat

namespace OzanSearch.Flat
open ReplayData
abbrev Impossible5 (T : Finset ℕ) := ¬feasible 17504 T
theorem a5 {T : Finset ℕ} (us : List ℕ) (C : List (Finset ℕ)) (h : rejectedAt 35008 C) (c : entryCheck w l5 17504 ⟨T,us,C⟩ = true := by decide +kernel) : Impossible5 T := directRow _ _ _ (by decide) (by decide +kernel) _ _ _ h c
theorem b5x0 : Impossible5 t0 := a5 u0 [] trivial
theorem b5x1 : Impossible5 t152 := a5 u152 [t152,t433,t434,t435,t436,t437] ⟨b6x0,b6x144,b6x145,b6x146,b6x147,b6x148,trivial⟩
theorem b5x2 : Impossible5 t179 := a5 u179 [t179,t399,t400,t401,t402,t403] ⟨b6x1,b6x95,b6x96,b6x97,b6x98,b6x99,trivial⟩
theorem b5x3 : Impossible5 t182 := a5 u182 [t182,t349,t350,t351] ⟨b6x2,b6x22,b6x23,b6x24,trivial⟩
theorem b5x4 : Impossible5 t183 := a5 u183 [t183,t339] ⟨b6x3,b6x9,trivial⟩
theorem b5x5 : Impossible5 t184 := a5 u184 [t184,t337] ⟨b6x4,b6x6,trivial⟩
theorem b5x6 : Impossible5 t185 := a5 u185 [t185] ⟨b6x5,trivial⟩
theorem b5x7 : Impossible5 t186 := a5 u186 [t186,t338] ⟨b6x7,b6x8,trivial⟩
theorem b5x8 : Impossible5 t187 := a5 u187 [t187,t343,t344,t345] ⟨b6x10,b6x15,b6x16,b6x17,trivial⟩
theorem b5x9 : Impossible5 t188 := a5 u188 [t188,t340,t341,t342] ⟨b6x11,b6x12,b6x13,b6x14,trivial⟩
theorem b5x10 : Impossible5 t189 := a5 u189 [t189,t346,t347,t348] ⟨b6x18,b6x19,b6x20,b6x21,trivial⟩
theorem b5x11 : Impossible5 t190 := a5 u190 [t190,t355] ⟨b6x25,b6x36,trivial⟩
theorem b5x12 : Impossible5 t191 := a5 u191 [t191] ⟨b6x26,trivial⟩
theorem b5x13 : Impossible5 t192 := a5 u192 [t192] ⟨b6x27,trivial⟩
theorem b5x14 : Impossible5 t193 := a5 u193 [t193] ⟨b6x28,trivial⟩
theorem b5x15 : Impossible5 t194 := a5 u194 [t194] ⟨b6x29,trivial⟩
theorem b5x16 : Impossible5 t195 := a5 u195 [t195,t353] ⟨b6x30,b6x33,trivial⟩
theorem b5x17 : Impossible5 t196 := a5 u196 [t196,t352] ⟨b6x31,b6x32,trivial⟩
theorem b5x18 : Impossible5 t197 := a5 u197 [t197,t354] ⟨b6x34,b6x35,trivial⟩
theorem b5x19 : Impossible5 t198 := a5 u198 [t198,t369,t370,t371] ⟨b6x37,b6x58,b6x59,b6x60,trivial⟩
theorem b5x20 : Impossible5 t199 := a5 u199 [t199,t359] ⟨b6x38,b6x45,trivial⟩
theorem b5x21 : Impossible5 t200 := a5 u200 [t200,t357] ⟨b6x39,b6x42,trivial⟩
theorem b5x22 : Impossible5 t201 := a5 u201 [t201,t356] ⟨b6x40,b6x41,trivial⟩
theorem b5x23 : Impossible5 t202 := a5 u202 [t202,t358] ⟨b6x43,b6x44,trivial⟩
theorem b5x24 : Impossible5 t203 := a5 u203 [t203,t363,t364,t365] ⟨b6x46,b6x51,b6x52,b6x53,trivial⟩
theorem b5x25 : Impossible5 t204 := a5 u204 [t204,t360,t361,t362] ⟨b6x47,b6x48,b6x49,b6x50,trivial⟩
theorem b5x26 : Impossible5 t205 := a5 u205 [t205,t366,t367,t368] ⟨b6x54,b6x55,b6x56,b6x57,trivial⟩
theorem b5x27 : Impossible5 t206 := a5 u206 [t206,t381,t382,t383] ⟨b6x61,b6x74,b6x75,b6x76,trivial⟩
theorem b5x28 : Impossible5 t207 := a5 u207 [t207,t375,t376,t377] ⟨b6x62,b6x67,b6x68,b6x69,trivial⟩
theorem b5x29 : Impossible5 t208 := a5 u208 [t208,t372,t373,t374] ⟨b6x63,b6x64,b6x65,b6x66,trivial⟩
theorem b5x30 : Impossible5 t209 := a5 u209 [t209,t378,t379,t380] ⟨b6x70,b6x71,b6x72,b6x73,trivial⟩
theorem b5x31 : Impossible5 t210 := a5 u210 [t210,t389,t390,t391,t392,t393] ⟨b6x77,b6x84,b6x85,b6x86,b6x87,b6x88,trivial⟩
theorem b5x32 : Impossible5 t211 := a5 u211 [t211,t384,t385,t386,t387,t388] ⟨b6x78,b6x79,b6x80,b6x81,b6x82,b6x83,trivial⟩
theorem b5x33 : Impossible5 t212 := a5 u212 [t212,t394,t395,t396,t397,t398] ⟨b6x89,b6x90,b6x91,b6x92,b6x93,b6x94,trivial⟩
theorem b5x34 : Impossible5 t213 := a5 u213 [t213,t409,t410,t411] ⟨b6x100,b6x109,b6x110,b6x111,trivial⟩
theorem b5x35 : Impossible5 t214 := a5 u214 [t214,t405] ⟨b6x101,b6x104,trivial⟩
theorem b5x36 : Impossible5 t215 := a5 u215 [t215,t404] ⟨b6x102,b6x103,trivial⟩
theorem b5x37 : Impossible5 t216 := a5 u216 [t216,t406,t407,t408] ⟨b6x105,b6x106,b6x107,b6x108,trivial⟩
theorem b5x38 : Impossible5 t217 := a5 u217 [t217,t413] ⟨b6x112,b6x117,trivial⟩
theorem b5x39 : Impossible5 t218 := a5 u218 [t218] ⟨b6x113,trivial⟩
theorem b5x40 : Impossible5 t219 := a5 u219 [t219] ⟨b6x114,trivial⟩
theorem b5x41 : Impossible5 t220 := a5 u220 [t220,t412] ⟨b6x115,b6x116,trivial⟩
theorem b5x42 : Impossible5 t221 := a5 u221 [t221,t419,t420,t421] ⟨b6x118,b6x127,b6x128,b6x129,trivial⟩
theorem b5x43 : Impossible5 t222 := a5 u222 [t222,t415] ⟨b6x119,b6x122,trivial⟩
theorem b5x44 : Impossible5 t223 := a5 u223 [t223,t414] ⟨b6x120,b6x121,trivial⟩
theorem b5x45 : Impossible5 t224 := a5 u224 [t224,t416,t417,t418] ⟨b6x123,b6x124,b6x125,b6x126,trivial⟩
theorem b5x46 : Impossible5 t225 := a5 u225 [t225,t425,t426,t427] ⟨b6x130,b6x135,b6x136,b6x137,trivial⟩
theorem b5x47 : Impossible5 t226 := a5 u226 [t226,t422,t423,t424] ⟨b6x131,b6x132,b6x133,b6x134,trivial⟩
theorem b5x48 : Impossible5 t227 := a5 u227 [t227,t428,t429,t430,t431,t432] ⟨b6x138,b6x139,b6x140,b6x141,b6x142,b6x143,trivial⟩
theorem b5x49 : Impossible5 t153 := a5 u153 [t153,t493,t494,t495,t496,t497] ⟨b6x149,b6x252,b6x253,b6x254,b6x255,b6x256,trivial⟩
theorem b5x50 : Impossible5 t180 := a5 u180 [t180,t473,t474,t475,t476,t477] ⟨b6x150,b6x217,b6x218,b6x219,b6x220,b6x221,trivial⟩
theorem b5x51 : Impossible5 t228 := a5 u228 [t228,t445,t446,t447] ⟨b6x151,b6x170,b6x171,b6x172,trivial⟩
theorem b5x52 : Impossible5 t229 := a5 u229 [t229,t439] ⟨b6x152,b6x157,trivial⟩
theorem b5x53 : Impossible5 t230 := a5 u230 [t230] ⟨b6x153,trivial⟩
theorem b5x54 : Impossible5 t231 := a5 u231 [t231] ⟨b6x154,trivial⟩
theorem b5x55 : Impossible5 t232 := a5 u232 [t232,t438] ⟨b6x155,b6x156,trivial⟩
theorem b5x56 : Impossible5 t233 := a5 u233 [t233,t441] ⟨b6x158,b6x163,trivial⟩
theorem b5x57 : Impossible5 t234 := a5 u234 [t234] ⟨b6x159,trivial⟩
theorem b5x58 : Impossible5 t235 := a5 u235 [t235] ⟨b6x160,trivial⟩
theorem b5x59 : Impossible5 t236 := a5 u236 [t236,t440] ⟨b6x161,b6x162,trivial⟩
theorem b5x60 : Impossible5 t237 := a5 u237 [t237] ⟨b6x164,trivial⟩
theorem b5x61 : Impossible5 t238 := a5 u238 [t238] ⟨b6x165,trivial⟩
theorem b5x62 : Impossible5 t239 := a5 u239 [t239,t442,t443,t444] ⟨b6x166,b6x167,b6x168,b6x169,trivial⟩
theorem b5x63 : Impossible5 t240 := a5 u240 [t240,t452,t453] ⟨b6x173,b6x181,b6x182,trivial⟩
theorem b5x64 : Impossible5 t241 := a5 u241 [t241,t449] ⟨b6x174,b6x177,trivial⟩
theorem b5x65 : Impossible5 t242 := a5 u242 [t242,t448] ⟨b6x175,b6x176,trivial⟩
theorem b5x66 : Impossible5 t243 := a5 u243 [t243,t450,t451] ⟨b6x178,b6x179,b6x180,trivial⟩
theorem b5x67 : Impossible5 t244 := a5 u244 [t244,t459,t460,t461] ⟨b6x183,b6x196,b6x197,b6x198,trivial⟩
theorem b5x68 : Impossible5 t245 := a5 u245 [t245,t455] ⟨b6x184,b6x189,trivial⟩
theorem b5x69 : Impossible5 t246 := a5 u246 [t246] ⟨b6x185,trivial⟩
theorem b5x70 : Impossible5 t247 := a5 u247 [t247] ⟨b6x186,trivial⟩
theorem b5x71 : Impossible5 t248 := a5 u248 [t248,t454] ⟨b6x187,b6x188,trivial⟩
theorem b5x72 : Impossible5 t249 := a5 u249 [t249] ⟨b6x190,trivial⟩
theorem b5x73 : Impossible5 t250 := a5 u250 [t250] ⟨b6x191,trivial⟩
theorem b5x74 : Impossible5 t251 := a5 u251 [t251,t456,t457,t458] ⟨b6x192,b6x193,b6x194,b6x195,trivial⟩
theorem b5x75 : Impossible5 t252 := a5 u252 [t252,t465,t466,t467] ⟨b6x199,b6x206,b6x207,b6x208,trivial⟩
theorem b5x76 : Impossible5 t253 := a5 u253 [t253] ⟨b6x200,trivial⟩
theorem b5x77 : Impossible5 t254 := a5 u254 [t254] ⟨b6x201,trivial⟩
theorem b5x78 : Impossible5 t255 := a5 u255 [t255,t462,t463,t464] ⟨b6x202,b6x203,b6x204,b6x205,trivial⟩
theorem b5x79 : Impossible5 t256 := a5 u256 [t256] ⟨b6x209,trivial⟩
theorem b5x80 : Impossible5 t257 := a5 u257 [t257] ⟨b6x210,trivial⟩
theorem b5x81 : Impossible5 t258 := a5 u258 [t258,t468,t469,t470,t471,t472] ⟨b6x211,b6x212,b6x213,b6x214,b6x215,b6x216,trivial⟩
theorem b5x82 : Impossible5 t259 := a5 u259 [t259,t480,t481,t482] ⟨b6x222,b6x230,b6x231,b6x232,trivial⟩
theorem b5x83 : Impossible5 t260 := a5 u260 [t260,t478] ⟨b6x223,b6x225,trivial⟩
theorem b5x84 : Impossible5 t261 := a5 u261 [t261] ⟨b6x224,trivial⟩
theorem b5x85 : Impossible5 t262 := a5 u262 [t262,t479] ⟨b6x226,b6x228,trivial⟩
theorem b5x86 : Impossible5 t263 := a5 u263 [t263] ⟨b6x227,trivial⟩
theorem b5x87 : Impossible5 t264 := a5 u264 [t264] ⟨b6x229,trivial⟩
theorem b5x88 : Impossible5 t265 := a5 u265 [t265,t484,t485] ⟨b6x233,b6x236,b6x237,trivial⟩
theorem b5x89 : Impossible5 t266 := a5 u266 [t266,t483] ⟨b6x234,b6x235,trivial⟩
theorem b5x90 : Impossible5 t267 := a5 u267 [t267,t487,t488,t489] ⟨b6x238,b6x243,b6x244,b6x245,trivial⟩
theorem b5x91 : Impossible5 t268 := a5 u268 [t268,t486] ⟨b6x239,b6x241,trivial⟩
theorem b5x92 : Impossible5 t269 := a5 u269 [t269] ⟨b6x240,trivial⟩
theorem b5x93 : Impossible5 t270 := a5 u270 [t270] ⟨b6x242,trivial⟩
theorem b5x94 : Impossible5 t271 := a5 u271 [t271,t490,t491,t492] ⟨b6x246,b6x248,b6x249,b6x250,trivial⟩
theorem b5x95 : Impossible5 t272 := a5 u272 [t272] ⟨b6x247,trivial⟩
theorem b5x96 : Impossible5 t273 := a5 u273 [t273] ⟨b6x251,trivial⟩
theorem b5x97 : Impossible5 t181 := a5 u181 [] trivial
theorem b5x98 : Impossible5 t274 := a5 u274 [] trivial
theorem b5x99 : Impossible5 t275 := a5 u275 [] trivial
theorem b5x100 : Impossible5 t276 := a5 u276 [] trivial
theorem b5x101 : Impossible5 t277 := a5 u277 [t277,t498] ⟨b6x257,b6x258,trivial⟩
theorem b5x102 : Impossible5 t278 := a5 u278 [] trivial
theorem b5x103 : Impossible5 t279 := a5 u279 [] trivial
theorem b5x104 : Impossible5 t280 := a5 u280 [] trivial
theorem b5x105 : Impossible5 t281 := a5 u281 [t499] ⟨b6x259,trivial⟩
theorem b5x106 : Impossible5 t282 := a5 u282 [t500,t501,t502] ⟨b6x260,b6x261,b6x262,trivial⟩
theorem b5x107 : Impossible5 t283 := a5 u283 [] trivial
theorem b5x108 : Impossible5 t284 := a5 u284 [] trivial
theorem b5x109 : Impossible5 t285 := a5 u285 [] trivial
theorem b5x110 : Impossible5 t286 := a5 u286 [] trivial
theorem b5x111 : Impossible5 t287 := a5 u287 [] trivial
theorem b5x112 : Impossible5 t288 := a5 u288 [] trivial
theorem b5x113 : Impossible5 t289 := a5 u289 [] trivial
theorem b5x114 : Impossible5 t290 := a5 u290 [] trivial
theorem b5x115 : Impossible5 t291 := a5 u291 [] trivial
theorem b5x116 : Impossible5 t292 := a5 u292 [] trivial
theorem b5x117 : Impossible5 t293 := a5 u293 [] trivial
theorem b5x118 : Impossible5 t294 := a5 u294 [] trivial
theorem b5x119 : Impossible5 t295 := a5 u295 [] trivial
theorem b5x120 : Impossible5 t296 := a5 u296 [] trivial
theorem b5x121 : Impossible5 t297 := a5 u297 [] trivial
theorem b5x122 : Impossible5 t298 := a5 u298 [] trivial
theorem b5x123 : Impossible5 t299 := a5 u299 [] trivial
theorem b5x124 : Impossible5 t300 := a5 u300 [] trivial
theorem b5x125 : Impossible5 t301 := a5 u301 [] trivial
theorem b5x126 : Impossible5 t302 := a5 u302 [] trivial
theorem b5x127 : Impossible5 t303 := a5 u303 [] trivial
theorem b5x128 : Impossible5 t304 := a5 u304 [] trivial
theorem b5x129 : Impossible5 t305 := a5 u305 [] trivial
theorem b5x130 : Impossible5 t306 := a5 u306 [] trivial
theorem b5x131 : Impossible5 t307 := a5 u307 [] trivial
theorem b5x132 : Impossible5 t308 := a5 u308 [] trivial
theorem b5x133 : Impossible5 t309 := a5 u309 [] trivial
theorem b5x134 : Impossible5 t310 := a5 u310 [] trivial
theorem b5x135 : Impossible5 t311 := a5 u311 [] trivial
theorem b5x136 : Impossible5 t312 := a5 u312 [] trivial
theorem b5x137 : Impossible5 t313 := a5 u313 [] trivial
theorem b5x138 : Impossible5 t314 := a5 u314 [] trivial
theorem b5x139 : Impossible5 t315 := a5 u315 [] trivial
theorem b5x140 : Impossible5 t316 := a5 u316 [] trivial
theorem b5x141 : Impossible5 t317 := a5 u317 [] trivial
theorem b5x142 : Impossible5 t318 := a5 u318 [] trivial
theorem b5x143 : Impossible5 t319 := a5 u319 [] trivial
theorem b5x144 : Impossible5 t320 := a5 u320 [] trivial
theorem b5x145 : Impossible5 t321 := a5 u321 [] trivial
theorem b5x146 : Impossible5 t322 := a5 u322 [] trivial
theorem b5x147 : Impossible5 t323 := a5 u323 [] trivial
theorem b5x148 : Impossible5 t324 := a5 u324 [] trivial
theorem b5x149 : Impossible5 t325 := a5 u325 [] trivial
theorem b5x150 : Impossible5 t326 := a5 u326 [] trivial
theorem b5x151 : Impossible5 t327 := a5 u327 [] trivial
theorem b5x152 : Impossible5 t328 := a5 u328 [] trivial
theorem b5x153 : Impossible5 t329 := a5 u329 [] trivial
theorem b5x154 : Impossible5 t330 := a5 u330 [] trivial
theorem b5x155 : Impossible5 t331 := a5 u331 [] trivial
theorem b5x156 : Impossible5 t332 := a5 u332 [] trivial
theorem b5x157 : Impossible5 t333 := a5 u333 [] trivial
theorem b5x158 : Impossible5 t334 := a5 u334 [] trivial
theorem b5x159 : Impossible5 t335 := a5 u335 [] trivial
theorem b5x160 : Impossible5 t336 := a5 u336 [] trivial
end OzanSearch.Flat

namespace OzanSearch.Flat
open ReplayData
abbrev Impossible4 (T : Finset ℕ) := ¬feasible 8752 T
theorem a4 {T : Finset ℕ} (us : List ℕ) (C : List (Finset ℕ)) (h : rejectedAt 17504 C) (c : entryCheck w l4 8752 ⟨T,us,C⟩ = true := by decide +kernel) : Impossible4 T := directRow _ _ _ (by decide) (by decide +kernel) _ _ _ h c
theorem b4x0 : Impossible4 t0 := a4 u0 [t0,t317,t318,t319,t320,t321,t322,t323,t324,t325,t326,t327,t328,t329,t330,t331,t332,t333,t334,t335,t336] ⟨b5x0,b5x141,b5x142,b5x143,b5x144,b5x145,b5x146,b5x147,b5x148,b5x149,b5x150,b5x151,b5x152,b5x153,b5x154,b5x155,b5x156,b5x157,b5x158,b5x159,b5x160,trivial⟩
theorem b4x1 : Impossible4 t152 := a4 u152 [t152,t213,t214,t215,t216,t217,t218,t219,t220,t221,t222,t223,t224,t225,t226,t227] ⟨b5x1,b5x34,b5x35,b5x36,b5x37,b5x38,b5x39,b5x40,b5x41,b5x42,b5x43,b5x44,b5x45,b5x46,b5x47,b5x48,trivial⟩
theorem b4x2 : Impossible4 t179 := a4 u179 [t179,t182,t183,t184,t185,t186,t187,t188,t189,t190,t191,t192,t193,t194,t195,t196,t197,t198,t199,t200,t201,t202,t203,t204,t205,t206,t207,t208,t209,t210,t211,t212] ⟨b5x2,b5x3,b5x4,b5x5,b5x6,b5x7,b5x8,b5x9,b5x10,b5x11,b5x12,b5x13,b5x14,b5x15,b5x16,b5x17,b5x18,b5x19,b5x20,b5x21,b5x22,b5x23,b5x24,b5x25,b5x26,b5x27,b5x28,b5x29,b5x30,b5x31,b5x32,b5x33,trivial⟩
theorem b4x3 : Impossible4 t153 := a4 u153 [t153,t259,t260,t261,t262,t263,t264,t265,t266,t267,t268,t269,t270,t271,t272,t273] ⟨b5x49,b5x82,b5x83,b5x84,b5x85,b5x86,b5x87,b5x88,b5x89,b5x90,b5x91,b5x92,b5x93,b5x94,b5x95,b5x96,trivial⟩
theorem b4x4 : Impossible4 t180 := a4 u180 [t180,t228,t229,t230,t231,t232,t233,t234,t235,t236,t237,t238,t239,t240,t241,t242,t243,t244,t245,t246,t247,t248,t249,t250,t251,t252,t253,t254,t255,t256,t257,t258] ⟨b5x50,b5x51,b5x52,b5x53,b5x54,b5x55,b5x56,b5x57,b5x58,b5x59,b5x60,b5x61,b5x62,b5x63,b5x64,b5x65,b5x66,b5x67,b5x68,b5x69,b5x70,b5x71,b5x72,b5x73,b5x74,b5x75,b5x76,b5x77,b5x78,b5x79,b5x80,b5x81,trivial⟩
theorem b4x5 : Impossible4 t181 := a4 u181 [t181,t274,t275,t276,t277,t278,t279,t280,t281,t282,t283,t284,t285,t286,t287,t288,t289,t290,t291,t292,t293,t294,t295,t296,t297,t298,t299,t300,t301,t302,t303,t304,t305,t306,t307,t308,t309,t310,t311,t312,t313,t314,t315,t316] ⟨b5x97,b5x98,b5x99,b5x100,b5x101,b5x102,b5x103,b5x104,b5x105,b5x106,b5x107,b5x108,b5x109,b5x110,b5x111,b5x112,b5x113,b5x114,b5x115,b5x116,b5x117,b5x118,b5x119,b5x120,b5x121,b5x122,b5x123,b5x124,b5x125,b5x126,b5x127,b5x128,b5x129,b5x130,b5x131,b5x132,b5x133,b5x134,b5x135,b5x136,b5x137,b5x138,b5x139,b5x140,trivial⟩
end OzanSearch.Flat

namespace OzanSearch.Flat
open ReplayData
abbrev Impossible3 (T : Finset ℕ) := ¬feasible 4376 T
theorem a3 {T : Finset ℕ} (us : List ℕ) (C : List (Finset ℕ)) (h : rejectedAt 8752 C) (c : entryCheck w l3 4376 ⟨T,us,C⟩ = true := by decide +kernel) : Impossible3 T := directRow _ _ _ (by decide) (by decide +kernel) _ _ _ h c
theorem b3x0 : Impossible3 t0 := a3 u0 [t0,t181] ⟨b4x0,b4x5,trivial⟩
theorem b3x1 : Impossible3 t152 := a3 u152 [t152,t179] ⟨b4x1,b4x2,trivial⟩
theorem b3x2 : Impossible3 t153 := a3 u153 [t153,t180] ⟨b4x3,b4x4,trivial⟩
end OzanSearch.Flat

namespace OzanSearch.Flat
open ReplayData
abbrev Impossible2 (T : Finset ℕ) := ¬feasible 2188 T
theorem a2 {T : Finset ℕ} (us : List ℕ) (C : List (Finset ℕ)) (h : rejectedAt 4376 C) (c : entryCheck w l2 2188 ⟨T,us,C⟩ = true := by decide +kernel) : Impossible2 T := directRow _ _ _ (by decide) (by decide +kernel) _ _ _ h c
theorem b2x0 : Impossible2 t0 := a2 u0 [t0] ⟨b3x0,trivial⟩
theorem b2x1 : Impossible2 t152 := a2 u152 [t152] ⟨b3x1,trivial⟩
theorem b2x2 : Impossible2 t153 := a2 u153 [t153] ⟨b3x2,trivial⟩
theorem b2x3 : Impossible2 t1 := a2 u1 [] trivial
theorem b2x4 : Impossible2 t98 := a2 u98 [] trivial
theorem b2x5 : Impossible2 t99 := a2 u99 [] trivial
theorem b2x6 : Impossible2 t154 := a2 u154 [] trivial
theorem b2x7 : Impossible2 t155 := a2 u155 [] trivial
theorem b2x8 : Impossible2 t100 := a2 u100 [] trivial
theorem b2x9 : Impossible2 t156 := a2 u156 [] trivial
theorem b2x10 : Impossible2 t157 := a2 u157 [] trivial
theorem b2x11 : Impossible2 t102 := a2 u102 [] trivial
theorem b2x12 : Impossible2 t158 := a2 u158 [] trivial
theorem b2x13 : Impossible2 t159 := a2 u159 [] trivial
theorem b2x14 : Impossible2 t160 := a2 u160 [] trivial
theorem b2x15 : Impossible2 t161 := a2 u161 [] trivial
theorem b2x16 : Impossible2 t162 := a2 u162 [] trivial
theorem b2x17 : Impossible2 t163 := a2 u163 [] trivial
theorem b2x18 : Impossible2 t164 := a2 u164 [] trivial
theorem b2x19 : Impossible2 t165 := a2 u165 [] trivial
theorem b2x20 : Impossible2 t166 := a2 u166 [] trivial
theorem b2x21 : Impossible2 t104 := a2 u104 [] trivial
theorem b2x22 : Impossible2 t167 := a2 u167 [] trivial
theorem b2x23 : Impossible2 t168 := a2 u168 [] trivial
theorem b2x24 : Impossible2 t169 := a2 u169 [] trivial
theorem b2x25 : Impossible2 t170 := a2 u170 [] trivial
theorem b2x26 : Impossible2 t171 := a2 u171 [] trivial
theorem b2x27 : Impossible2 t172 := a2 u172 [] trivial
theorem b2x28 : Impossible2 t173 := a2 u173 [] trivial
theorem b2x29 : Impossible2 t174 := a2 u174 [] trivial
theorem b2x30 : Impossible2 t175 := a2 u175 [] trivial
theorem b2x31 : Impossible2 t176 := a2 u176 [] trivial
theorem b2x32 : Impossible2 t177 := a2 u177 [] trivial
theorem b2x33 : Impossible2 t13 := a2 u13 [] trivial
theorem b2x34 : Impossible2 t112 := a2 u112 [] trivial
theorem b2x35 : Impossible2 t113 := a2 u113 [] trivial
theorem b2x36 : Impossible2 t114 := a2 u114 [] trivial
theorem b2x37 : Impossible2 t116 := a2 u116 [] trivial
theorem b2x38 : Impossible2 t119 := a2 u119 [] trivial
theorem b2x39 : Impossible2 t178 := a2 u178 [] trivial
end OzanSearch.Flat

namespace OzanSearch.Flat
open ReplayData
abbrev Impossible1 (T : Finset ℕ) := ¬feasible 1094 T
theorem a1 {T : Finset ℕ} (us : List ℕ) (C : List (Finset ℕ)) (h : rejectedAt 2188 C) (c : entryCheck w l1 1094 ⟨T,us,C⟩ = true := by decide +kernel) : Impossible1 T := directRow _ _ _ (by decide) (by decide +kernel) _ _ _ h c
theorem b1x0 : Impossible1 t0 := a1 u0 [t0,t152,t153] ⟨b2x0,b2x1,b2x2,trivial⟩
theorem b1x1 : Impossible1 t1 := a1 u1 [t1,t157] ⟨b2x3,b2x10,trivial⟩
theorem b1x2 : Impossible1 t98 := a1 u98 [t98,t155] ⟨b2x4,b2x7,trivial⟩
theorem b1x3 : Impossible1 t99 := a1 u99 [t99,t154] ⟨b2x5,b2x6,trivial⟩
theorem b1x4 : Impossible1 t100 := a1 u100 [t100,t156] ⟨b2x8,b2x9,trivial⟩
theorem b1x5 : Impossible1 t2 := a1 u2 [] trivial
theorem b1x6 : Impossible1 t101 := a1 u101 [t161,t162,t163] ⟨b2x15,b2x16,b2x17,trivial⟩
theorem b1x7 : Impossible1 t102 := a1 u102 [t102,t158,t159,t160] ⟨b2x11,b2x12,b2x13,b2x14,trivial⟩
theorem b1x8 : Impossible1 t103 := a1 u103 [t164,t165,t166] ⟨b2x18,b2x19,b2x20,trivial⟩
theorem b1x9 : Impossible1 t3 := a1 u3 [t171,t172,t173] ⟨b2x26,b2x27,b2x28,trivial⟩
theorem b1x10 : Impossible1 t104 := a1 u104 [t104,t167,t168,t169,t170] ⟨b2x21,b2x22,b2x23,b2x24,b2x25,trivial⟩
theorem b1x11 : Impossible1 t4 := a1 u4 [] trivial
theorem b1x12 : Impossible1 t105 := a1 u105 [t174,t175,t176,t177] ⟨b2x29,b2x30,b2x31,b2x32,trivial⟩
theorem b1x13 : Impossible1 t7 := a1 u7 [] trivial
theorem b1x14 : Impossible1 t106 := a1 u106 [] trivial
theorem b1x15 : Impossible1 t107 := a1 u107 [] trivial
theorem b1x16 : Impossible1 t108 := a1 u108 [] trivial
theorem b1x17 : Impossible1 t8 := a1 u8 [] trivial
theorem b1x18 : Impossible1 t109 := a1 u109 [] trivial
theorem b1x19 : Impossible1 t110 := a1 u110 [] trivial
theorem b1x20 : Impossible1 t111 := a1 u111 [] trivial
theorem b1x21 : Impossible1 t13 := a1 u13 [t13] ⟨b2x33,trivial⟩
theorem b1x22 : Impossible1 t112 := a1 u112 [t112] ⟨b2x34,trivial⟩
theorem b1x23 : Impossible1 t113 := a1 u113 [t113] ⟨b2x35,trivial⟩
theorem b1x24 : Impossible1 t114 := a1 u114 [t114] ⟨b2x36,trivial⟩
theorem b1x25 : Impossible1 t14 := a1 u14 [] trivial
theorem b1x26 : Impossible1 t115 := a1 u115 [] trivial
theorem b1x27 : Impossible1 t116 := a1 u116 [t116] ⟨b2x37,trivial⟩
theorem b1x28 : Impossible1 t117 := a1 u117 [] trivial
theorem b1x29 : Impossible1 t15 := a1 u15 [] trivial
theorem b1x30 : Impossible1 t118 := a1 u118 [] trivial
theorem b1x31 : Impossible1 t119 := a1 u119 [t119,t178] ⟨b2x38,b2x39,trivial⟩
theorem b1x32 : Impossible1 t120 := a1 u120 [] trivial
theorem b1x33 : Impossible1 t16 := a1 u16 [] trivial
theorem b1x34 : Impossible1 t121 := a1 u121 [] trivial
theorem b1x35 : Impossible1 t122 := a1 u122 [] trivial
theorem b1x36 : Impossible1 t123 := a1 u123 [] trivial
theorem b1x37 : Impossible1 t17 := a1 u17 [] trivial
theorem b1x38 : Impossible1 t124 := a1 u124 [] trivial
theorem b1x39 : Impossible1 t125 := a1 u125 [] trivial
theorem b1x40 : Impossible1 t126 := a1 u126 [] trivial
theorem b1x41 : Impossible1 t127 := a1 u127 [] trivial
theorem b1x42 : Impossible1 t128 := a1 u128 [] trivial
theorem b1x43 : Impossible1 t129 := a1 u129 [] trivial
theorem b1x44 : Impossible1 t130 := a1 u130 [] trivial
theorem b1x45 : Impossible1 t18 := a1 u18 [] trivial
theorem b1x46 : Impossible1 t131 := a1 u131 [] trivial
theorem b1x47 : Impossible1 t132 := a1 u132 [] trivial
theorem b1x48 : Impossible1 t133 := a1 u133 [] trivial
theorem b1x49 : Impossible1 t134 := a1 u134 [] trivial
theorem b1x50 : Impossible1 t135 := a1 u135 [] trivial
theorem b1x51 : Impossible1 t136 := a1 u136 [] trivial
theorem b1x52 : Impossible1 t137 := a1 u137 [] trivial
theorem b1x53 : Impossible1 t138 := a1 u138 [] trivial
theorem b1x54 : Impossible1 t139 := a1 u139 [] trivial
theorem b1x55 : Impossible1 t140 := a1 u140 [] trivial
theorem b1x56 : Impossible1 t141 := a1 u141 [] trivial
theorem b1x57 : Impossible1 t142 := a1 u142 [] trivial
theorem b1x58 : Impossible1 t143 := a1 u143 [] trivial
theorem b1x59 : Impossible1 t144 := a1 u144 [] trivial
theorem b1x60 : Impossible1 t145 := a1 u145 [] trivial
theorem b1x61 : Impossible1 t146 := a1 u146 [] trivial
theorem b1x62 : Impossible1 t147 := a1 u147 [] trivial
theorem b1x63 : Impossible1 t148 := a1 u148 [] trivial
theorem b1x64 : Impossible1 t51 := a1 u51 [] trivial
theorem b1x65 : Impossible1 t149 := a1 u149 [] trivial
theorem b1x66 : Impossible1 t150 := a1 u150 [] trivial
theorem b1x67 : Impossible1 t151 := a1 u151 [] trivial
end OzanSearch.Flat

namespace OzanSearch.Flat
open ReplayData
abbrev Impossible0 (T : Finset ℕ) := ¬feasible 547 T
theorem a0 {T : Finset ℕ} (us : List ℕ) (C : List (Finset ℕ)) (h : rejectedAt 1094 C) (c : entryCheck w l0 547 ⟨T,us,C⟩ = true := by decide +kernel) : Impossible0 T := directRow _ _ _ (by decide) (by decide +kernel) _ _ _ h c
theorem b0x0 : Impossible0 t0 := a0 u0 [t0] ⟨b1x0,trivial⟩
theorem b0x1 : Impossible0 t1 := a0 u1 [t1,t98,t99,t100] ⟨b1x1,b1x2,b1x3,b1x4,trivial⟩
theorem b0x2 : Impossible0 t2 := a0 u2 [t2,t101,t102,t103] ⟨b1x5,b1x6,b1x7,b1x8,trivial⟩
theorem b0x3 : Impossible0 t3 := a0 u3 [t3,t104] ⟨b1x9,b1x10,trivial⟩
theorem b0x4 : Impossible0 t4 := a0 u4 [t4,t105] ⟨b1x11,b1x12,trivial⟩
theorem b0x5 : Impossible0 t5 := a0 u5 [] trivial
theorem b0x6 : Impossible0 t6 := a0 u6 [] trivial
theorem b0x7 : Impossible0 t7 := a0 u7 [t7,t106,t107,t108] ⟨b1x13,b1x14,b1x15,b1x16,trivial⟩
theorem b0x8 : Impossible0 t8 := a0 u8 [t8,t109,t110,t111] ⟨b1x17,b1x18,b1x19,b1x20,trivial⟩
theorem b0x9 : Impossible0 t9 := a0 u9 [] trivial
theorem b0x10 : Impossible0 t10 := a0 u10 [] trivial
theorem b0x11 : Impossible0 t11 := a0 u11 [] trivial
theorem b0x12 : Impossible0 t12 := a0 u12 [] trivial
theorem b0x13 : Impossible0 t13 := a0 u13 [t13,t112,t113,t114] ⟨b1x21,b1x22,b1x23,b1x24,trivial⟩
theorem b0x14 : Impossible0 t14 := a0 u14 [t14,t115,t116,t117] ⟨b1x25,b1x26,b1x27,b1x28,trivial⟩
theorem b0x15 : Impossible0 t15 := a0 u15 [t15,t118,t119,t120] ⟨b1x29,b1x30,b1x31,b1x32,trivial⟩
theorem b0x16 : Impossible0 t16 := a0 u16 [t16,t121,t122,t123] ⟨b1x33,b1x34,b1x35,b1x36,trivial⟩
theorem b0x17 : Impossible0 t17 := a0 u17 [t17,t124,t125,t126,t127,t128,t129,t130] ⟨b1x37,b1x38,b1x39,b1x40,b1x41,b1x42,b1x43,b1x44,trivial⟩
theorem b0x18 : Impossible0 t18 := a0 u18 [t18,t131,t132,t133,t134,t135,t136,t137] ⟨b1x45,b1x46,b1x47,b1x48,b1x49,b1x50,b1x51,b1x52,trivial⟩
theorem b0x19 : Impossible0 t19 := a0 u19 [t138,t139,t140] ⟨b1x53,b1x54,b1x55,trivial⟩
theorem b0x20 : Impossible0 t20 := a0 u20 [] trivial
theorem b0x21 : Impossible0 t21 := a0 u21 [] trivial
theorem b0x22 : Impossible0 t22 := a0 u22 [] trivial
theorem b0x23 : Impossible0 t23 := a0 u23 [] trivial
theorem b0x24 : Impossible0 t24 := a0 u24 [] trivial
theorem b0x25 : Impossible0 t25 := a0 u25 [t141] ⟨b1x56,trivial⟩
theorem b0x26 : Impossible0 t26 := a0 u26 [] trivial
theorem b0x27 : Impossible0 t27 := a0 u27 [] trivial
theorem b0x28 : Impossible0 t28 := a0 u28 [] trivial
theorem b0x29 : Impossible0 t29 := a0 u29 [] trivial
theorem b0x30 : Impossible0 t30 := a0 u30 [] trivial
theorem b0x31 : Impossible0 t31 := a0 u31 [] trivial
theorem b0x32 : Impossible0 t32 := a0 u32 [] trivial
theorem b0x33 : Impossible0 t33 := a0 u33 [] trivial
theorem b0x34 : Impossible0 t34 := a0 u34 [] trivial
theorem b0x35 : Impossible0 t35 := a0 u35 [] trivial
theorem b0x36 : Impossible0 t36 := a0 u36 [] trivial
theorem b0x37 : Impossible0 t37 := a0 u37 [] trivial
theorem b0x38 : Impossible0 t38 := a0 u38 [] trivial
theorem b0x39 : Impossible0 t39 := a0 u39 [] trivial
theorem b0x40 : Impossible0 t40 := a0 u40 [] trivial
theorem b0x41 : Impossible0 t41 := a0 u41 [] trivial
theorem b0x42 : Impossible0 t42 := a0 u42 [] trivial
theorem b0x43 : Impossible0 t43 := a0 u43 [] trivial
theorem b0x44 : Impossible0 t44 := a0 u44 [t142,t143,t144,t145,t146,t147,t148] ⟨b1x57,b1x58,b1x59,b1x60,b1x61,b1x62,b1x63,trivial⟩
theorem b0x45 : Impossible0 t45 := a0 u45 [] trivial
theorem b0x46 : Impossible0 t46 := a0 u46 [] trivial
theorem b0x47 : Impossible0 t47 := a0 u47 [] trivial
theorem b0x48 : Impossible0 t48 := a0 u48 [] trivial
theorem b0x49 : Impossible0 t49 := a0 u49 [] trivial
theorem b0x50 : Impossible0 t50 := a0 u50 [] trivial
theorem b0x51 : Impossible0 t51 := a0 u51 [t51,t149] ⟨b1x64,b1x65,trivial⟩
theorem b0x52 : Impossible0 t52 := a0 u52 [t150] ⟨b1x66,trivial⟩
theorem b0x53 : Impossible0 t53 := a0 u53 [t151] ⟨b1x67,trivial⟩
theorem b0x54 : Impossible0 t54 := a0 u54 [] trivial
theorem b0x55 : Impossible0 t55 := a0 u55 [] trivial
theorem b0x56 : Impossible0 t56 := a0 u56 [] trivial
theorem b0x57 : Impossible0 t57 := a0 u57 [] trivial
theorem b0x58 : Impossible0 t58 := a0 u58 [] trivial
theorem b0x59 : Impossible0 t59 := a0 u59 [] trivial
theorem b0x60 : Impossible0 t60 := a0 u60 [] trivial
theorem b0x61 : Impossible0 t61 := a0 u61 [] trivial
theorem b0x62 : Impossible0 t62 := a0 u62 [] trivial
theorem b0x63 : Impossible0 t63 := a0 u63 [] trivial
theorem b0x64 : Impossible0 t64 := a0 u64 [] trivial
theorem b0x65 : Impossible0 t65 := a0 u65 [] trivial
theorem b0x66 : Impossible0 t66 := a0 u66 [] trivial
theorem b0x67 : Impossible0 t67 := a0 u67 [] trivial
theorem b0x68 : Impossible0 t68 := a0 u68 [] trivial
theorem b0x69 : Impossible0 t69 := a0 u69 [] trivial
theorem b0x70 : Impossible0 t70 := a0 u70 [] trivial
theorem b0x71 : Impossible0 t71 := a0 u71 [] trivial
theorem b0x72 : Impossible0 t72 := a0 u72 [] trivial
theorem b0x73 : Impossible0 t73 := a0 u73 [] trivial
theorem b0x74 : Impossible0 t74 := a0 u74 [] trivial
theorem b0x75 : Impossible0 t75 := a0 u75 [] trivial
theorem b0x76 : Impossible0 t76 := a0 u76 [] trivial
theorem b0x77 : Impossible0 t77 := a0 u77 [] trivial
theorem b0x78 : Impossible0 t78 := a0 u78 [] trivial
theorem b0x79 : Impossible0 t79 := a0 u79 [] trivial
theorem b0x80 : Impossible0 t80 := a0 u80 [] trivial
theorem b0x81 : Impossible0 t81 := a0 u81 [] trivial
theorem b0x82 : Impossible0 t82 := a0 u82 [] trivial
theorem b0x83 : Impossible0 t83 := a0 u83 [] trivial
theorem b0x84 : Impossible0 t84 := a0 u84 [] trivial
theorem b0x85 : Impossible0 t85 := a0 u85 [] trivial
theorem b0x86 : Impossible0 t86 := a0 u86 [] trivial
theorem b0x87 : Impossible0 t87 := a0 u87 [] trivial
theorem b0x88 : Impossible0 t88 := a0 u88 [] trivial
theorem b0x89 : Impossible0 t89 := a0 u89 [] trivial
theorem b0x90 : Impossible0 t90 := a0 u90 [] trivial
theorem b0x91 : Impossible0 t91 := a0 u91 [] trivial
theorem b0x92 : Impossible0 t92 := a0 u92 [] trivial
theorem b0x93 : Impossible0 t93 := a0 u93 [] trivial
theorem b0x94 : Impossible0 t94 := a0 u94 [] trivial
theorem b0x95 : Impossible0 t95 := a0 u95 [] trivial
theorem b0x96 : Impossible0 t96 := a0 u96 [] trivial
theorem b0x97 : Impossible0 t97 := a0 u97 [] trivial
end OzanSearch.Flat

namespace OzanSearch.Flat
open Finset
theorem finish : ∀ P : Finset ℕ,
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
  have m := initial_cover hp hd hF h11 hq h2 h3 hi hf
  have en := InitTable.eqroot
  change visit547 coreFixed options547 = _ at en
  rw [en] at m
  have ok : feasible 547 (primePrefix P 547) := ⟨P,a,q,hp,hd,hq,h2,h3,hi,hf,rfl⟩
  simp only [mem_insert,mem_singleton] at m
  rcases m with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 | h19 | h20 | h21 | h22 | h23 | h24 | h25 | h26 | h27 | h28 | h29 | h30 | h31 | h32 | h33 | h34 | h35 | h36 | h37 | h38 | h39 | h40 | h41 | h42 | h43 | h44 | h45 | h46 | h47 | h48 | h49 | h50 | h51 | h52 | h53 | h54 | h55 | h56 | h57 | h58 | h59 | h60 | h61 | h62 | h63 | h64 | h65 | h66 | h67 | h68 | h69 | h70 | h71 | h72 | h73 | h74 | h75 | h76 | h77 | h78 | h79 | h80 | h81 | h82 | h83 | h84 | h85 | h86 | h87 | h88 | h89 | h90 | h91 | h92 | h93 | h94 | h95 | h96 | h97
  · exact b0x0 (Eq.mp (congrArg (feasible 547) h0) ok)
  · exact b0x1 (Eq.mp (congrArg (feasible 547) h1) ok)
  · exact b0x2 (Eq.mp (congrArg (feasible 547) h2) ok)
  · exact b0x3 (Eq.mp (congrArg (feasible 547) h3) ok)
  · exact b0x4 (Eq.mp (congrArg (feasible 547) h4) ok)
  · exact b0x5 (Eq.mp (congrArg (feasible 547) h5) ok)
  · exact b0x6 (Eq.mp (congrArg (feasible 547) h6) ok)
  · exact b0x7 (Eq.mp (congrArg (feasible 547) h7) ok)
  · exact b0x8 (Eq.mp (congrArg (feasible 547) h8) ok)
  · exact b0x9 (Eq.mp (congrArg (feasible 547) h9) ok)
  · exact b0x10 (Eq.mp (congrArg (feasible 547) h10) ok)
  · exact b0x11 (Eq.mp (congrArg (feasible 547) h11) ok)
  · exact b0x12 (Eq.mp (congrArg (feasible 547) h12) ok)
  · exact b0x13 (Eq.mp (congrArg (feasible 547) h13) ok)
  · exact b0x14 (Eq.mp (congrArg (feasible 547) h14) ok)
  · exact b0x15 (Eq.mp (congrArg (feasible 547) h15) ok)
  · exact b0x16 (Eq.mp (congrArg (feasible 547) h16) ok)
  · exact b0x17 (Eq.mp (congrArg (feasible 547) h17) ok)
  · exact b0x18 (Eq.mp (congrArg (feasible 547) h18) ok)
  · exact b0x19 (Eq.mp (congrArg (feasible 547) h19) ok)
  · exact b0x20 (Eq.mp (congrArg (feasible 547) h20) ok)
  · exact b0x21 (Eq.mp (congrArg (feasible 547) h21) ok)
  · exact b0x22 (Eq.mp (congrArg (feasible 547) h22) ok)
  · exact b0x23 (Eq.mp (congrArg (feasible 547) h23) ok)
  · exact b0x24 (Eq.mp (congrArg (feasible 547) h24) ok)
  · exact b0x25 (Eq.mp (congrArg (feasible 547) h25) ok)
  · exact b0x26 (Eq.mp (congrArg (feasible 547) h26) ok)
  · exact b0x27 (Eq.mp (congrArg (feasible 547) h27) ok)
  · exact b0x28 (Eq.mp (congrArg (feasible 547) h28) ok)
  · exact b0x29 (Eq.mp (congrArg (feasible 547) h29) ok)
  · exact b0x30 (Eq.mp (congrArg (feasible 547) h30) ok)
  · exact b0x31 (Eq.mp (congrArg (feasible 547) h31) ok)
  · exact b0x32 (Eq.mp (congrArg (feasible 547) h32) ok)
  · exact b0x33 (Eq.mp (congrArg (feasible 547) h33) ok)
  · exact b0x34 (Eq.mp (congrArg (feasible 547) h34) ok)
  · exact b0x35 (Eq.mp (congrArg (feasible 547) h35) ok)
  · exact b0x36 (Eq.mp (congrArg (feasible 547) h36) ok)
  · exact b0x37 (Eq.mp (congrArg (feasible 547) h37) ok)
  · exact b0x38 (Eq.mp (congrArg (feasible 547) h38) ok)
  · exact b0x39 (Eq.mp (congrArg (feasible 547) h39) ok)
  · exact b0x40 (Eq.mp (congrArg (feasible 547) h40) ok)
  · exact b0x41 (Eq.mp (congrArg (feasible 547) h41) ok)
  · exact b0x42 (Eq.mp (congrArg (feasible 547) h42) ok)
  · exact b0x43 (Eq.mp (congrArg (feasible 547) h43) ok)
  · exact b0x44 (Eq.mp (congrArg (feasible 547) h44) ok)
  · exact b0x45 (Eq.mp (congrArg (feasible 547) h45) ok)
  · exact b0x46 (Eq.mp (congrArg (feasible 547) h46) ok)
  · exact b0x47 (Eq.mp (congrArg (feasible 547) h47) ok)
  · exact b0x48 (Eq.mp (congrArg (feasible 547) h48) ok)
  · exact b0x49 (Eq.mp (congrArg (feasible 547) h49) ok)
  · exact b0x50 (Eq.mp (congrArg (feasible 547) h50) ok)
  · exact b0x51 (Eq.mp (congrArg (feasible 547) h51) ok)
  · exact b0x52 (Eq.mp (congrArg (feasible 547) h52) ok)
  · exact b0x53 (Eq.mp (congrArg (feasible 547) h53) ok)
  · exact b0x54 (Eq.mp (congrArg (feasible 547) h54) ok)
  · exact b0x55 (Eq.mp (congrArg (feasible 547) h55) ok)
  · exact b0x56 (Eq.mp (congrArg (feasible 547) h56) ok)
  · exact b0x57 (Eq.mp (congrArg (feasible 547) h57) ok)
  · exact b0x58 (Eq.mp (congrArg (feasible 547) h58) ok)
  · exact b0x59 (Eq.mp (congrArg (feasible 547) h59) ok)
  · exact b0x60 (Eq.mp (congrArg (feasible 547) h60) ok)
  · exact b0x61 (Eq.mp (congrArg (feasible 547) h61) ok)
  · exact b0x62 (Eq.mp (congrArg (feasible 547) h62) ok)
  · exact b0x63 (Eq.mp (congrArg (feasible 547) h63) ok)
  · exact b0x64 (Eq.mp (congrArg (feasible 547) h64) ok)
  · exact b0x65 (Eq.mp (congrArg (feasible 547) h65) ok)
  · exact b0x66 (Eq.mp (congrArg (feasible 547) h66) ok)
  · exact b0x67 (Eq.mp (congrArg (feasible 547) h67) ok)
  · exact b0x68 (Eq.mp (congrArg (feasible 547) h68) ok)
  · exact b0x69 (Eq.mp (congrArg (feasible 547) h69) ok)
  · exact b0x70 (Eq.mp (congrArg (feasible 547) h70) ok)
  · exact b0x71 (Eq.mp (congrArg (feasible 547) h71) ok)
  · exact b0x72 (Eq.mp (congrArg (feasible 547) h72) ok)
  · exact b0x73 (Eq.mp (congrArg (feasible 547) h73) ok)
  · exact b0x74 (Eq.mp (congrArg (feasible 547) h74) ok)
  · exact b0x75 (Eq.mp (congrArg (feasible 547) h75) ok)
  · exact b0x76 (Eq.mp (congrArg (feasible 547) h76) ok)
  · exact b0x77 (Eq.mp (congrArg (feasible 547) h77) ok)
  · exact b0x78 (Eq.mp (congrArg (feasible 547) h78) ok)
  · exact b0x79 (Eq.mp (congrArg (feasible 547) h79) ok)
  · exact b0x80 (Eq.mp (congrArg (feasible 547) h80) ok)
  · exact b0x81 (Eq.mp (congrArg (feasible 547) h81) ok)
  · exact b0x82 (Eq.mp (congrArg (feasible 547) h82) ok)
  · exact b0x83 (Eq.mp (congrArg (feasible 547) h83) ok)
  · exact b0x84 (Eq.mp (congrArg (feasible 547) h84) ok)
  · exact b0x85 (Eq.mp (congrArg (feasible 547) h85) ok)
  · exact b0x86 (Eq.mp (congrArg (feasible 547) h86) ok)
  · exact b0x87 (Eq.mp (congrArg (feasible 547) h87) ok)
  · exact b0x88 (Eq.mp (congrArg (feasible 547) h88) ok)
  · exact b0x89 (Eq.mp (congrArg (feasible 547) h89) ok)
  · exact b0x90 (Eq.mp (congrArg (feasible 547) h90) ok)
  · exact b0x91 (Eq.mp (congrArg (feasible 547) h91) ok)
  · exact b0x92 (Eq.mp (congrArg (feasible 547) h92) ok)
  · exact b0x93 (Eq.mp (congrArg (feasible 547) h93) ok)
  · exact b0x94 (Eq.mp (congrArg (feasible 547) h94) ok)
  · exact b0x95 (Eq.mp (congrArg (feasible 547) h95) ok)
  · exact b0x96 (Eq.mp (congrArg (feasible 547) h96) ok)
  · exact b0x97 (Eq.mp (congrArg (feasible 547) h97) ok)
end OzanSearch.Flat

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H2_R2_H1_R1.H1 := OzanSearch.Flat.finish
