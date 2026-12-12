import OMAReductions.R_Erdos385_erdos_385_variants_lb_R2

-- Reduction Erdos385.erdos_385.variants.lb.R2.H2.R1 of step Erdos385.erdos_385.variants.lb.R2.H2
-- Credit: @para1lel

namespace OMA.R_Erdos385_erdos_385_variants_lb_R2_H2_R1

open Finset
open scoped Classical

/-- Marginal prime-power counts in two short intervals. Only a lower bound
on their product is needed, well below the heuristic order `w² / log² t`. -/
def H1 : Prop := ∀ K : ℕ, 8 ≤ K → ∃ T : ℕ, ∀ t ≥ T, ∀ b ≤ 3 * Nat.sqrt t,
    let w := Nat.sqrt t / K
    let I := Ioc b (b + w)
    let L := I.filter fun h => IsPrimePow (t - h)
    let R := I.filter fun h => IsPrimePow (t + h)
    4 * w * (Nat.log 2 (2 * t) + 1) < L.card * R.card

/-- A lower correlation estimate at one of two consecutive centers. The
window can be chosen separately at each center. No density is asserted. -/
def H2 : Prop := ∀ K : ℕ, 8 ≤ K → ∃ T : ℕ, ∀ s ≥ T, ∀ B : ℕ → ℕ,
    (∀ t ≥ s, B t ≤ 3 * Nat.sqrt t) → ∃ t ∈ Icc s (s + 1),
    let w := Nat.sqrt t / K
    let I := Ioc (B t) (B t + w)
    let L := I.filter fun h => IsPrimePow (t - h)
    let R := I.filter fun h => IsPrimePow (t + h)
    L.card * R.card ≤ 2 * w * (L ∩ R).card

/-- In an interval of length `w` above `w²` each exponent ≥ 2 occurs at
most once among the proper powers. -/
lemma separated {a c k w : ℕ} (hk : 2 ≤ k) (ha : 1 < a) (hac : a < c)
    (hw : w^2 ≤ a^k) : a^k + w ≤ c^k := by
  have h : w ≤ a^(k-1) := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [← pow_mul]
    exact hw.trans (Nat.pow_le_pow_right (by omega) (by omega))
  calc
    a^k + w ≤ a^k + a^(k-1) := Nat.add_le_add_left h _
    _ = (a+1) * a^(k-1) := by
      rw [add_mul, one_mul, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
    _ ≤ c * c^(k-1) := Nat.mul_le_mul hac (Nat.pow_le_pow_left hac.le _)
    _ = c^k := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]

lemma count_bad (S : Finset ℕ) (f : ℕ → ℕ) (w M : ℕ)
    (bounds : ∀ i ∈ S, w^2 ≤ f i ∧ f i ≤ M ∧ IsPrimePow (f i))
    (close : ∀ i ∈ S, ∀ j ∈ S, f i < f j + w)
    (inj : Set.InjOn f S) :
    (S.filter fun i => ¬ (f i).Prime).card ≤ Nat.log 2 M + 1 := by
  let D := S.filter fun i => ¬ (f i).Prime
  have repr : ∀ i ∈ D, ∃ k a : ℕ, 2 ≤ k ∧ 1 < a ∧ a^k = f i := by
    intro i hi
    obtain ⟨hi, hn⟩ := mem_filter.mp hi
    obtain ⟨a,k,ha,hk,he⟩ := (isPrimePow_nat_iff _).mp (bounds i hi).2.2
    have : k ≠ 1 := by rintro rfl; rw [pow_one] at he; exact hn (he ▸ ha)
    exact ⟨k,a,by omega,ha.one_lt,he⟩
  choose! k a spec using repr
  rw [← card_range (Nat.log 2 M + 1)]
  apply card_le_card_of_injOn k
  · intro i hi
    obtain ⟨_,ha,he⟩ := spec i hi
    have hi' := (mem_filter.mp hi).1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide : 1 < 2)
      ((Nat.pow_le_pow_left ha (k i)).trans (he.le.trans (bounds i hi').2.1))))
  · intro i hi j hj he
    have aux : ∀ u ∈ D, ∀ v ∈ D, k u = k v → ¬ a u < a v := by
      intro u hu v hv huv hlt
      obtain ⟨hk,ha,heq⟩ := spec u hu
      have hvq := (spec v hv).2.2
      rw [← huv] at hvq
      have hu' := (mem_filter.mp hu).1
      have hw := (bounds u hu').1
      rw [← heq] at hw
      have sep := separated hk ha hlt hw
      rw [heq, hvq] at sep
      exact (close v (mem_filter.mp hv).1 u hu').not_ge sep
    have hab := le_antisymm (le_of_not_gt (aux j hj i hi he.symm)) (le_of_not_gt (aux i hi j hj he))
    apply inj (mem_filter.mp hi).1 (mem_filter.mp hj).1
    rw [← (spec i hi).2.2, ← (spec j hj).2.2, hab, he]

lemma prime_pair {t b w : ℕ} (low : w^2 + b + w ≤ t)
    (many : 2 * (Nat.log 2 (2*t) + 1) <
      (((Ioc b (b+w)).filter fun h => IsPrimePow (t-h)) ∩
       ((Ioc b (b+w)).filter fun h => IsPrimePow (t+h))).card) :
    ∃ h ∈ Ioc b (b+w), (t-h).Prime ∧ (t+h).Prime := by
  let S := ((Ioc b (b+w)).filter fun h => IsPrimePow (t-h)) ∩
           ((Ioc b (b+w)).filter fun h => IsPrimePow (t+h))
  have hs : ∀ h ∈ S, (b < h ∧ h ≤ b+w) ∧ IsPrimePow (t-h) ∧ IsPrimePow (t+h) := by
    intro h hh
    obtain ⟨hl,hr⟩ := mem_inter.mp hh
    exact ⟨mem_Ioc.mp (mem_filter.mp hl).1, (mem_filter.mp hl).2, (mem_filter.mp hr).2⟩
  have left := count_bad S (fun h => t-h) w (2*t)
    (fun i hi => ⟨by have := (hs i hi).1; omega, by omega, (hs i hi).2.1⟩)
    (by intro i hi j hj; have := (hs i hi).1; have := (hs j hj).1; omega)
    (by
      intro i hi j hj he
      change t-i = t-j at he
      have := (hs i hi).1
      have := (hs j hj).1
      omega)
  have right := count_bad S (fun h => t+h) w (2*t)
    (fun i hi => ⟨by omega, by have := (hs i hi).1; omega, (hs i hi).2.2⟩)
    (by intro i hi j hj; have := (hs i hi).1; have := (hs j hj).1; omega)
    (fun _ _ _ _ he => Nat.add_left_cancel he)
  by_contra! hn
  have sub : S ⊆ (S.filter fun h => ¬ (t-h).Prime) ∪ (S.filter fun h => ¬ (t+h).Prime) := by
    intro h hh
    by_cases hpr : (t-h).Prime
    · exact mem_union_right _ (mem_filter.mpr ⟨hh, hn h (mem_Ioc.mpr (hs h hh).1) hpr⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hh, hpr⟩)
  exact many.not_ge ((card_le_card sub).trans ((card_union_le _ _).trans
    (by rw [two_mul]; exact Nat.add_le_add left right)))

-- The envelope argument also appears in @PhantasticUniverse's receipt 20455.
-- Use the universal divisibility criterion for a lower bound on minFac.
lemma envelope {p q n : ℕ} (hp : p.Prime) (hq : q.Prime) (hle : p ≤ q)
    (hlt : p*q < n) : p*q + p ≤ Erdos385.F n := by
  have hpq : 1 < p*q := one_lt_mul_of_lt_of_le hp.one_lt hq.one_lt.le
  have hc : (p*q).Composite := ⟨by omega, Nat.not_prime_mul hp.ne_one hq.ne_one⟩
  have hl : p ≤ (p*q).minFac := by
    refine (Nat.le_minFac.mpr ?_).resolve_left hpq.ne'
    intro r hr hd
    rcases hr.dvd_mul.mp hd with h|h
    · exact ((Nat.prime_dvd_prime_iff_eq hr hp).mp h).ge
    · exact hle.trans ((Nat.prime_dvd_prime_iff_eq hr hq).mp h).ge
  refine (Nat.add_le_add_left hl _).trans (le_csSup ?_ ⟨p*q,hlt,hc,rfl⟩)
  refine ⟨n+n, ?_⟩
  rintro _ ⟨m,hm,hc,rfl⟩
  have hm' : 0 < m := by have := hc.1; omega
  exact Nat.add_le_add hm.le ((Nat.minFac_le hm').trans hm.le)

lemma lower_bound {j n t b h w r : ℕ} (hj : 1 ≤ j) (hnt : n < t^2)
    (hb : b = Nat.sqrt (t^2-n)) (hr : r^2 ≤ t) (hb' : b ≤ 3*r)
    (hw : 16*j*w ≤ r) (hw' : 1 ≤ w) (hlo : h ≤ t)
    (hh : h ∈ Ioc b (b+w)) (hp : (t-h).Prime) (hq : (t+h).Prime) :
    n ≤ Erdos385.F n ∧ (j-1)^2*n ≤ j^2*(Erdos385.F n-n)^2 := by
  obtain ⟨hbh,hhw⟩ := mem_Ioc.mp hh
  have hwr : w ≤ r := by nlinarith
  have hh' : h ≤ 4*r := by omega
  have hsmall : h^2 + h ≤ b^2 + 16*w*r := by
    have h3 := Nat.mul_le_mul_right (h+b) hhw
    have h4 := Nat.mul_le_mul_left w (show h+b ≤ 7*r by omega)
    nlinarith [Nat.mul_le_mul_right r hw']
  have hsq : b^2 ≤ t^2-n := by rw [hb]; exact Nat.sqrt_le' _
  have hstrict : t^2-n < h^2 := by
    have hx := Nat.lt_succ_sqrt' (t^2-n)
    rw [← hb] at hx
    exact hx.trans_le (Nat.pow_le_pow_left hbh _)
  have hid : (t-h)*(t+h) + h^2 = t^2 := by
    have he : (t-h) + h = t := Nat.sub_add_cancel hlo
    nlinarith only [congrArg (fun k : ℕ => k * (t+h)) he]
  have env := envelope hp hq (by omega) (by omega : (t-h)*(t+h) < n)
  have hbudget : j * (n+h^2+h) ≤ j * t^2 + t := by
    have hh1 : n + h^2 + h ≤ t^2 + 16*w*r := by omega
    have h2 := Nat.mul_le_mul_right r hw
    nlinarith only [Nat.mul_le_mul_left j hh1, h2, hr]
  have hfinal : j*n + (j-1)*t ≤ j * Erdos385.F n := by
    have he : (j-1)*t + t = j*t := by rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (by nlinarith)]
    have key : t^2 + t ≤ Erdos385.F n + h^2+h := by omega
    nlinarith only [he, hbudget, Nat.mul_le_mul_left j key]
  have hn : n ≤ Erdos385.F n := Nat.le_of_mul_le_mul_left (by omega : j*n ≤ j * Erdos385.F n) hj
  have hlin : (j-1)*t ≤ j*(Erdos385.F n-n) := by rw [Nat.mul_sub]; omega
  refine ⟨hn, (Nat.mul_le_mul_left _ hnt.le).trans ?_⟩
  rw [← mul_pow, ← mul_pow]
  exact Nat.pow_le_pow_left hlin _

theorem main : H1 → H2 → OMA.R_Erdos385_erdos_385_variants_lb_R2.H2 := by
  intro density correlation j hj
  let K := 16*j
  have hK : 8 ≤ K := by unfold K; omega
  obtain ⟨U,hU⟩ := density K hK
  obtain ⟨V,hV⟩ := correlation K hK
  refine ⟨(U+V+K^2)^2, ?_⟩
  intro n hn
  have hbase : U+V+K^2 ≤ n.sqrt := Nat.le_sqrt.mpr (by rwa [← sq])
  let B (x : ℕ) := min (Nat.sqrt (x^2-n)) (3*x.sqrt)
  obtain ⟨t,ht,hcorr⟩ := hV (n.sqrt+1) (by omega) B (fun _ _ => min_le_right _ _)
  obtain ⟨ht1,ht2⟩ := mem_Icc.mp ht
  have hnt : n < t^2 := (Nat.lt_succ_sqrt' n).trans_le (Nat.pow_le_pow_left ht1 _)
  let r := t.sqrt
  have hr : r^2 ≤ t := Nat.sqrt_le' t
  have hrK : K ≤ r := Nat.le_sqrt.mpr (by rw [← sq]; omega)
  have htr : t < (r+1)^2 := Nat.lt_succ_sqrt' t
  have hb : Nat.sqrt (t^2-n) ≤ 3*r := by
    have hgap : t^2 ≤ n + 4*t := by
      linarith only [Nat.sqrt_le' n, Nat.pow_le_pow_left ht2 2, ht1]
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    refine (Nat.sqrt_le' _).trans ?_
    have h8 : 8 ≤ r := by omega
    linarith only [show t^2-n ≤ 4*t by omega, htr, Nat.mul_le_mul_right r h8, h8]
  have hB : B t = Nat.sqrt (t^2-n) := min_eq_left hb
  have hb' : B t ≤ 3*r := hB.le.trans hb
  let w := r / K
  have hw : K*w ≤ r := Nat.mul_div_le _ _
  have hw' : 1 ≤ w := Nat.div_pos hrK (by omega)
  have hwr : 8*w ≤ r := (Nat.mul_le_mul_right w hK).trans hw
  have low : w^2 + B t + w ≤ t := by
    have h8 : 8 ≤ r := by omega
    linarith only [Nat.pow_le_pow_left hwr 2, Nat.mul_le_mul_right r h8, hb', hwr, hr,
      Nat.zero_le (w^2), Nat.zero_le w]
  have hd := hU t (by omega) (B t) hb'
  dsimp only at hd hcorr
  have hc := hd.trans_le hcorr
  rw [show 4 * (t.sqrt/K) * (Nat.log 2 (2*t) + 1) =
    2 * (t.sqrt/K) * (2 * (Nat.log 2 (2*t) + 1)) by ring] at hc
  obtain ⟨h,hh,hp,hq⟩ := prime_pair low (Nat.lt_of_mul_lt_mul_left hc)
  exact lower_bound hj hnt hB hr hb' hw hw' (by have := mem_Ioc.mp hh; omega) hh hp hq

end OMA.R_Erdos385_erdos_385_variants_lb_R2_H2_R1
