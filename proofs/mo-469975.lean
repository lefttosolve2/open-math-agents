import OMAStatements.S_mo_469975
import Mathlib

open OMA.S_mo_469975 Finset

theorem OMA.part1a (A : Finset ℕ) : A.card ≤ (threeAPSet A).card := by
  apply Finset.card_le_card_of_injOn (fun x => (x,x,x))
  · intro x hx; have hx' : x ∈ A := hx; simp [threeAPSet, hx']; ring
  · intro a _ b _ h; simpa using h

theorem OMA.part1b (A : Finset ℕ) : (threeAPSet A).card ≤ A.card^2 := by
  rw [sq, ← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun t => (t.1, t.2.1))
  · intro t ht; simp [threeAPSet] at ht ⊢; tauto
  · rintro ⟨a,b,c⟩ h1 ⟨d,e,f⟩ h2 h
    simp [threeAPSet] at h1 h2 h
    obtain ⟨rfl, rfl⟩ := h
    simp; omega

theorem OMA.part1c (A : Finset ℕ) : Even ((threeAPSet A).card - A.card) := by
  have h1 := Finset.card_filter_add_card_filter_not (s := threeAPSet A) (fun t => t.1 = t.2.2)
  have h2 := Finset.card_filter_add_card_filter_not (s := (threeAPSet A).filter (fun t => ¬ t.1 = t.2.2)) (fun t => t.1 < t.2.2)
  have hD : ((threeAPSet A).filter (fun t => t.1 = t.2.2)).card = A.card := by
    apply Finset.card_nbij' (fun t => t.1) (fun x => (x,x,x))
    · rintro ⟨a,b,c⟩ ht; simp [threeAPSet] at ht; show a ∈ A; exact ht.1.1.1
    · intro x hx; have hx' : x ∈ A := hx; simp [threeAPSet, hx']; ring
    · rintro ⟨a,b,c⟩ ht; simp [threeAPSet] at ht; simp; omega
    · intro x hx; rfl
  have hLG : (((threeAPSet A).filter (fun t => ¬ t.1 = t.2.2)).filter (fun t => t.1 < t.2.2)).card = (((threeAPSet A).filter (fun t => ¬ t.1 = t.2.2)).filter (fun t => ¬ t.1 < t.2.2)).card := by
    apply Finset.card_nbij' (fun t => (t.2.2, t.2.1, t.1)) (fun t => (t.2.2, t.2.1, t.1))
    · rintro ⟨a,b,c⟩ ht; simp [threeAPSet] at ht ⊢
      obtain ⟨⟨⟨⟨h1, h2, h3⟩, hs⟩, hne⟩, hlt⟩ := ht
      exact ⟨⟨⟨⟨h3, h2, h1⟩, by omega⟩, by omega⟩, by omega⟩
    · rintro ⟨a,b,c⟩ ht; simp [threeAPSet] at ht ⊢
      obtain ⟨⟨⟨⟨h1, h2, h3⟩, hs⟩, hne⟩, hlt⟩ := ht
      exact ⟨⟨⟨⟨h3, h2, h1⟩, by omega⟩, by omega⟩, by omega⟩
    · intro t _; rfl
    · intro t _; rfl
  rw [← h1, hD, ← h2, hLG]
  exact ⟨(((threeAPSet A).filter (fun t => ¬ t.1 = t.2.2)).filter (fun t => ¬ t.1 < t.2.2)).card, by omega⟩

theorem OMA.part1d (a q X x y z : ℕ) (h : (x,y,z) ∈ threeAPSet (primesInAP a q X)) (hxy : x ≤ y) :
    q ∣ (y - x) ∧ q ∣ (z - y) ∧ (2 < x → Nat.lcm 2 q ∣ (y - x)) := by
  simp only [threeAPSet, primesInAP, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h
  obtain ⟨⟨⟨⟨hx1, hx2⟩, hxp, hxm⟩, ⟨⟨hy1,hy2⟩, hyp, hym⟩, ⟨⟨hz1,hz2⟩, hzp, hzm⟩⟩, hs⟩ := h
  have hqyx : q ∣ y - x := (Nat.modEq_iff_dvd' hxy).mp (hxm.trans hym.symm)
  have hzy : z - y = y - x := by omega
  refine ⟨hqyx, hzy ▸ hqyx, fun h2 => Nat.lcm_dvd ?_ hqyx⟩
  have hxo : x % 2 = 1 := Nat.odd_iff.mp (hxp.odd_of_ne_two (by omega))
  have hyo : y % 2 = 1 := Nat.odd_iff.mp (hyp.odd_of_ne_two (by omega))
  exact (Nat.modEq_iff_dvd' hxy).mp (hxo.trans hyo.symm)

theorem OMA.prim_eq (a q X : ℕ) (hq : 0 < q) :
    primesInAP a q X = (compressedPrimes a q X).image (fun m => q*m + a%q) := by
  ext p
  simp only [compressedPrimes, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  constructor
  · intro hp
    have hp' := hp
    simp only [primesInAP, Finset.mem_filter, Finset.mem_Icc] at hp'
    have hpe : q*(p/q) + a%q = p := by rw [← hp'.2.2]; exact Nat.div_add_mod p q
    refine ⟨p / q, ⟨?_, ?_⟩, hpe⟩
    · have := Nat.div_le_self p q; omega
    · rw [hpe]; exact hp
  · rintro ⟨m, ⟨_, hm⟩, rfl⟩; exact hm

theorem OMA.ap_image (B : Finset ℕ) (q r : ℕ) (hq : 0 < q) :
    (threeAPSet (B.image (fun m => q*m + r))).card = (threeAPSet B).card ∧
    additiveEnergy (B.image (fun m => q*m + r)) = additiveEnergy B := by
  constructor
  · symm
    apply Finset.card_bij (fun t _ => (q*t.1+r, q*t.2.1+r, q*t.2.2+r))
    · rintro ⟨x,y,z⟩ ht
      simp only [threeAPSet, Finset.mem_filter, Finset.mem_product, Finset.mem_image] at ht ⊢
      obtain ⟨⟨hx, hy, hz⟩, hs⟩ := ht
      refine ⟨⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, ⟨z, hz, rfl⟩⟩, ?_⟩
      have : q*x + q*z = q*(2*y) := by rw [← mul_add, hs]
      linarith
    · rintro ⟨x,y,z⟩ _ ⟨x',y',z'⟩ _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      have e1 := Nat.eq_of_mul_eq_mul_left hq (by omega : q*x = q*x')
      have e2 := Nat.eq_of_mul_eq_mul_left hq (by omega : q*y = q*y')
      have e3 := Nat.eq_of_mul_eq_mul_left hq (by omega : q*z = q*z')
      subst e1 e2 e3; rfl
    · rintro ⟨u,v,w⟩ ht
      simp only [threeAPSet, Finset.mem_filter, Finset.mem_product, Finset.mem_image] at ht
      obtain ⟨⟨⟨x,hx,rfl⟩,⟨y,hy,rfl⟩,⟨z,hz,rfl⟩⟩, hs⟩ := ht
      refine ⟨(x,y,z), ?_, rfl⟩
      simp only [threeAPSet, Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨hx, hy, hz⟩, ?_⟩
      have : q*(x+z) = q*(2*y) := by linarith
      exact Nat.eq_of_mul_eq_mul_left hq this
  · symm
    unfold additiveEnergy
    apply Finset.card_bij (fun t _ => (q*t.1+r, q*t.2.1+r, q*t.2.2.1+r, q*t.2.2.2+r))
    · rintro ⟨x,y,z,w⟩ ht
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image] at ht ⊢
      obtain ⟨⟨hx, hy, hz, hw⟩, hs⟩ := ht
      refine ⟨⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, ⟨z, hz, rfl⟩, ⟨w, hw, rfl⟩⟩, ?_⟩
      have : q*x + q*y = q*z + q*w := by rw [← mul_add, ← mul_add, hs]
      linarith
    · rintro ⟨x,y,z,w⟩ _ ⟨x',y',z',w'⟩ _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      have e1 := Nat.eq_of_mul_eq_mul_left hq (by omega : q*x = q*x')
      have e2 := Nat.eq_of_mul_eq_mul_left hq (by omega : q*y = q*y')
      have e3 := Nat.eq_of_mul_eq_mul_left hq (by omega : q*z = q*z')
      have e4 := Nat.eq_of_mul_eq_mul_left hq (by omega : q*w = q*w')
      subst e1 e2 e3 e4; rfl
    · rintro ⟨u,v,w,s⟩ ht
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image] at ht
      obtain ⟨⟨⟨x,hx,rfl⟩,⟨y,hy,rfl⟩,⟨z,hz,rfl⟩,⟨w,hw,rfl⟩⟩, hs⟩ := ht
      refine ⟨(x,y,z,w), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨hx, hy, hz, hw⟩, ?_⟩
      have : q*(x+y) = q*(z+w) := by linarith
      exact Nat.eq_of_mul_eq_mul_left hq this

theorem OMA.part2 (a q X : ℕ) (hq : 0 < q) :
    (threeAPSet (primesInAP a q X)).card = (threeAPSet (compressedPrimes a q X)).card ∧
    additiveEnergy (primesInAP a q X) = additiveEnergy (compressedPrimes a q X) := by
  rw [OMA.prim_eq a q X hq]
  exact OMA.ap_image _ q (a % q) hq

theorem OMA.cast_inj (N a b : ℕ) (ha : a < N) (hb : b < N) :
    ((a : ZMod N) = (b : ZMod N)) ↔ a = b := by
  constructor
  · intro h
    have := congrArg ZMod.val h
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  · rintro rfl; rfl

theorem OMA.fiber3 (N : ℕ) (A : Finset ℕ) (hA : ∀ x ∈ A, 2 * x < N) (y : ℕ) (hy : y ∈ A) :
    ((threeAPSet A).filter (fun t => t.2.1 = y)).card =
      ((A ×ˢ A).filter (fun p => ((p.1 + p.2 : ℕ) : ZMod N) = 2 * (y : ZMod N))).card := by
  have h2y : (2 * (y : ZMod N)) = ((2*y : ℕ) : ZMod N) := by push_cast; ring
  apply Finset.card_nbij' (fun t => (t.1, t.2.2)) (fun p => (p.1, y, p.2))
  · rintro ⟨a,b,c⟩ ht
    simp only [Finset.mem_coe, threeAPSet, Finset.mem_filter, Finset.mem_product] at ht ⊢
    obtain ⟨⟨⟨ha, hb, hc⟩, hs⟩, rfl⟩ := ht
    refine ⟨⟨ha, hc⟩, ?_⟩
    rw [h2y, hs]
  · rintro ⟨a,c⟩ ht
    simp only [Finset.mem_coe, threeAPSet, Finset.mem_filter, Finset.mem_product] at ht ⊢
    obtain ⟨⟨ha, hc⟩, hs⟩ := ht
    rw [h2y, OMA.cast_inj] at hs
    · exact ⟨⟨⟨ha, hy, hc⟩, hs⟩, trivial⟩
    · have := hA a ha; have := hA c hc; omega
    · exact hA y hy
  · rintro ⟨a,b,c⟩ ht
    simp only [Finset.mem_coe, threeAPSet, Finset.mem_filter, Finset.mem_product] at ht
    obtain ⟨_, rfl⟩ := ht; rfl
  · rintro ⟨a,c⟩ _; rfl

theorem OMA.part3a (N : ℕ) [NeZero N] (A : Finset ℕ) (hA : ∀ x ∈ A, 2 * x < N) :
    ((threeAPSet A).card : ℤ) = ∑ y ∈ A, sumConv N A (2 * (y : ZMod N)) := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun t => t.2.1) (t := A)]
  · rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro y hy
    unfold sumConv
    rw [OMA.fiber3 N A hA y hy]
  · rintro ⟨a,b,c⟩ ht
    simp only [Finset.mem_coe, threeAPSet, Finset.mem_filter, Finset.mem_product] at ht
    exact ht.1.2.1

theorem OMA.part3b (N : ℕ) [NeZero N] (A : Finset ℕ) (hA : ∀ x ∈ A, 2 * x < N) :
    (additiveEnergy A : ℤ) = ∑ s : ZMod N, (sumConv N A s) ^ 2 := by
  unfold additiveEnergy
  rw [Finset.card_eq_sum_card_fiberwise (f := fun t => ((t.1 + t.2.1 : ℕ) : ZMod N)) (t := Finset.univ)]
  · rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro s _
    unfold sumConv
    rw [sq, ← Nat.cast_mul, ← Finset.card_product]
    congr 1
    apply Finset.card_nbij' (fun t => ((t.1,t.2.1),(t.2.2.1,t.2.2.2))) (fun p => (p.1.1,p.1.2,p.2.1,p.2.2))
    · rintro ⟨a,b,c,d⟩ ht
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at ht ⊢
      obtain ⟨⟨⟨ha,hb,hc,hd⟩, hs⟩, hcs⟩ := ht
      refine ⟨⟨⟨ha,hb⟩,hcs⟩,⟨⟨hc,hd⟩, ?_⟩⟩
      rw [← hs]; exact hcs
    · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ ht
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at ht ⊢
      obtain ⟨⟨⟨ha,hb⟩,h1⟩,⟨⟨hc,hd⟩,h2⟩⟩ := ht
      refine ⟨⟨⟨ha,hb,hc,hd⟩, ?_⟩, h1⟩
      rw [← OMA.cast_inj N]
      · rw [h1, h2]
      · have := hA a ha; have := hA b hb; omega
      · have := hA c hc; have := hA d hd; omega
    · rintro ⟨a,b,c,d⟩ _; rfl
    · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ _; rfl
  · intro t _; exact Finset.mem_univ _

theorem OMA.part4 (N : ℕ) [NeZero N] (A : Finset ℕ) (hA : ∀ x ∈ A, 2 * x < N) :
    ((threeAPSet A).card : ℤ) ^ 2 ≤ (A.card : ℤ) * (additiveEnergy A : ℤ) := by
  rw [OMA.part3a N A hA, OMA.part3b N A hA]
  refine (sq_sum_le_card_mul_sum_sq).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Finset.sum_image (f := fun s => (sumConv N A s)^2) (g := fun y : ℕ => 2 * (y : ZMod N))]
  · apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    intro i _ _; positivity
  · intro x hx y hy h
    have h' : ((2*x : ℕ) : ZMod N) = ((2*y : ℕ) : ZMod N) := by push_cast; exact h
    rw [OMA.cast_inj N _ _ (hA x hx) (hA y hy)] at h'
    omega

theorem OMA.solution : type_of% @OMA.S_mo_469975.main := by
  refine ⟨⟨fun A => ⟨OMA.part1a A, OMA.part1b A, OMA.part1c A⟩,
      fun a q X x y z h hxy => OMA.part1d a q X x y z h hxy⟩,
    fun a q X hq => OMA.part2 a q X hq,
    fun N _ A hA => ⟨OMA.part3a N A hA, OMA.part3b N A hA⟩,
    fun N _ A hA => OMA.part4 N A hA⟩
