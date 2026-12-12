import OMAStatements.S_mo_469975
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

open OMA.S_mo_469975 Finset

namespace OMA.P_mo_469975

@[simp] lemma ap_mem {A : Finset ℕ} {x y z : ℕ} :
    (x,y,z) ∈ threeAPSet A ↔ (x ∈ A ∧ y ∈ A ∧ z ∈ A) ∧ x + z = 2 * y := by
  simp [threeAPSet]

lemma bounds (A : Finset ℕ) :
    A.card ≤ (threeAPSet A).card ∧ (threeAPSet A).card ≤ A.card ^ 2 ∧
      Even ((threeAPSet A).card - A.card) := by
  let T := threeAPSet A
  let D := T.filter (fun t => t.1 = t.2.2)
  let R := T.filter (fun t => t.1 ≠ t.2.2)
  have de : D.card = A.card := by
    refine (card_nbij' (fun x : ℕ => (x,x,x)) Prod.fst ?_ ?_ ?_ ?_).symm
    · intro x hx
      simpa [D, T, two_mul] using hx
    · rintro ⟨x,y,z⟩ h
      simp [D,T] at h
      exact h.1.1.1
    · intro x _
      rfl
    · rintro ⟨x,y,z⟩ h
      simp [D,T] at h
      obtain ⟨⟨_, hab⟩, he⟩ := h
      have : x = y := by omega
      simp_all
  have splitD : D.card + R.card = T.card := card_filter_add_card_filter_not _
  let L := R.filter (fun t => t.1 < t.2.2)
  let U := R.filter (fun t => ¬ t.1 < t.2.2)
  have splitR : L.card + U.card = R.card := card_filter_add_card_filter_not _
  let rev (t : ℕ × ℕ × ℕ) := (t.2.2,t.2.1,t.1)
  have swapCard : L.card = U.card := by
    refine card_nbij' rev rev ?_ ?_ ?_ ?_
    · rintro ⟨x,y,z⟩ h
      simp [L,R,T] at h
      simp [U,R,T,rev, and_comm (a := z ∈ A), add_comm z x]
      grind
    · rintro ⟨x,y,z⟩ h
      simp [U,R,T] at h
      simp [L,R,T,rev, and_comm (a := z ∈ A), add_comm z x]
      grind
    · rintro ⟨x,y,z⟩ _
      rfl
    · rintro ⟨x,y,z⟩ _
      rfl
  change A.card ≤ T.card ∧ T.card ≤ A.card ^ 2 ∧ Even (T.card - A.card)
  refine ⟨by omega, ?_, ⟨L.card, by omega⟩⟩
  rw [sq, ← card_product]
  refine card_le_card_of_injOn (fun t : ℕ × ℕ × ℕ => (t.1,t.2.2)) ?_ ?_
  · rintro ⟨x,y,z⟩ h
    simpa [T] using And.intro (ap_mem.mp h).1.1 (ap_mem.mp h).1.2.2
  · rintro ⟨x,y,z⟩ h ⟨u,v,w⟩ k e
    have h' := (ap_mem.mp h).2
    have k' := (ap_mem.mp k).2
    simp only [Prod.mk.injEq] at e ⊢
    exact ⟨e.1, by omega, e.2⟩

lemma divisibility (a q X x y z : ℕ) (h : (x,y,z) ∈ threeAPSet (primesInAP a q X))
    (hxy : x ≤ y) : q ∣ y-x ∧ q ∣ z-y ∧ (2 < x → Nat.lcm 2 q ∣ y-x) := by
  obtain ⟨⟨hx,hy,hz⟩,he⟩ := ap_mem.mp h
  simp only [primesInAP, mem_filter] at hx hy hz
  have d := (Nat.modEq_iff_dvd' hxy).mp (hx.2.2.trans hy.2.2.symm)
  refine ⟨d, (Nat.modEq_iff_dvd' (show y ≤ z by omega)).mp
    (hy.2.2.trans hz.2.2.symm), fun h2 => Nat.lcm_dvd ?_ d⟩
  apply (Nat.modEq_iff_dvd' hxy).mp
  rcases hx.2.1.eq_two_or_odd with hx2 | hx2 <;>
    rcases hy.2.1.eq_two_or_odd with hy2 | hy2 <;> (first | omega | exact hx2.trans hy2.symm)

lemma compression (a q X : ℕ) (hq : 0 < q) :
    (threeAPSet (primesInAP a q X)).card = (threeAPSet (compressedPrimes a q X)).card ∧
    additiveEnergy (primesInAP a q X) = additiveEnergy (compressedPrimes a q X) := by
  let f (i : ℕ) := q * i + a % q
  have fi : Function.Injective f := by
    intro i j h
    exact Nat.eq_of_mul_eq_mul_left hq (Nat.add_right_cancel h)
  have fe (i j k l : ℕ) : f i + f j = f k + f l ↔ i + j = k + l := by
    have eq (u v : ℕ) : f u + f v = q * (u + v) + (a % q + a % q) := by
      simp only [f, Nat.mul_add]
      omega
    rw [eq, eq, Nat.add_left_inj]
    exact ⟨Nat.eq_of_mul_eq_mul_left hq, congrArg (q * ·)⟩
  have fm {i : ℕ} (h : i ∈ compressedPrimes a q X) : f i ∈ primesInAP a q X :=
    (mem_filter.mp h).2
  have pre {x : ℕ} (hx : x ∈ primesInAP a q X) :
      ∃ i ∈ compressedPrimes a q X, f i = x := by
    have hh := mem_filter.mp hx
    have eq : f (x / q) = x := by
      simpa [f, ← hh.2.2, Nat.add_comm] using Nat.mod_add_div x q
    refine ⟨x / q, mem_filter.mpr ⟨mem_range.mpr ?_, by rwa [show q * (x/q) + a%q = x from eq]⟩, eq⟩
    exact Nat.lt_succ_of_le ((Nat.div_le_self _ _).trans (mem_Icc.mp hh.1).2)
  constructor
  · symm
    refine card_nbij (fun t : ℕ × ℕ × ℕ => (f t.1,f t.2.1,f t.2.2)) ?_ ?_ ?_
    · rintro ⟨i,j,k⟩ h
      obtain ⟨⟨hi,hj,hk⟩,he⟩ := ap_mem.mp h
      exact ap_mem.mpr ⟨⟨fm hi,fm hj,fm hk⟩, by simpa [two_mul] using (fe i k j j).2 (by omega)⟩
    · rintro ⟨i,j,k⟩ _ ⟨u,v,w⟩ _ h
      simp only [Prod.mk.injEq] at h ⊢
      exact ⟨fi h.1, fi h.2.1, fi h.2.2⟩
    · rintro ⟨x,y,z⟩ h
      obtain ⟨⟨hx,hy,hz⟩,he⟩ := ap_mem.mp h
      obtain ⟨i,hi,rfl⟩ := pre hx
      obtain ⟨j,hj,rfl⟩ := pre hy
      obtain ⟨k,hk,rfl⟩ := pre hz
      exact ⟨(i,j,k),ap_mem.mpr ⟨⟨hi,hj,hk⟩, by simpa [two_mul] using (fe i k j j).1 (by omega)⟩,rfl⟩
  · unfold additiveEnergy
    symm
    refine card_nbij (fun t : ℕ × ℕ × ℕ × ℕ => (f t.1,f t.2.1,f t.2.2.1,f t.2.2.2)) ?_ ?_ ?_
    · rintro ⟨i,j,k,l⟩ h
      simp only [mem_coe, mem_filter, mem_product] at h ⊢
      exact ⟨⟨fm h.1.1,fm h.1.2.1,fm h.1.2.2.1,fm h.1.2.2.2⟩,(fe i j k l).2 h.2⟩
    · rintro ⟨i,j,k,l⟩ _ ⟨u,v,w,r⟩ _ h
      simp only [Prod.mk.injEq] at h ⊢
      exact ⟨fi h.1, fi h.2.1, fi h.2.2.1, fi h.2.2.2⟩
    · rintro ⟨x,y,z,w⟩ h
      simp only [mem_coe, mem_filter, mem_product] at h
      obtain ⟨i,hi,rfl⟩ := pre h.1.1
      obtain ⟨j,hj,rfl⟩ := pre h.1.2.1
      obtain ⟨k,hk,rfl⟩ := pre h.1.2.2.1
      obtain ⟨l,hl,rfl⟩ := pre h.1.2.2.2
      exact ⟨(i,j,k,l), by simp [hi,hj,hk,hl,(fe i j k l).1 h.2], rfl⟩

lemma smallCast {N a b : ℕ} (ha : a < N) (hb : b < N) :
    (a : ZMod N) = (b : ZMod N) ↔ a = b := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

lemma convolution (N : ℕ) [NeZero N] (A : Finset ℕ) (hA : ∀ x ∈ A, 2*x < N) :
    ((threeAPSet A).card : ℤ) = ∑ y ∈ A, sumConv N A (2 * (y : ZMod N)) ∧
    (additiveEnergy A : ℤ) = ∑ s : ZMod N, (sumConv N A s)^2 := by
  let g (p : ℕ × ℕ) : ZMod N := ↑(p.1 + p.2)
  let F (s : ZMod N) := (A ×ˢ A).filter (fun p => g p = s)
  have castSum {a b c d : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A) :
      g (a,b) = g (c,d) ↔ a+b = c+d :=
    smallCast (by have := hA a ha; have := hA b hb; omega)
      (by have := hA c hc; have := hA d hd; omega)
  constructor
  · have fibers := card_eq_sum_card_fiberwise (f := fun t : ℕ × ℕ × ℕ => t.2.1)
      (s := threeAPSet A) (t := A) (by rintro ⟨x,y,z⟩ h; exact (ap_mem.mp h).1.2.1)
    rw [fibers, Nat.cast_sum]
    apply sum_congr rfl
    intro y hy
    congr 1
    refine card_nbij' (fun t : ℕ × ℕ × ℕ => (t.1,t.2.2)) (fun p => (p.1,y,p.2)) ?_ ?_ ?_ ?_
    · rintro ⟨x,v,z⟩ ht
      change (x,v,z) ∈ (threeAPSet A).filter (fun t => t.2.1 = y) at ht
      obtain ⟨hap,ev⟩ := mem_filter.mp ht
      change v = y at ev
      subst v
      obtain ⟨⟨hx,_,hz⟩,he⟩ := ap_mem.mp hap
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hx,hz⟩,
        by simpa [g, two_mul, Nat.cast_add] using (castSum hx hz hy hy).2 (by omega)⟩
    · rintro ⟨x,z⟩ hp
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      obtain ⟨hx,hz⟩ := mem_product.mp hp
      have eq := (castSum hx hz hy hy).1 (by simpa [g, two_mul, Nat.cast_add] using he)
      exact mem_filter.mpr ⟨ap_mem.mpr ⟨⟨hx,hy,hz⟩,by omega⟩,rfl⟩
    · rintro ⟨x,v,z⟩ ht
      change (x,v,z) ∈ (threeAPSet A).filter (fun t => t.2.1 = y) at ht
      have e : v = y := (mem_filter.mp ht).2
      subst v
      rfl
    · rintro ⟨x,z⟩ _
      rfl
  · let E := ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun t => g t.1 = g t.2)
    have ec : additiveEnergy A = E.card := by
      unfold additiveEnergy
      refine card_equiv (Equiv.prodAssoc _ _ _).symm ?_
      rintro ⟨a,b,c,d⟩
      simp only [E, mem_filter, mem_product, Equiv.prodAssoc_symm_apply]
      constructor
      · rintro ⟨⟨ha,hb,hc,hd⟩,he⟩
        exact ⟨⟨⟨ha,hb⟩,hc,hd⟩,(castSum ha hb hc hd).2 he⟩
      · rintro ⟨⟨⟨ha,hb⟩,hc,hd⟩,he⟩
        exact ⟨⟨ha,hb,hc,hd⟩,(castSum ha hb hc hd).1 he⟩
    rw [ec, card_eq_sum_card_fiberwise (f := fun t => g t.1) (t := univ) (by simp [Set.MapsTo]),
      Nat.cast_sum]
    apply sum_congr rfl
    intro s _
    have eq : E.filter (fun t => g t.1 = s) = F s ×ˢ F s := by
      ext ⟨p,r⟩
      simp [E,F]
      grind
    rw [eq, card_product, Nat.cast_mul, sq]
    rfl

lemma boundEnergy (N : ℕ) [NeZero N] (A : Finset ℕ) (hA : ∀ x ∈ A, 2*x < N) :
    ((threeAPSet A).card : ℤ)^2 ≤ (A.card : ℤ) * (additiveEnergy A : ℤ) := by
  obtain ⟨hap,he⟩ := convolution N A hA
  let f (y : ℕ) : ZMod N := 2 * (y : ZMod N)
  have inj : (A : Set ℕ).InjOn f := by
    intro x hx y hy h
    have eq := (smallCast (hA x hx) (hA y hy)).1 (by simpa [f, Nat.cast_mul] using h)
    omega
  rw [hap,he]
  calc
    _ ≤ (A.card : ℤ) * ∑ y ∈ A, (sumConv N A (f y))^2 :=
      sq_sum_le_card_mul_sum_sq
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← sum_image inj (f := fun s => (sumConv N A s)^2)]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intro; intros; positivity)

end OMA.P_mo_469975

open OMA.P_mo_469975

theorem OMA.solution : type_of% @OMA.S_mo_469975.main :=
  ⟨⟨bounds, divisibility⟩, compression, convolution, boundEnergy⟩
