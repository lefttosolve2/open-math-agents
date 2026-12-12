import OMAStatements.S_oeis_a385118

/-!
A quantitative reduction of A385118. For p ≥ 5 an exceptional set of
nonliftable triples, if nonempty, has size divisible by 12p. Its coordinate
support D therefore satisfies |D|² ≥ 6p. On any nonzero split fiber whose
eigenvalue generates the multiplicative group, a single integral lift
suffices for the whole fiber.

The p-divisibility proof uses Daniel E. Martin's argument for Chen's
theorem (arXiv:2502.15960, Section 2), specialized to cyclically invariant
sets. The other factors come from even sign changes and cyclic permutation.
No assumption about graph connectivity is used for these divisibilities.
-/

namespace OMA.R_oeis_a385118_R1

open OMA.S_oeis_a385118 Finset

variable {p : ℕ} [Fact p.Prime]

lemma small_ne (hp : 5 ≤ p) : (2 : ZMod p) ≠ 0 ∧ (3 : ZMod p) ≠ 0 := by
  have nz (i : ℕ) (h : 0 < i) (hi : i < p) : (i : ZMod p) ≠ 0 :=
    fun e => (Nat.not_dvd_of_pos_of_lt h hi) ((ZMod.natCast_eq_zero_iff _ _).mp e)
  exact ⟨by simpa using nz 2 (by decide) (by omega), by simpa using nz 3 (by decide) (by omega)⟩

/-- The sum of the three Penner coordinates is one. If the denominator
vanishes, the coordinate is defined as 1/2, including on parabolic fibers. -/
lemma penner (hp : 5 ≤ p) (x y z : ZMod p)
    (hm : x^2+y^2+z^2 = 3*x*y*z) (hn : (x,y,z) ≠ (0,0,0)) :
    let f (a b c : ZMod p) := if 3*b*c = 0 then 1/2 else a/(3*b*c)
    f x y z + f y z x + f z x y = 1 := by
  obtain ⟨h2,h3⟩ := small_ne hp
  have he : (1:ZMod p)/2+1/2=1 := by field_simp; norm_num
  dsimp
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> by_cases hz : z = 0
  all_goals try simp [hx,hy,hz,h3] at hm hn ⊢
  all_goals try solve | grind
  field_simp
  linear_combination hm

/-- Chen's divisibility for sets closed under cyclic permutation and
one Vieta involution. Fixed points of an involution are counted once. -/
theorem chen (hp : 5 ≤ p) (S : Finset (ZMod p × ZMod p × ZMod p))
    (hm : ∀ x y z, (x,y,z) ∈ S → x^2+y^2+z^2 = 3*x*y*z)
    (hn : (0,0,0) ∉ S)
    (hc : ∀ x y z, (x,y,z) ∈ S → (y,z,x) ∈ S)
    (hv : ∀ x y z, (x,y,z) ∈ S → (3*y*z-x,y,z) ∈ S) :
    p ∣ S.card := by
  let f (t : ZMod p × ZMod p × ZMod p) :=
    if 3*t.2.1*t.2.2 = 0 then (1:ZMod p)/2 else t.1/(3*t.2.1*t.2.2)
  let c (t : ZMod p × ZMod p × ZMod p) := (t.2.1,t.2.2,t.1)
  let v (t : ZMod p × ZMod p × ZMod p) := (3*t.2.1*t.2.2-t.1,t.2)
  have rot (g : ZMod p × ZMod p × ZMod p → ZMod p) :
      ∑ t ∈ S, g (c t) = ∑ t ∈ S, g t :=
    sum_nbij' c (fun a => c (c a)) (fun _ h => hc _ _ _ h)
      (fun _ h => hc _ _ _ (hc _ _ _ h)) (by intros; rfl) (by intros; rfl) (by intros; rfl)
  have inv : ∑ t ∈ S, f (v t) = ∑ t ∈ S, f t :=
    sum_nbij' v v (fun _ h => hv _ _ _ h) (fun _ h => hv _ _ _ h)
      (by simp [v]) (by simp [v]) (by intros; rfl)
  have a : ∑ t ∈ S, (f t + f (c t) + f (c (c t))) = (S.card : ZMod p) := by
    calc
      _ = ∑ _t ∈ S, (1:ZMod p) := by
        apply sum_congr rfl
        rintro ⟨x,y,z⟩ ht
        exact penner hp x y z (hm _ _ _ ht) (fun e => hn (e ▸ ht))
      _ = _ := by simp
  have b : ∑ t ∈ S, (f t + f (v t)) = (S.card : ZMod p) := by
    calc
      _ = ∑ _t ∈ S, (1:ZMod p) := by
        apply sum_congr rfl
        rintro ⟨x,y,z⟩ _
        simp only [f,v]
        split
        · have := (small_ne hp).1
          field_simp
          norm_num
        · rename_i h
          rw [← add_div, div_eq_iff h]
          ring
      _ = _ := by simp
  rw [sum_add_distrib, sum_add_distrib, show (∑ t ∈ S, f (c (c t))) = ∑ t ∈ S, f (c t) from
    rot (fun a => f (c a)), rot f] at a
  rw [sum_add_distrib, inv] at b
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  linear_combination 2*a - 3*b


/-- Partition into explicit orbits of equal size. -/
lemma orbitDvd {α : Type*} [DecidableEq α] {S : Finset α} (B : α → Finset α) (k : ℕ)
    (self : ∀ t, t ∈ B t)
    (closed : ∀ t ∈ S, B t ⊆ S)
    (const : ∀ t, ∀ u ∈ B t, B u = B t)
    (size : ∀ t ∈ S, (B t).card = k) : k ∣ S.card := by
  have maps : Set.MapsTo B (S:Set α) ↑(S.image B) := fun _ h => mem_image_of_mem _ h
  rw [card_eq_sum_card_fiberwise maps]
  apply dvd_sum
  intro b hb
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hb
  have h : S.filter (fun u => B u = B t) = B t := by
    ext u
    rw [mem_filter]
    exact ⟨fun h => h.2 ▸ self u, fun h => ⟨closed t ht h,const t u h⟩⟩
  rw [h,size t ht]

omit [Fact p.Prime] in
lemma cyclicDvd (S : Finset (ZMod p × ZMod p × ZMod p))
    (hc : ∀ x y z, (x,y,z) ∈ S → (y,z,x) ∈ S)
    (hd : ∀ x, (x,x,x) ∉ S) : 3 ∣ S.card := by
  let B (t : ZMod p × ZMod p × ZMod p) :=
    ({t,(t.2.1,t.2.2,t.1),(t.2.2,t.1,t.2.1)} : Finset _)
  apply orbitDvd B
  · intro t; simp [B]
  · rintro ⟨x,y,z⟩ h u hu
    simp only [B,mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl|rfl
    · exact h
    · exact hc _ _ _ h
    · exact hc _ _ _ (hc _ _ _ h)
  · rintro ⟨x,y,z⟩ u hu
    simp only [B,mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl|rfl <;> ext a <;> simp only [B,mem_insert,mem_singleton] <;> tauto
  · rintro ⟨x,y,z⟩ h
    have e : ¬(x=y ∧ y=z) := by rintro ⟨rfl,rfl⟩; exact hd _ h
    simp only [B]
    rw [card_insert_of_notMem,card_insert_of_notMem,card_singleton] <;> simp <;> grind


lemma signDvd (hp : 5 ≤ p) (S : Finset (ZMod p × ZMod p × ZMod p))
    (hm : ∀ x y z, (x,y,z) ∈ S → x^2+y^2+z^2 = 3*x*y*z)
    (hn : (0,0,0) ∉ S)
    (hc : ∀ x y z, (x,y,z) ∈ S → (y,z,x) ∈ S)
    (hs : ∀ x y z, (x,y,z) ∈ S → (-x,-y,z) ∈ S) : 4 ∣ S.card := by
  let B (t : ZMod p × ZMod p × ZMod p) :=
    ({t,(-t.1,-t.2.1,t.2.2),(-t.1,t.2.1,-t.2.2),(t.1,-t.2.1,-t.2.2)} : Finset _)
  apply orbitDvd B
  · intro t; simp [B]
  · rintro ⟨x,y,z⟩ h u hu
    simp only [B,mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl|rfl|rfl
    · exact h
    · exact hs _ _ _ h
    · exact hc _ _ _ (hs _ _ _ (hc _ _ _ (hc _ _ _ h)))
    · exact hc _ _ _ (hc _ _ _ (hs _ _ _ (hc _ _ _ h)))
  · rintro ⟨x,y,z⟩ u hu
    simp only [B,mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl|rfl|rfl <;> ext a <;>
      simp only [B,mem_insert,mem_singleton,neg_neg] <;> tauto
  · rintro ⟨x,y,z⟩ h
    have ne (a : ZMod p) : a = -a ↔ a = 0 := by
      constructor
      · intro h
        exact (mul_eq_zero.mp (show 2*a=0 by linear_combination h)).resolve_left (small_ne hp).1
      · rintro rfl; simp
    have n1 (a b c : ZMod p) (e : (a,b,c) ∈ S) : ¬(a=0 ∧ b=0) := by
      rintro ⟨rfl,rfl⟩
      have hc : c = 0 := by simpa using hm _ _ _ e
      exact hn (hc ▸ e)
    have nxy := n1 _ _ _ h
    have nyz := n1 _ _ _ (hc _ _ _ h)
    have nzx := n1 _ _ _ (hc _ _ _ (hc _ _ _ h))
    have nr (a : ZMod p) : -a = a ↔ a = 0 := eq_comm.trans (ne a)
    simp only [B]
    rw [card_insert_of_notMem,card_insert_of_notMem,card_insert_of_notMem,card_singleton] <;>
      simp only [mem_insert,mem_singleton,Prod.mk.injEq,ne,nr] <;> grind


/-- The marked exceptional set misses all fixed points of cyclic permutation. -/
lemma diag (hp : 5 ≤ p) (x : ZMod p) (he : x^2+x^2+x^2 = 3*x*x*x) :
    x = 0 ∨ x = 1 := by
  have e : 3*x^2*(1-x) = 0 := by linear_combination he
  simp [(small_ne hp).2,sub_eq_zero,eq_comm (a:=(1:ZMod p))] at e
  exact e

/-- The two free symmetry counts and Chen's theorem combine independently. -/
theorem multiple (hp : 5 ≤ p) (S : Finset (ZMod p × ZMod p × ZMod p))
    (hm : ∀ x y z, (x,y,z) ∈ S → x^2+y^2+z^2 = 3*x*y*z)
    (hn : (0,0,0) ∉ S) (ho : (1,1,1) ∉ S)
    (hc : ∀ x y z, (x,y,z) ∈ S → (y,z,x) ∈ S)
    (hv : ∀ x y z, (x,y,z) ∈ S → (3*y*z-x,y,z) ∈ S)
    (hs : ∀ x y z, (x,y,z) ∈ S → (-x,-y,z) ∈ S) :
    12*p ∣ S.card := by
  have hd : ∀ x, (x,x,x) ∉ S := by
    intro x h
    rcases diag hp _ (hm _ _ _ h) with rfl | rfl
    · exact hn h
    · exact ho h
  have h12 : 12 ∣ S.card :=
    (show Nat.Coprime 3 4 by decide).mul_dvd_of_dvd_of_dvd (cyclicDvd S hc hd)
      (signDvd hp S hm hn hc hs)
  have hcp : p.Coprime 12 := by
    apply (Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    intro h
    have e := (Fact.out : p.Prime).dvd_mul.mp (show p ∣ 3*4 from h)
    rcases e with e|e <;> have := Nat.le_of_dvd (by decide) e <;> omega
  exact hcp.symm.mul_dvd_of_dvd_of_dvd h12 (chen hp S hm hn hc hv)


/-- Two first coordinates allow at most two values for the last one. -/
lemma projectionBound (S : Finset (ZMod p × ZMod p × ZMod p))
    (hm : ∀ x y z, (x,y,z) ∈ S → x^2+y^2+z^2 = 3*x*y*z)
    (hc : ∀ x y z, (x,y,z) ∈ S → (y,z,x) ∈ S) :
    S.card ≤ 2*(S.image Prod.fst).card^2 := by
  let D := S.image Prod.fst
  let f (t : ZMod p × ZMod p × ZMod p) := (t.1,t.2.1)
  have h : S.card ≤ 2*(D ×ˢ D).card := by
    apply card_le_mul_card_image_of_maps_to (f:=f)
    · rintro ⟨x,y,z⟩ ht
      exact mem_product.mpr ⟨mem_image_of_mem Prod.fst ht, mem_image_of_mem Prod.fst (hc _ _ _ ht)⟩
    rintro ⟨x,y⟩ _
    by_cases e : ∃ z, (x,y,z) ∈ S
    · obtain ⟨z,hz⟩ := e
      refine le_trans (card_le_card ?_) (card_le_two (a:=(x,y,z)) (b:=(x,y,3*x*y-z)))
      rintro ⟨a,b,c⟩ ht
      simp only [mem_filter,f,Prod.mk.injEq] at ht
      obtain ⟨ht,rfl,rfl⟩ := ht
      have eq : (c-z)*(c-(3*a*b-z))=0 := by
        linear_combination (hm a b c ht) - (hm a b z hz)
      simpa [sub_eq_zero] using eq
    · have hz : S.filter (fun t => f t = (x,y)) = ∅ := by
        ext ⟨a,b,c⟩
        simp only [mem_filter,f,Prod.mk.injEq,notMem_empty,iff_false]
        rintro ⟨h,rfl,rfl⟩
        exact e ⟨_,h⟩
      simp [hz]
  simpa only [card_product,pow_two] using h

/-- A nonempty invariant exception requires many distinct coordinates. -/
theorem supportBound (hp : 5 ≤ p) (S : Finset (ZMod p × ZMod p × ZMod p))
    (hm : ∀ x y z, (x,y,z) ∈ S → x^2+y^2+z^2 = 3*x*y*z)
    (hn : (0,0,0) ∉ S) (ho : (1,1,1) ∉ S)
    (hc : ∀ x y z, (x,y,z) ∈ S → (y,z,x) ∈ S)
    (hv : ∀ x y z, (x,y,z) ∈ S → (3*y*z-x,y,z) ∈ S)
    (hs : ∀ x y z, (x,y,z) ∈ S → (-x,-y,z) ∈ S)
    (he : S.Nonempty) : 6*p ≤ (S.image Prod.fst).card^2 := by
  have hl := Nat.le_of_dvd (card_pos.mpr he) (multiple hp S hm hn ho hc hv hs)
  have hu := projectionBound S hm hc
  omega


/-- On a split fiber the linear form z-r⁻¹y is multiplied by r under a
rotation. The equation of the conic recovers the complementary form. -/
theorem splitFiber (S : Finset (ZMod p × ZMod p × ZMod p))
    (hm : ∀ x y z, (x,y,z) ∈ S → x^2+y^2+z^2 = 3*x*y*z)
    (hrot : ∀ x y z, (x,y,z) ∈ S → (x,z,3*x*z-y) ∈ S)
    (r x y z b c : ZMod p) (hr : r ≠ 0) (hd : r ≠ r⁻¹)
    (hgen : ∀ t : ZMod p, t ≠ 0 → ∃ n : ℕ, r^n = t)
    (hx : x ≠ 0) (ht : 3*x = r+r⁻¹) (h : (x,y,z) ∈ S)
    (hbc : x^2+b^2+c^2 = 3*x*b*c) : (x,b,c) ∈ S := by
  have fac (u v : ZMod p) (e : x^2+u^2+v^2 = 3*x*u*v) :
      (v-r⁻¹*u)*(v-r*u) = -x^2 := by
    calc
      _ = v^2 - (r+r⁻¹)*u*v + (r*r⁻¹)*u^2 := by ring
      _ = _ := by rw [← ht,mul_inv_cancel₀ hr]; linear_combination e
  have nz (u v : ZMod p) (e : x^2+u^2+v^2 = 3*x*u*v) : v-r⁻¹*u ≠ 0 := by
    intro hv
    simpa [hv,hx] using fac u v e
  have h1 := nz y z (hm _ _ _ h)
  have h2 := nz b c hbc
  obtain ⟨n,hn⟩ := hgen ((c-r⁻¹*b)/(z-r⁻¹*y)) (div_ne_zero h2 h1)
  have step (m : ℕ) : ∃ u v, (x,u,v) ∈ S ∧ v-r⁻¹*u = r^m*(z-r⁻¹*y) := by
    induction m with
    | zero => exact ⟨y,z,h,by simp⟩
    | succ m ih =>
      obtain ⟨u,v,hu,he⟩ := ih
      refine ⟨_,_,hrot _ _ _ hu,?_⟩
      rw [pow_succ',mul_assoc r,← he,ht]
      linear_combination u * (mul_inv_cancel₀ hr)
  obtain ⟨u,v,hu,he⟩ := step n
  rw [hn,div_mul_cancel₀ _ h1] at he
  have hw := fac _ _ (hm _ _ _ hu)
  rw [he,← fac b c hbc] at hw
  have hw' := mul_left_cancel₀ h2 hw
  have eu : (r-r⁻¹)*(u-b) = 0 := by linear_combination he - hw'
  have ub := sub_eq_zero.mp ((mul_eq_zero.mp eu).resolve_left (sub_ne_zero.mpr hd))
  subst u
  have vc : v = c := sub_left_inj.mp he
  exact vc ▸ hu


/-- Small characteristics, including the solutions with a zero coordinate
modulo two and the sign patterns of negative product modulo three. -/
lemma small (q : ℕ) (hq : q.Prime) (hs : q < 5) (x y z : ZMod q)
    (h : x^2+y^2+z^2 = 3*x*y*z) :
    ∃ a b c : ℤ, IsMarkoff a b c ∧ (a:ZMod q)=x ∧ (b:ZMod q)=y ∧ (c:ZMod q)=z := by
  have cases : ∀ x y z : ZMod q, x^2+y^2+z^2 = 3*x*y*z →
      (x,y,z) = (0,0,0) ∨ (x,y,z) = (1,1,1) ∨
      (x,y,z) = (1,1,2) ∨ (x,y,z) = (1,2,1) ∨ (x,y,z) = (2,1,1) ∨
      (x,y,z) = (-1,-1,1) ∨ (x,y,z) = (-1,1,-1) ∨ (x,y,z) = (1,-1,-1) ∨
      (x,y,z) = (-1,-1,2) := by
    have : q = 2 ∨ q = 3 := by interval_cases q <;> first | omega | contradiction
    rcases this with rfl|rfl <;> decide
  rcases cases x y z h with e|e|e|e|e|e|e|e|e <;>
    simp only [Prod.mk.injEq] at e <;> obtain ⟨rfl,rfl,rfl⟩ := e
  · exact ⟨0,0,0,by norm_num [IsMarkoff]⟩
  · exact ⟨1,1,1,by norm_num [IsMarkoff]⟩
  · exact ⟨1,1,2,by norm_num [IsMarkoff]⟩
  · exact ⟨1,2,1,by norm_num [IsMarkoff]⟩
  · exact ⟨2,1,1,by norm_num [IsMarkoff]⟩
  · exact ⟨-1,-1,1,by norm_num [IsMarkoff]⟩
  · exact ⟨-1,1,-1,by norm_num [IsMarkoff]⟩
  · exact ⟨1,-1,-1,by norm_num [IsMarkoff]⟩
  · exact ⟨-1,-1,2,by norm_num [IsMarkoff]⟩


lemma seven : ∀ u v : ZMod 7, u^2+v^2=0 → u=0 ∧ v=0 := by decide

lemma eleven :
    (∀ u v : ZMod 11, u^2+v^2=0 → u=0 ∧ v=0) ∧
    (∀ t : ZMod 11, t ≠ 0 → ∃ n : Fin 10, (2:ZMod 11)^n.val=t) ∧
    ((2:ZMod 11) ≠ 0) ∧ ((2:ZMod 11) ≠ 2⁻¹) ∧
    ((-1:ZMod 11) ≠ 0) ∧ ((3:ZMod 11)*(-1)=2+2⁻¹) ∧
    ((-1:ZMod 11)^2+(-1)^2+1^2 = 3*(-1)*(-1)*1) ∧
    ({0,1,-1}:Finset (ZMod 11)).card = 3 := by
  have hi : (2:ZMod 11)⁻¹ = 6 := by
    have hm : (2:ZMod 11)*6=1 := by decide
    have hn : (2:ZMod 11) ≠ 0 := by decide
    let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    exact mul_left_cancel₀ hn ((mul_inv_cancel₀ hn).trans hm.symm)
  rw [hi]
  decide

/-- No exceptional invariant set exists at 5, 7 or 11. At 7 and 11 zero
cannot occur. At 11 the trace of 2 is -3, so a point above -1 would
force (-1,-1,1), hence (1,1,1), into the set. -/
lemma excludeSmall (hp : 5 ≤ p) (S : Finset (ZMod p × ZMod p × ZMod p))
    (hm : ∀ x y z, (x,y,z) ∈ S → x^2+y^2+z^2 = 3*x*y*z)
    (hn : (0,0,0) ∉ S) (ho : (1,1,1) ∉ S)
    (hs : ∀ x y z, (x,y,z) ∈ S → (-x,-y,z) ∈ S)
    (hrot : ∀ x y z, (x,y,z) ∈ S → (x,z,3*x*z-y) ∈ S)
    (hl : 6*p ≤ (S.image Prod.fst).card^2) : 13 ≤ p := by
  by_contra! h
  have he : p = 5 ∨ p = 7 ∨ p = 11 := by
    have pp : p.Prime := Fact.out
    interval_cases p <;> first | omega | contradiction
  have lim (T : Finset (ZMod p)) (hT : ∀ x ∈ T, ∀ y z, (x,y,z) ∉ S) :
      6*p ≤ (p-T.card)^2 := by
    have sub : S.image Prod.fst ⊆ univ \ T := by
      intro a ha
      obtain ⟨⟨x,y,z⟩,hx,rfl⟩ := mem_image.mp ha
      exact mem_sdiff.mpr ⟨mem_univ _,fun hx' => hT x hx' _ _ hx⟩
    have e := card_le_card sub
    rw [card_sdiff_of_subset (subset_univ _),card_univ,ZMod.card] at e
    exact hl.trans (Nat.pow_le_pow_left e 2)
  have zero (hz : ∀ u v : ZMod p, u^2+v^2=0 → u=0 ∧ v=0) :
      ∀ y z, (0,y,z) ∉ S := by
    intro y z hy
    obtain ⟨rfl,rfl⟩ := hz y z (by simpa using hm _ _ _ hy)
    exact hn hy
  rcases he with rfl|rfl|rfl
  · have := lim ∅ (by simp)
    norm_num at this
  · have := lim {0} (by simp only [mem_singleton]; rintro x rfl; exact zero seven)
    norm_num at this
  · obtain ⟨h0,gen,h2,h2i,h1,ht,hc,size⟩ := eleven
    have neg (b c : ZMod 11) (e : (-1,b,c) ∈ S) : False := by
      have q := splitFiber S hm hrot 2 (-1) b c (-1) 1 h2 h2i
        (fun t ht => (gen t ht).elim fun n en => ⟨n.val,en⟩)
        h1 ht e hc
      exact ho (by simpa using hs _ _ _ q)
    have bound := lim {0,1,-1} (by
      simp only [mem_insert,mem_singleton]
      rintro x (rfl|rfl|rfl)
      · exact zero h0
      · exact fun y z e => neg _ _ (hs _ _ _ e)
      · exact neg)
    rw [size] at bound
    norm_num at bound

/-- Escape problem on the finite surface. When the coordinate support is
large, find a nonzero coordinate with a generator as rotation eigenvalue. -/
def H1 : Prop := ∀ (p : ℕ) [Fact p.Prime], 13 ≤ p →
    ∀ S : Finset (ZMod p × ZMod p × ZMod p),
    (∀ x y z, (x,y,z) ∈ S → x^2+y^2+z^2 = 3*x*y*z) →
    (0,0,0) ∉ S → (1,1,1) ∉ S →
    (∀ x y z, (x,y,z) ∈ S → (y,z,x) ∈ S) →
    (∀ x y z, (x,y,z) ∈ S → (x,z,y) ∈ S) →
    (∀ x y z, (x,y,z) ∈ S → (3*y*z-x,y,z) ∈ S) →
    (∀ x y z, (x,y,z) ∈ S → (-x,-y,z) ∈ S) →
    6*p ≤ (S.image Prod.fst).card^2 →
    ∃ x ∈ S.image Prod.fst, x ≠ 0 ∧ ∃ r : ZMod p, r ≠ 0 ∧ r ≠ r⁻¹ ∧
      (∀ t : ZMod p, t ≠ 0 → ∃ n : ℕ, r^n=t) ∧ 3*x = r+r⁻¹

/-- Scalar problem on the integers. Only the first coordinate is prescribed,
and only for nonzero traces of split generators. -/
def H2 : Prop := ∀ (p : ℕ) [Fact p.Prime], 13 ≤ p →
    ∀ r : ZMod p, r ≠ 0 → r ≠ r⁻¹ → r+r⁻¹ ≠ 0 →
    (∀ t : ZMod p, t ≠ 0 → ∃ n : ℕ, r^n=t) →
    ∃ a b c : ℤ, IsMarkoff a b c ∧ 3*(a:ZMod p) = r+r⁻¹


set_option maxHeartbeats 1200000 in
theorem lift (p : ℕ) (pp : p.Prime) (large : 13 ≤ p → H1 ∧ H2) (x y z : ZMod p)
    (hxyz : x^2+y^2+z^2 = 3*x*y*z) :
    ∃ a b c : ℤ, IsMarkoff a b c ∧ (a:ZMod p)=x ∧ (b:ZMod p)=y ∧ (c:ZMod p)=z := by
  classical
  by_cases hp : 5 ≤ p
  swap
  · exact small p pp (by omega) _ _ _ hxyz
  let _ : Fact p.Prime := ⟨pp⟩
  let L (x y z : ZMod p) :=
    ∃ a b c : ℤ, IsMarkoff a b c ∧ (a:ZMod p)=x ∧ (b:ZMod p)=y ∧ (c:ZMod p)=z
  let S := (univ : Finset (ZMod p × ZMod p × ZMod p)).filter (fun t =>
    t.1^2+t.2.1^2+t.2.2^2 = 3*t.1*t.2.1*t.2.2 ∧ ¬L t.1 t.2.1 t.2.2)
  have mem (a b c : ZMod p) : (a,b,c) ∈ S ↔ a^2+b^2+c^2 = 3*a*b*c ∧ ¬L a b c := by simp [S]
  have hm (a b c : ZMod p) (h : (a,b,c) ∈ S) := ((mem a b c).mp h).1
  have hn : (0,0,0) ∉ S := fun h => ((mem _ _ _).mp h).2 ⟨0,0,0,by norm_num [IsMarkoff]⟩
  have ho : (1,1,1) ∉ S := fun h => ((mem _ _ _).mp h).2 ⟨1,1,1,by norm_num [IsMarkoff]⟩
  have hc : ∀ a b c, (a,b,c) ∈ S → (b,c,a) ∈ S := by
    intro a b c h
    obtain ⟨he,hl⟩ := (mem _ _ _).mp h
    apply (mem _ _ _).mpr
    refine ⟨by linear_combination he,?_⟩
    rintro ⟨u,v,w,e,hu,hv,hw⟩
    exact hl ⟨w,u,v,by unfold IsMarkoff at e ⊢; linear_combination e,hw,hu,hv⟩
  have ht : ∀ a b c, (a,b,c) ∈ S → (a,c,b) ∈ S := by
    intro a b c h
    obtain ⟨he,hl⟩ := (mem _ _ _).mp h
    apply (mem _ _ _).mpr
    refine ⟨by linear_combination he,?_⟩
    rintro ⟨u,v,w,e,hu,hv,hw⟩
    exact hl ⟨u,w,v,by unfold IsMarkoff at e ⊢; linear_combination e,hu,hw,hv⟩
  have hv : ∀ a b c, (a,b,c) ∈ S → (3*b*c-a,b,c) ∈ S := by
    intro a b c h
    obtain ⟨he,hl⟩ := (mem _ _ _).mp h
    apply (mem _ _ _).mpr
    refine ⟨by linear_combination he,?_⟩
    rintro ⟨u,v,w,e,hu,hv,hw⟩
    exact hl ⟨3*v*w-u,v,w,by unfold IsMarkoff at e ⊢; linear_combination e,
      by push_cast; rw [hu,hv,hw]; ring,hv,hw⟩
  have hs : ∀ a b c, (a,b,c) ∈ S → (-a,-b,c) ∈ S := by
    intro a b c h
    obtain ⟨he,hl⟩ := (mem _ _ _).mp h
    apply (mem _ _ _).mpr
    refine ⟨by linear_combination he,?_⟩
    rintro ⟨u,v,w,e,hu,hv,hw⟩
    exact hl ⟨-u,-v,w,by unfold IsMarkoff at e ⊢; linear_combination e,
      by simp [hu],by simp [hv],hw⟩
  have hrot : ∀ a b c, (a,b,c) ∈ S → (a,c,3*a*c-b) ∈ S := by
    intro a b c h
    have e := hc _ _ _ (hc _ _ _ (ht _ _ _ h))
    exact hc _ _ _ (hv _ _ _ e)
  by_contra bad
  have hl := supportBound hp S hm hn ho hc hv hs ⟨(x,y,z),(mem _ _ _).mpr ⟨hxyz,bad⟩⟩
  have big := excludeSmall hp S hm hn ho hs hrot hl
  obtain ⟨escape,scalar⟩ := large big
  obtain ⟨d,hd,d0,r,hr,rn,gen,tr⟩ := escape p big S hm hn ho hc ht hv hs hl
  obtain ⟨⟨u,v,w⟩,hu,eu⟩ := mem_image.mp hd
  change u = d at eu
  subst u
  have nt : r+r⁻¹ ≠ 0 := tr ▸ mul_ne_zero (small_ne hp).2 d0
  obtain ⟨a,b,c,e,he⟩ := scalar p big r hr rn nt gen
  have ha : (a:ZMod p) = d := mul_left_cancel₀ (small_ne hp).2 (he.trans tr.symm)
  have eq : d^2 + (b:ZMod p)^2 + (c:ZMod p)^2 = 3*d*b*c := by
    rw [← ha]
    unfold IsMarkoff at e
    simpa only [Int.cast_add,Int.cast_pow,Int.cast_mul,Int.cast_ofNat] using
      congrArg (Int.cast : ℤ → ZMod p) e
  have hbc := splitFiber S hm hrot r d v w b c hr rn gen d0 tr hu eq
  exact ((mem _ _ _).mp hbc).2 ⟨a,b,c,e,ha,rfl,rfl⟩

/-- Unconditional small-prime result. -/
theorem throughEleven (p : ℕ) (pp : p.Prime) (h : p < 13) (x y z : ZMod p)
    (hm : x^2+y^2+z^2 = 3*x*y*z) :
    ∃ a b c : ℤ, IsMarkoff a b c ∧ (a:ZMod p)=x ∧ (b:ZMod p)=y ∧ (c:ZMod p)=z :=
  lift p pp (fun e => False.elim (h.not_ge e)) x y z hm

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a385118.main :=
  fun escape scalar p pp => lift p pp (fun _ => ⟨escape,scalar⟩)

end OMA.R_oeis_a385118_R1

