import OMAStatements.S_oeis_a387031

/-!
# The prime factors of a triangular-lattice walk length

A closed walk of pairwise noncongruent steps needs at least five distinct
shapes. Each shape gives two distinct roots of X² + X + 1 modulo k² by
taking both coordinate ratios. The Chinese remainder theorem bounds the
number of roots by two to the number of distinct prime factors of k.
-/

open OMA.S_oeis_a387031

namespace HohnProof

private theorem norm_rotation (v : Vec) : normSq (rot v) = normSq v := by
  simp [rot, normSq]
  ring

private theorem norm_iterate (v : Vec) (n : ℕ) : normSq ((rot^[n]) v) = normSq v := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [Function.iterate_succ_apply', norm_rotation] using ih

private theorem norm_oriented {a b : Vec} (h : Oriented a b) : normSq b = normSq a := by
  obtain ⟨i, hi | hi⟩ := h
  · rw [hi, norm_iterate]
  · rw [hi, norm_iterate]
    simp [normSq, OMA.S_oeis_a387031.flip]
    ring

private theorem geo_step_norm {k : ℕ} {a : Vec} (h : Step k a) :
    normSq a = (k : ℤ)^2 ∧ 0 < normSq a := by
  obtain ⟨⟨x,y⟩, hg, ho⟩ := h
  obtain ⟨hx, _, he, _⟩ := hg
  rw [norm_oriented ho]
  change (x : ℤ)^2 + x*y + y^2 = (k : ℤ)^2 ∧ 0 < (x : ℤ)^2 + x*y + y^2
  constructor
  · exact_mod_cast he
  · have hx' : (0 : ℤ) < x := by exact_mod_cast hx
    positivity

private theorem zero_norm {u : Vec} (h : normSq u = 0) : u = 0 := by
  obtain ⟨x,y⟩ := u
  change x^2 + x*y + y^2 = 0 at h
  apply Prod.ext
  · change x = 0
    by_contra hn
    nlinarith [sq_pos_of_ne_zero hn, sq_nonneg y, sq_nonneg (x+y)]
  · change y = 0
    by_contra hn
    nlinarith [sq_pos_of_ne_zero hn, sq_nonneg x, sq_nonneg (x+y)]

private theorem norm_negation (u : Vec) : normSq (-u) = normSq u := by
  simp [normSq]

private theorem geo_congr_rot (u : Vec) (i : Fin 6) : Congruent u ((rot^[i.val]) u) :=
  ⟨u, ⟨0, Or.inl rfl⟩, ⟨i, Or.inl rfl⟩⟩

private theorem geo_opposite {u v : Vec} (h : u+v=0) : Congruent u v := by
  have hv : v = -u := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact h
  have hh : (rot^[3]) u = -u := by
    apply Prod.ext <;> simp [Function.iterate_succ_apply', rot]
  rw [hv, ← hh]
  exact geo_congr_rot u (3 : Fin 6)

/-- An equilateral triple in the plane has two directions differing by a third turn. -/
private theorem geo_triple {u v : Vec} (h₁ : normSq v = normSq u)
    (h₂ : normSq (u+v) = normSq u) : Congruent u v := by
  have h :
      normSq (v-(rot^[2]) u) * normSq (v-(rot^[4]) u) =
        (normSq v - normSq u)^2 + (normSq (u+v) - normSq u)^2 -
          (normSq v - normSq u)*(normSq (u+v) - normSq u) := by
    simp [normSq, Function.iterate_succ_apply', rot]
    ring
  rw [h₁, h₂] at h
  simp only [sub_self, zero_pow (by decide : 2 ≠ 0), add_zero, mul_zero] at h
  rcases mul_eq_zero.mp h with h | h
  · rw [sub_eq_zero.mp (zero_norm h)]
    exact geo_congr_rot u (2 : Fin 6)
  · rw [sub_eq_zero.mp (zero_norm h)]
    exact geo_congr_rot u (4 : Fin 6)

private def dot₂ (u v : Vec) : ℤ :=
  2*u.1*v.1 + u.1*v.2 + u.2*v.1 + 2*u.2*v.2

private theorem geo_quad {a b c : Vec} (hb : normSq b = normSq a)
    (hc : normSq c = normSq a) (hd : normSq (a+b+c) = normSq a) :
    Congruent a b ∨ Congruent a c ∨ Congruent b c := by
  have h₁ : dot₂ (a+b) (a+c) = 0 := by
    simp [dot₂, normSq] at *
    linear_combination hd - hb - hc
  have h₂ : dot₂ (a+b) (b+c) = 0 := by
    simp [dot₂, normSq] at *
    linear_combination hd + hb - hc
  have h₃ : dot₂ (a+c) (b+c) = 0 := by
    simp [dot₂, normSq] at *
    linear_combination hd - hb + hc
  have gram (u v w : Vec) :
      8*normSq u*normSq v*normSq w + 2*dot₂ u v*dot₂ v w*dot₂ u w -
      2*normSq u*(dot₂ v w)^2 - 2*normSq v*(dot₂ u w)^2 -
      2*normSq w*(dot₂ u v)^2 = 0 := by
    unfold dot₂ normSq
    ring
  have h := gram (a+b) (a+c) (b+c)
  rw [h₁, h₂, h₃] at h
  simp at h
  rcases h with (h | h) | h
  · exact Or.inl (geo_opposite (zero_norm h))
  · exact Or.inr (Or.inl (geo_opposite (zero_norm h)))
  · exact Or.inr (Or.inr (geo_opposite (zero_norm h)))

theorem walk_length_ge {k : ℕ} {w : List Vec} (hw : w ≠ []) (hs : ∀ v ∈ w, Step k v)
    (hp : w.Pairwise (fun u v => ¬ Congruent u v)) (hz : w.sum = 0) : 5 ≤ w.length := by
  rcases w with _ | ⟨a,w⟩
  · exact (hw rfl).elim
  have ha := geo_step_norm (hs a (by simp))
  rcases w with _ | ⟨b,w⟩
  · simp at hz
    simpa [hz, normSq] using ha.2
  have hb := geo_step_norm (hs b (by simp))
  have hab := (List.pairwise_cons.mp hp).1 b (by simp)
  rcases w with _ | ⟨c,w⟩
  · simp at hz
    exact (hab (geo_opposite hz)).elim
  have hc := geo_step_norm (hs c (by simp))
  have hac := (List.pairwise_cons.mp hp).1 c (by simp)
  have hbc := (List.pairwise_cons.mp (List.pairwise_cons.mp hp).2).1 c (by simp)
  rcases w with _ | ⟨d,w⟩
  · have habc : a+b = -c := by
      rw [eq_neg_iff_add_eq_zero]
      simpa [add_assoc] using hz
    apply (hab _).elim
    apply geo_triple (hb.1.trans ha.1.symm)
    rw [habc, norm_negation, hc.1, ha.1]
  rcases w with _ | ⟨e,w⟩
  · have hd := geo_step_norm (hs d (by simp))
    have habcd : a+b+c = -d := by
      rw [eq_neg_iff_add_eq_zero]
      simpa [add_assoc] using hz
    have hall := geo_quad (a := a) (b := b) (c := c) (hb.1.trans ha.1.symm)
      (hc.1.trans ha.1.symm) (by rw [habcd, norm_negation, hd.1, ha.1])
    exact (hall.elim hab (fun h => h.elim hac hbc)).elim
  · simp

end HohnProof

namespace HohnProof
open OMA.S_oeis_a387031

private def PrimitivePair (k : ℕ) (s : ℕ × ℕ) : Prop :=
  0 < s.1 ∧ 0 < s.2 ∧ s.1^2+s.1*s.2+s.2^2=k^2 ∧ Nat.gcd (Nat.gcd s.1 s.2) k = 1

private theorem primitive_of_good {k : ℕ} {s : ℕ × ℕ} (h : Good k s) : PrimitivePair k s :=
  ⟨h.1, lt_of_lt_of_le h.1 h.2.1, h.2.2⟩

private theorem primitive_swap {k : ℕ} {s : ℕ × ℕ} (h : PrimitivePair k s) :
    PrimitivePair k s.swap := by
  obtain ⟨hx, hy, he, hg⟩ := h
  exact ⟨hy, hx, by dsimp; linarith only [he], by dsimp; rwa [Nat.gcd_comm s.2 s.1]⟩

private theorem pair_denom_unit {k : ℕ} {s : ℕ × ℕ} (h : PrimitivePair k s) :
    IsUnit (s.2 : ZMod (k ^ 2)) := by
  obtain ⟨hx, hy, he, hg⟩ := h
  apply (ZMod.isUnit_iff_coprime _ _).2
  apply Nat.Coprime.pow_right
  by_contra hcop
  obtain ⟨p, hp, hpy, hpk⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcop
  have hsum : p ∣ (s.1^2+s.1*s.2)+s.2^2 := he ▸ dvd_pow hpk (by decide : 2 ≠ 0)
  have hx2 : p ∣ s.1^2 :=
    (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hpy s.1)).mpr
      ((Nat.dvd_add_iff_left (dvd_pow hpy (by decide : 2 ≠ 0))).mpr hsum)
  have hd := Nat.dvd_gcd (Nat.dvd_gcd (hp.dvd_of_dvd_pow hx2) hpy) hpk
  rw [hg] at hd
  exact hp.not_dvd_one hd

private def ratio (k : ℕ) (s : ℕ × ℕ) : ZMod (k ^ 2) :=
  s.1 * (s.2 : ZMod (k ^ 2))⁻¹

private theorem ratio_mul_den {k : ℕ} {s : ℕ × ℕ} (h : PrimitivePair k s) :
    ratio k s * (s.2 : ZMod (k ^ 2)) = (s.1 : ZMod (k ^ 2)) := by
  rw [ratio, mul_assoc, ZMod.inv_mul_of_unit _ (pair_denom_unit h), mul_one]

private theorem ratio_root {k : ℕ} {s : ℕ × ℕ} (h : PrimitivePair k s) :
    ratio k s ^ 2 + ratio k s + 1 = 0 := by
  let R := ZMod (k ^ 2)
  have hxy : (s.1 : ZMod (k^2)) ^ 2 + (s.1 : ZMod (k^2)) * s.2 + (s.2 : ZMod (k^2)) ^ 2 = 0 := by
    rw [← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_pow, ← Nat.cast_add,
      h.2.2.1, ZMod.natCast_self]
  have hmul : (ratio k s ^ 2 + ratio k s + 1) * (s.2 : ZMod (k ^ 2)) ^ 2 = 0 := by
    calc
      _ = (ratio k s * s.2)^2 + (ratio k s * s.2) * s.2 + (s.2 : ZMod (k^2))^2 := by ring
      _ = 0 := by rw [ratio_mul_den h]; exact hxy
  exact ((pair_denom_unit h).pow 2).mul_left_inj.mp (by simpa using hmul)

private theorem coord_lt {k : ℕ} {s : ℕ × ℕ} (h : PrimitivePair k s) : s.1 < k ∧ s.2 < k := by
  obtain ⟨hx,hy,he,_⟩ := h
  constructor <;> by_contra! hbad
  · have hp := Nat.pow_le_pow_left hbad 2
    nlinarith
  · have hp := Nat.pow_le_pow_left hbad 2
    nlinarith

private theorem pair_inj {k : ℕ} (hk : 0 < k) {s t : ℕ × ℕ}
    (hs : PrimitivePair k s) (ht : PrimitivePair k t) (he : ratio k s = ratio k t) : s=t := by
  have cross : (s.1 : ZMod (k^2)) * t.2 = (t.1 : ZMod (k^2)) * s.2 := by
    rw [← ratio_mul_den hs, ← ratio_mul_den ht, he]
    ring
  have hmod : ((s.1*t.2 : ℕ) : ZMod (k^2)) = ((t.1*s.2 : ℕ) : ZMod (k^2)) := by simpa using cross
  obtain ⟨hsx,hsy⟩ := coord_lt hs
  obtain ⟨htx,hty⟩ := coord_lt ht
  have less₁ : s.1 * t.2 < k^2 := by rw [pow_two]; exact Nat.mul_lt_mul_of_lt_of_le hsx hty.le hk
  have less₂ : t.1 * s.2 < k^2 := by rw [pow_two]; exact Nat.mul_lt_mul_of_lt_of_le htx hsy.le hk
  have det : s.1 * t.2 = t.1 * s.2 := by
    simpa only [ZMod.val_natCast_of_lt less₁, ZMod.val_natCast_of_lt less₂] using congrArg ZMod.val hmod
  have scaled : k^2 * t.2^2 = k^2 * s.2^2 := by
    calc
      _ = (s.1*t.2)^2 + (s.1*t.2)*(s.2*t.2) + (s.2*t.2)^2 := by rw [← hs.2.2.1]; ring
      _ = (t.1*s.2)^2 + (t.1*s.2)*(s.2*t.2) + (s.2*t.2)^2 := by rw [det]
      _ = _ := by rw [← ht.2.2.1]; ring
  have hsq := Nat.eq_of_mul_eq_mul_left (show 0 < k^2 by positivity) scaled
  have hsecond : t.2 = s.2 := by nlinarith
  rw [hsecond] at det
  exact Prod.ext (Nat.eq_of_mul_eq_mul_right hs.2.1 det) hsecond.symm

private theorem good_strict {k : ℕ} {s : ℕ × ℕ} (hs : Good k s) : s.1 < s.2 := by
  have h := primitive_of_good hs
  by_contra! hbad
  have he : s.1 = s.2 := by have := hs.2.1; omega
  have hone : ratio k s = 1 := by
    unfold ratio
    rw [he, ZMod.mul_inv_of_unit _ (pair_denom_unit h)]
  have hroot := ratio_root h
  rw [hone] at hroot
  have hthree : ((3:ℕ) : ZMod (k^2)) = 0 := by convert hroot using 1; norm_num
  have hd := (ZMod.natCast_eq_zero_iff _ _).1 hthree
  have hle := Nat.le_of_dvd (by decide : 0 < 3) hd
  have hpos := hs.1
  have hn := h.2.2.1
  rw [he] at hn
  by_cases hk : k ≤ 1
  · have := Nat.pow_le_pow_left hk 2
    nlinarith
  · have := Nat.pow_le_pow_left (show 2 ≤ k by omega) 2
    omega

theorem sector_bound (k : ℕ) [NeZero (k^2)] (hk : 0 < k) (S : Finset (ℕ × ℕ))
    (hS : ∀ s ∈ S, Good k s) :
    2 * S.card ≤ (Finset.univ.filter (fun r : ZMod (k^2) => r^2 + r + 1 = 0)).card := by
  classical
  let T := S ∪ S.image Prod.swap
  have hdisj : Disjoint S (S.image Prod.swap) := by
    refine Finset.disjoint_left.mpr ?_
    intro s hs ht
    obtain ⟨t, htS, rfl⟩ := Finset.mem_image.mp ht
    have h1 := good_strict (hS t htS)
    have h2 := good_strict (hS t.swap hs)
    exact (not_lt_of_gt h1) h2
  have hT : ∀ s ∈ T, PrimitivePair k s := by
    intro s hs
    rcases Finset.mem_union.mp hs with h|h
    · exact primitive_of_good (hS _ h)
    · obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp h
      exact primitive_swap (primitive_of_good (hS _ ht))
  have hcard : T.card = 2 * S.card := by
    rw [Finset.card_union_of_disjoint hdisj,Finset.card_image_of_injective _ Prod.swap_injective]
    omega
  rw [← hcard]
  apply Finset.card_le_card_of_injOn (ratio k)
  · intro s hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ratio_root (hT s hs)⟩
  · intro s hs t ht he
    exact pair_inj hk (hT s hs) (hT t ht) he

end HohnProof

namespace HohnProof

private abbrev QRoot (R : Type*) [Ring R] := {r : R // r^2+r+1=0}

private def asUnit {R : Type*} [CommRing R] (r : QRoot R) : Rˣ where
  val := r.val
  inv := r.val^2
  val_inv := by linear_combination (r.val-1)*r.property
  inv_val := by linear_combination (r.val-1)*r.property

private theorem cyclicRootBound (R : Type*) [CommRing R] [Fintype R] [DecidableEq R]
    [IsCyclic Rˣ] (h3 : (3:R) ≠ 0) : Fintype.card (QRoot R) ≤ 2 := by
  classical
  let s : Finset Rˣ := Finset.univ.filter fun u => u^3=1
  have hs : s.card ≤ 3 := IsCyclic.card_pow_eq_one_le (by decide)
  have h1 : 1 ∈ s := by simp [s]
  let f (r : QRoot R) : ↥(s.erase 1) := ⟨asUnit r, by
    apply Finset.mem_erase.mpr
    constructor
    · intro heq
      have hr : r.val = 1 := congrArg Units.val heq
      apply h3
      have hh := r.property
      rw [hr] at hh
      linear_combination hh
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, Units.ext ?_⟩
      change r.val^3 = 1
      linear_combination (r.val-1)*r.property⟩
  have hf : Function.Injective f := by
    intro a b h
    exact Subtype.ext (congrArg (fun z : ↥(s.erase 1) => (z.val : R)) h)
  have h := Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe, Finset.card_erase_of_mem h1] at h
  omega

private theorem primePowerRootBound {p e : ℕ} (hp : p.Prime) (he : 0 < e)
    (hp3 : p ≠ 3) [NeZero (p^e)] : Fintype.card (QRoot (ZMod (p^e))) ≤ 2 := by
  classical
  have hd : p ∣ p^e := dvd_pow_self _ he.ne'
  by_cases hp2 : p = 2
  · subst p
    let f := ZMod.castHom hd (ZMod 2)
    have hnone : IsEmpty (QRoot (ZMod (2^e))) := ⟨fun x => by
      have h := congrArg f x.property
      simp only [map_add,map_pow,map_one,map_zero] at h
      exact (by decide : ∀ r : ZMod 2, ¬ (r^2+r+1=0)) (f x.val) h⟩
    simp [Fintype.card_eq_zero]
  · letI := ZMod.isCyclic_units_of_prime_pow p hp hp2 e
    apply cyclicRootBound
    intro h
    have h' : p^e ∣ 3 := (ZMod.natCast_eq_zero_iff 3 (p^e)).mp (by exact_mod_cast h)
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hd.trans h'))

theorem root_count {k : ℕ} (hk : 0 < k) (h3 : ¬ 3 ∣ k) [NeZero (k^2)] :
    (Finset.univ.filter (fun r : ZMod (k^2) => r^2+r+1=0)).card ≤
      2^k.primeFactors.card := by
  classical
  let N := k^2
  have hN : N ≠ 0 := pow_ne_zero _ hk.ne'
  let S := N.primeFactors
  let B (p : S) := ZMod (p.val ^ N.factorization p.val)
  have prime (p : S) : p.val.Prime := Nat.prime_of_mem_primeFactors p.property
  letI (p : S) : NeZero (p.val ^ N.factorization p.val) :=
    ⟨pow_ne_zero _ (prime p).ne_zero⟩
  let equiv := ZMod.equivPi N hN
  let f (x : QRoot (ZMod N)) (p : S) : QRoot (B p) := ⟨equiv x.val p, by
    have h := congrArg (fun y => equiv y p) x.property
    simpa only [map_add,map_pow,map_one,map_zero,Pi.add_apply,Pi.pow_apply,
      Pi.one_apply,Pi.zero_apply] using h⟩
  have hinj : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    apply equiv.injective
    funext p
    exact congrArg Subtype.val (congrFun h p)
  have hb (p : S) : Fintype.card (QRoot (B p)) ≤ 2 := by
    have hd := Nat.dvd_of_mem_primeFactors p.property
    have hd' : p.val ∣ k := (prime p).dvd_of_dvd_pow hd
    exact primePowerRootBound (prime p) ((prime p).factorization_pos_of_dvd hN hd)
      (fun he => h3 (he ▸ hd'))
  have h := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_pi] at h
  have hprod : (∏ p : S, Fintype.card (QRoot (B p))) ≤ ∏ _p : S, 2 :=
    Finset.prod_le_prod (by simp) (fun p _ => hb p)
  have hcard := h.trans hprod
  simpa [QRoot,Fintype.card_subtype,N,S,Nat.primeFactors_pow k (by decide : 2 ≠ 0)] using hcard

end HohnProof

open OMA.S_oeis_a387031

namespace HohnProof

private theorem no_common_prime {k p : ℕ} {s : ℕ × ℕ} (hg : Good k s)
    (hp : p.Prime) (hk : p ∣ k) (hx : p ∣ s.1) (hy : p ∣ s.2) : False := by
  have hd := Nat.dvd_gcd (Nat.dvd_gcd hx hy) hk
  rw [hg.2.2.2] at hd
  exact hp.not_dvd_one hd

private theorem three_excluded {k : ℕ} {s : ℕ × ℕ} (hg : Good k s) : ¬ 3 ∣ k := by
  intro hd
  have hd9 : 9 ∣ k^2 := by simpa using pow_dvd_pow_of_dvd hd 2
  have hz := congrArg (fun n : ℕ => (n : ZMod 9)) hg.2.2.1
  push_cast at hz
  have hkz := (ZMod.natCast_eq_zero_iff (k^2) 9).2 hd9
  push_cast at hkz
  rw [hkz] at hz
  have residues : ∀ a b : ZMod 9, a^2+a*b+b^2=0 →
      a.val % 3 = 0 ∧ b.val % 3 = 0 := by decide
  obtain ⟨hx, hy⟩ := residues _ _ hz
  rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9)] at hx hy
  exact no_common_prime hg Nat.prime_three hd (Nat.dvd_of_mod_eq_zero hx) (Nat.dvd_of_mod_eq_zero hy)

private theorem primes_one_mod_six {k p : ℕ} {s : ℕ × ℕ} (hg : Good k s)
    (h3 : ¬ 3 ∣ k) (hp : p.Prime) (hpk : p ∣ k) : p % 6 = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hz := congrArg (fun n : ℕ => (n : ZMod p)) hg.2.2.1
  push_cast at hz
  have hkz := (ZMod.natCast_eq_zero_iff k p).2 hpk
  rw [hkz] at hz
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hz
  have hy : (s.2 : ZMod p) ≠ 0 := by
    intro he
    have hxs : (s.1 : ZMod p)^2 = 0 := by simpa [he] using hz
    have hx : (s.1 : ZMod p) = 0 := by simpa using hxs
    exact no_common_prime hg hp hpk ((ZMod.natCast_eq_zero_iff _ _).1 hx)
      ((ZMod.natCast_eq_zero_iff _ _).1 he)
  let r : ZMod p := s.1 / (s.2 : ZMod p)
  have hq : r^2+r+1=0 := by
    dsimp [r]
    field_simp [hy]
    linear_combination hz
  have hc : r^3=1 := by linear_combination (r-1)*hq
  have hnz : r ≠ 0 := by intro he; simp [he] at hq
  have hne : r ≠ 1 := by
    intro he
    have hh : ((3 : ℕ) : ZMod p) = 0 := by
      rw [he] at hq
      linear_combination hq
    have hp3 := (ZMod.natCast_eq_zero_iff 3 p).1 hh
    have heq := (Nat.dvd_prime Nat.prime_three).1 hp3
    rcases heq with ha | ha
    · exact hp.ne_one ha
    · exact h3 (ha ▸ hpk)
  have ho : orderOf r = 3 := orderOf_eq_prime hc hne
  have hd := ZMod.orderOf_dvd_card_sub_one hnz
  rw [ho] at hd
  rcases hp.eq_two_or_odd with he | he <;> omega

theorem good_arithmetic {k : ℕ} {s : ℕ × ℕ} (hg : Good k s) :
    0 < k ∧ (¬ 3 ∣ k) ∧ ∀ p ∈ k.primeFactors, p % 6 = 1 := by
  have hk : 0 < k := by
    by_contra! h
    have he := hg.2.2.1
    have hx := hg.1
    have hx2 : 0 < s.1^2 := pow_pos hx _
    have hk0 : k = 0 := by omega
    rw [hk0] at he
    norm_num at he
    omega
  have h3 := three_excluded hg
  refine ⟨hk, h3, ?_⟩
  intro p hp
  exact primes_one_mod_six hg h3 (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)

end HohnProof

open OMA.S_oeis_a387031 HohnProof

theorem OMA.solution : type_of% @OMA.S_oeis_a387031.main := by
  classical
  intro k h
  obtain ⟨w, hw, hs, hp, hz⟩ := h
  let rep (v : Vec) : ℕ × ℕ := if h : Step k v then h.choose else (0,0)
  have spec (v : Vec) (h : v ∈ w) : Good k (rep v) ∧ Oriented (castVec (rep v)) v := by
    have hv := hs v h
    simpa [rep, hv] using hv.choose_spec
  have nodup : (w.map rep).Nodup := by
    change (w.map rep).Pairwise (· ≠ ·)
    rw [List.pairwise_map]
    apply hp.imp_of_mem
    intro a b ha hb hne he
    apply hne
    exact ⟨castVec (rep a), (spec a ha).2, he ▸ (spec b hb).2⟩
  let S := (w.map rep).toFinset
  have good (s : ℕ × ℕ) (h : s ∈ S) : Good k s := by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    exact (spec v hv).1
  obtain ⟨v, hv⟩ : ∃ v, v ∈ w := by
    cases w with
    | nil => contradiction
    | cons a t => exact ⟨a, by simp⟩
  obtain ⟨hk,h₃,hp₆⟩ := good_arithmetic (spec v hv).1
  let : NeZero (k^2) := ⟨pow_ne_zero _ hk.ne'⟩
  have hcount := (sector_bound k hk S good).trans (root_count hk h₃)
  have hlen := walk_length_ge hw hs hp hz
  have hcard : S.card = w.length := by simpa [S] using List.toFinset_card_of_nodup nodup
  refine ⟨?_, hp₆⟩
  by_contra! hsmall
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (show k.primeFactors.card ≤ 3 by omega)
  norm_num at hpow
  omega
