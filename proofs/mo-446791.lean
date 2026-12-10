import OMAStatements.S_mo_446791

/-!
For each proposed linear bound we build a cyclic group and three admissible sets
whose zero-sum count exceeds the bound. The basic block adapts the example of
two cyclically permuted coordinate triples in Section 5 of Cohn, Kleinberg,
Szegedy and Umans, Group-theoretic algorithms for matrix multiplication,
https://arxiv.org/abs/math/0511460 . We use distinct prime moduli for the three
coordinates. Cartesian products of independent blocks are again cyclic by the
Chinese remainder theorem. With sufficiently large primes, each block increases
the count per residue by a factor of at least three halves.
-/

namespace STP

def UniqueThird {G : Type} [AddCommGroup G] (A B C : G → Prop) : Prop :=
  ∀ a b c e : G, A a → B b → C c → A (-(b+c)) → B (-(a+c)) →
    C e → A (-(b+e)) → B (-(a+e)) → c=e

structure Family (G : Type) [AddCommGroup G] where
  A : G → Prop
  B : G → Prop
  C : G → Prop
  ab : UniqueThird A B C
  bc : UniqueThird B C A
  ca : UniqueThird C A B

noncomputable def count {G : Type} [AddCommGroup G] [Fintype G] (F : Family G) : ℕ := by
  classical
  exact (Finset.univ.filter (fun t : G × G × G =>
    F.A t.1 ∧ F.B t.2.1 ∧ F.C t.2.2 ∧ t.1 + t.2.1 + t.2.2 = 0)).card

end STP

namespace STP

variable {G H : Type} [AddCommGroup G] [AddCommGroup H]

def paired (f : Family G) (g : Family H) : Family (G × H) where
  A := fun x => f.A x.1 ∧ g.A x.2
  B := fun x => f.B x.1 ∧ g.B x.2
  C := fun x => f.C x.1 ∧ g.C x.2
  ab := by
    intro a b c e ha hb hc hc1 hc2 he he1 he2
    exact Prod.ext (f.ab _ _ _ _ ha.1 hb.1 hc.1 hc1.1 hc2.1 he.1 he1.1 he2.1)
      (g.ab _ _ _ _ ha.2 hb.2 hc.2 hc1.2 hc2.2 he.2 he1.2 he2.2)
  bc := by
    intro a b c e ha hb hc hc1 hc2 he he1 he2
    exact Prod.ext (f.bc _ _ _ _ ha.1 hb.1 hc.1 hc1.1 hc2.1 he.1 he1.1 he2.1)
      (g.bc _ _ _ _ ha.2 hb.2 hc.2 hc1.2 hc2.2 he.2 he1.2 he2.2)
  ca := by
    intro a b c e ha hb hc hc1 hc2 he he1 he2
    exact Prod.ext (f.ca _ _ _ _ ha.1 hb.1 hc.1 hc1.1 hc2.1 he.1 he1.1 he2.1)
      (g.ca _ _ _ _ ha.2 hb.2 hc.2 hc1.2 hc2.2 he.2 he1.2 he2.2)

private theorem unique_pull (e : H ≃+ G) {A B C : G → Prop} (hh : UniqueThird A B C) :
    UniqueThird (A ∘ e) (B ∘ e) (C ∘ e) := by
  intro a b c d ha hb hc hc1 hc2 hd hd1 hd2
  apply e.injective
  simp only [Function.comp_apply, map_neg, map_add] at hc1 hc2 hd1 hd2
  exact hh _ _ _ _ ha hb hc hc1 hc2 hd hd1 hd2

def pull (e : H ≃+ G) (f : Family G) : Family H where
  A := f.A ∘ e
  B := f.B ∘ e
  C := f.C ∘ e
  ab := unique_pull e f.ab
  bc := unique_pull e f.bc
  ca := unique_pull e f.ca

noncomputable def triples [Fintype G] (f : Family G) : Finset (G × G × G) := by
  classical
  exact Finset.univ.filter fun t => f.A t.1 ∧ f.B t.2.1 ∧ f.C t.2.2 ∧ t.1 + t.2.1 + t.2.2 = 0

private theorem in_triples [Fintype G] (f : Family G) (a b c : G) :
    (a,b,c) ∈ triples f ↔ f.A a ∧ f.B b ∧ f.C c ∧ a+b+c=0 := by classical simp [triples]

theorem paired_count [Fintype G] [Fintype H] (f : Family G) (g : Family H) :
    count f * count g ≤ count (paired f g) := by
  classical
  let u := fun (x : (G × G × G) × (H × H × H)) =>
    ((x.1.1,x.2.1),(x.1.2.1,x.2.2.1),(x.1.2.2,x.2.2.2))
  have maps : Set.MapsTo u ((triples f) ×ˢ (triples g) : Finset _) (triples (paired f g)) := by
    rintro ⟨⟨a,b,c⟩,⟨x,y,z⟩⟩ ht
    obtain ⟨hf,hg⟩ := Finset.mem_product.mp ht
    obtain ⟨ha,hb,hc,h⟩ := (in_triples f _ _ _).mp hf
    obtain ⟨hx,hy,hz,k⟩ := (in_triples g _ _ _).mp hg
    exact (in_triples (paired f g) _ _ _).mpr ⟨⟨ha,hx⟩,⟨hb,hy⟩,⟨hc,hz⟩,Prod.ext h k⟩
  have inj : Function.Injective u := by
    rintro ⟨⟨a,b,c⟩,⟨x,y,z⟩⟩ ⟨⟨a',b',c'⟩,⟨x',y',z'⟩⟩ eqn
    simp only [u, Prod.mk.injEq] at eqn ⊢
    tauto
  have h := Finset.card_le_card_of_injOn _ maps inj.injOn
  simpa only [Finset.card_product,triples,count] using h

theorem pull_count [Fintype G] [Fintype H] (e : H ≃+ G) (f : Family G) :
    count f ≤ count (pull e f) := by
  classical
  let u := fun (t : G × G × G) => (e.symm t.1,e.symm t.2.1,e.symm t.2.2)
  have maps : Set.MapsTo u (triples f) (triples (pull e f)) := by
    rintro ⟨a,b,c⟩ ht
    obtain ⟨ha,hb,hc,h⟩ := (in_triples f a b c).mp ht
    apply (in_triples (pull e f) _ _ _).mpr
    simpa only [u,pull,Function.comp_apply,AddEquiv.apply_symm_apply,←map_add,h,map_zero] using
      (show f.A a ∧ f.B b ∧ f.C c ∧ (0 : H)=0 from ⟨ha,hb,hc,rfl⟩)
  have inj : Function.Injective u := fun x y eqn => by
    rcases x with ⟨a,b,c⟩;rcases y with ⟨v,w,z⟩
    simpa [u] using eqn
  exact Finset.card_le_card_of_injOn _ maps inj.injOn

end STP

namespace STP

open OMA.S_mo_446791
variable {G : Type} [AddCommGroup G] [Fintype G]

noncomputable def points (P : G → Prop) : Finset G := by
  classical exact Finset.univ.filter P

omit [AddCommGroup G] in
private theorem mem_points {P : G → Prop} {v : G} : v ∈ points P ↔ P v := by
  classical simp [points]

private theorem common_card [DecidableEq G] {P Q R : G → Prop} (hh : UniqueThird P Q R)
    (a b : G) (ha : a ∈ points P) (hb : b ∈ points Q) :
    ((points P).image (· + b) ∩ (points Q).image (· + a) ∩ (points R).image (fun c => -c)).card ≤ 1 := by
  classical
  have readmem {x : G} (hx : x ∈ (points P).image (· + b) ∩ (points Q).image (· + a) ∩
        (points R).image (fun c => -c)) :
      R (-x) ∧ P (-(b + -x)) ∧ Q (-(a + -x)) := by
    obtain ⟨h12,h3⟩ := Finset.mem_inter.mp hx
    obtain ⟨h1,h2⟩ := Finset.mem_inter.mp h12
    obtain ⟨p,hp,ep⟩ := Finset.mem_image.mp h1
    obtain ⟨q,hq,eqn⟩ := Finset.mem_image.mp h2
    obtain ⟨r,hr,er⟩ := Finset.mem_image.mp h3
    refine ⟨?_,?_,?_⟩
    · simpa [←er] using mem_points.mp hr
    · simpa [←ep] using mem_points.mp hp
    · simpa [←eqn] using mem_points.mp hq
  apply Finset.card_le_one.mpr
  intro x hx y hy
  obtain ⟨rx,px,qx⟩ := readmem hx
  obtain ⟨ry,py,qy⟩ := readmem hy
  exact neg_injective (hh a b (-x) (-y) (mem_points.mp ha) (mem_points.mp hb) rx px qx ry py qy)

theorem admiss {n : ℕ} [NeZero n] (F : Family (ZMod n)) :
    Admissible n (points F.A) (points F.B) (points F.C) := by
  classical
  refine ⟨fun a ha b hb => common_card F.ab a b ha hb,?_,?_⟩
  · intro a ha c hc
    simpa only [Finset.inter_comm, Finset.inter_left_comm, Finset.inter_assoc] using
      common_card F.ca c a hc ha
  · intro b hb c hc
    simpa only [Finset.inter_comm, Finset.inter_left_comm, Finset.inter_assoc] using
      common_card F.bc b c hb hc

theorem num_eq {n : ℕ} [NeZero n] (F : Family (ZMod n)) :
    numSolutions n (points F.A) (points F.B) (points F.C) = count F := by
  classical
  unfold numSolutions count
  congr 1
  ext ⟨a,b,c⟩
  simp only [Finset.mem_filter, Finset.mem_product, mem_points, Finset.mem_univ, true_and]
  tauto

end STP

/-! The two cyclic assignments of the coordinate planes give a family of zero-sum triples. -/

namespace STP

section Shapes

variable {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]

private def xy (v : X × Y × Z) : Prop := v.1 ≠ 0 ∧ v.2.1 ≠ 0 ∧ v.2.2 = 0
private def yz (v : X × Y × Z) : Prop := v.1 = 0 ∧ v.2.1 ≠ 0 ∧ v.2.2 ≠ 0
private def zx (v : X × Y × Z) : Prop := v.1 ≠ 0 ∧ v.2.1 = 0 ∧ v.2.2 ≠ 0

private def planeA (v : X × Y × Z) : Prop := xy v ∨ yz v
private def planeB (v : X × Y × Z) : Prop := yz v ∨ zx v
private def planeC (v : X × Y × Z) : Prop := zx v ∨ xy v

private def planeFamily : Family (X × Y × Z) := by
  refine { A := planeA, B := planeB, C := planeC, ab := ?_, bc := ?_, ca := ?_ }
  all_goals
    intro a b c e ha hb hc hbc hac he hbe hae
    simp only [planeA, planeB, planeC, xy, yz, zx, Prod.fst_neg, Prod.snd_neg,
      Prod.fst_add, Prod.snd_add, neg_eq_zero, add_eq_zero_iff_eq_neg] at *
    apply Prod.ext
    · grind [neg_zero, neg_inj, neg_eq_zero]
    · apply Prod.ext <;> grind [neg_zero, neg_inj, neg_eq_zero]

private abbrev PlaneParams (X Y Z : Type) [Zero X] [Zero Y] [Zero Z] :=
  Bool × {x : X // x ≠ 0} × {y : Y // y ≠ 0} × {z : Z // z ≠ 0}

private def planeTriple : PlaneParams X Y Z → (X × Y × Z) × (X × Y × Z) × (X × Y × Z)
  | (false, x, y, z) => ((x, y, 0), (0, -y, z), (-x, 0, -z))
  | (true, x, y, z) => ((0, y, z), (x, 0, -z), (-x, -y, 0))

private theorem planeTriple_injective : Function.Injective (planeTriple (X := X) (Y := Y) (Z := Z)) := by
  rintro ⟨i, ⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩ ⟨j, ⟨x', hx'⟩, ⟨y', hy'⟩, ⟨z', hz'⟩⟩ h
  cases i <;> cases j <;> simp_all [planeTriple]

end Shapes

/-- The cyclic coordinate-plane family on three residue groups. -/
noncomputable def planes (p q r : ℕ) [NeZero p] [NeZero q] [NeZero r] :
    Family (ZMod p × ZMod q × ZMod r) := planeFamily

/-- Each choice of three nonzero coordinates gives two distinct zero-sum triples. -/
theorem planes_count (p q r : ℕ) [NeZero p] [NeZero q] [NeZero r] :
    2 * (p - 1) * (q - 1) * (r - 1) ≤ count (planes p q r) := by
  classical
  let s := (Finset.univ : Finset (PlaneParams (ZMod p) (ZMod q) (ZMod r)))
  calc
    _ = s.card := by simp [s, PlaneParams, Fintype.card_subtype_compl, Nat.mul_assoc]
    _ ≤ _ := by
      unfold count
      apply Finset.card_le_card_of_injOn planeTriple _ planeTriple_injective.injOn
      rintro ⟨i, ⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩ _
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      cases i <;> simp [planeTriple, planes, planeFamily, planeA, planeB, planeC,
        xy, yz, zx, hx, hy, hz, Prod.mk_add_mk]

end STP

/-! Arithmetic amplification for cyclic families. -/

namespace STP

/-- On the trivial cyclic group, the full family contains the zero triple. -/
theorem exists_positive_seed : ∃ f : Family (ZMod 1), 0 < count f := by
  have unique : UniqueThird (fun _ : ZMod 1 => True) (fun _ => True) (fun _ => True) := by
    intro a b c e
    exact fun _ _ _ _ _ _ _ _ => Subsingleton.elim c e
  let f : Family (ZMod 1) := ⟨_, _, _, unique, unique, unique⟩
  refine ⟨f, Finset.card_pos.mpr ⟨(0, 0, 0), ?_⟩⟩
  simp [f]

/-- Iterating a factor of `3/2` from a positive seed gives arbitrarily large counts per residue. -/
theorem unbounded_of_step
    (step : ∀ (n : ℕ) [NeZero n] (f : Family (ZMod n)),
      ∃ (m : ℕ) (_ : NeZero m) (g : Family (ZMod m)),
        3 * m * count f ≤ 2 * n * count g)
    (seed : Family (ZMod 1)) (hseed : 0 < count seed) :
    ∀ K : ℝ, ∃ (m : ℕ) (_ : NeZero m) (g : Family (ZMod m)), K * m < (count g : ℝ) := by
  have iter (k : ℕ) : ∃ (n : ℕ) (_ : NeZero n) (f : Family (ZMod n)),
      (3 / 2 : ℝ) ^ k ≤ (count f : ℝ) / n := by
    induction k with
    | zero =>
      refine ⟨1, inferInstance, seed, ?_⟩
      simpa using (show (1 : ℝ) ≤ count seed by exact_mod_cast hseed)
    | succ k ih =>
      obtain ⟨n, hn, f, hf⟩ := ih
      obtain ⟨m, hm, g, hg⟩ := step n f
      have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn.out
      have hm' : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm.out
      have hstep : 3 * (m : ℝ) * count f ≤ 2 * (n : ℝ) * count g := by exact_mod_cast hg
      refine ⟨m, hm, g, ?_⟩
      calc
        (3 / 2 : ℝ) ^ (k + 1) = 3 / 2 * (3 / 2) ^ k := pow_succ' _ _
        _ ≤ 3 / 2 * ((count f : ℝ) / n) := mul_le_mul_of_nonneg_left hf (by norm_num)
        _ ≤ (count g : ℝ) / m := by
          rw [← mul_div_assoc, div_le_div_iff₀ hn' hm']
          linarith only [hstep]
  intro K
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt K (by norm_num : (1 : ℝ) < 3 / 2)
  obtain ⟨m, hm, g, hg⟩ := iter k
  exact ⟨m, hm, g, (lt_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hm.out)).mp (hk.trans_le hg)⟩

/-- Choose three mutually coprime prime moduli whose product is coprime to `n`
and whose predecessor product yields the amplification factor. -/
theorem exists_amplifying_primes (n : ℕ) [NeZero n] :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧
      n.Coprime (p * (q * r)) ∧ p.Coprime (q * r) ∧ q.Coprime r ∧
      3 * (p * (q * r)) ≤ 2 * (2 * (p - 1) * (q - 1) * (r - 1)) := by
  obtain ⟨p, hp, pp⟩ := Nat.exists_infinite_primes (n + 21)
  obtain ⟨q, hq, pq⟩ := Nat.exists_infinite_primes (p + 1)
  obtain ⟨r, hr, pr⟩ := Nat.exists_infinite_primes (q + 1)
  have cop {s : ℕ} (hs : n < s) (ps : s.Prime) : n.Coprime s :=
    (Nat.coprime_of_lt_prime (NeZero.ne n) hs ps).symm
  refine ⟨p, q, r, pp, pq, pr, (cop (by omega) pp).mul_right
    ((cop (by omega) pq).mul_right (cop (by omega) pr)), ?_, ?_, ?_⟩
  · exact ((Nat.coprime_primes pp pq).2 (by omega)).mul_right ((Nat.coprime_primes pp pr).2 (by omega))
  · exact (Nat.coprime_primes pq pr).2 (by omega)
  · have scale (s : ℕ) (hs : 16 ≤ s) : 15 * s ≤ 16 * (s - 1) := by omega
    have h := Nat.mul_le_mul (scale p (by omega))
      (Nat.mul_le_mul (scale q (by omega)) (scale r (by omega)))
    ring_nf at h ⊢
    omega

end STP

namespace STP

theorem one_step
    (block : ∀ (p q r : ℕ) [NeZero p] [NeZero q] [NeZero r],
      ∃ f : Family (ZMod p × ZMod q × ZMod r), 2*(p-1)*(q-1)*(r-1) ≤ count f)
    (primes : ∀ n : ℕ, 0 < n → ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧
      n.Coprime (p*(q*r)) ∧ p.Coprime (q*r) ∧ q.Coprime r ∧
      3*(p*(q*r)) ≤ 2*(2*(p-1)*(q-1)*(r-1))) :
    ∀ (n : ℕ) [NeZero n] (f : Family (ZMod n)),
      ∃ (m : ℕ) (_ : NeZero m) (g : Family (ZMod m)), 3*m*count f ≤ 2*n*count g := by
  intro n inst f
  obtain ⟨p,q,r,hp,hq,hr,ht,hu,hv,ratio⟩ := primes n (Nat.pos_of_ne_zero (NeZero.ne n))
  letI : NeZero p := ⟨hp.ne_zero⟩
  letI : NeZero q := ⟨hq.ne_zero⟩
  letI : NeZero r := ⟨hr.ne_zero⟩
  obtain ⟨g,hg⟩ := block p q r
  let d := p*(q*r)
  let e0 : ZMod d ≃+ (ZMod p × ZMod q × ZMod r) :=
    (ZMod.chineseRemainder hu).toAddEquiv.trans <|
      AddEquiv.prodCongr (AddEquiv.refl _) (ZMod.chineseRemainder hv).toAddEquiv
  let e : ZMod (n*d) ≃+ ZMod n × (ZMod p × ZMod q × ZMod r) :=
    (ZMod.chineseRemainder ht).toAddEquiv.trans (AddEquiv.prodCongr (AddEquiv.refl _) e0)
  let big := pull e (paired f g)
  have dd : NeZero d := inferInstanceAs (NeZero (p*(q*r)))
  letI := dd
  refine ⟨n*d,inferInstance,big,?_⟩
  have hh : 3*d ≤ 2*count g := ratio.trans (Nat.mul_le_mul_left 2 hg)
  calc
    3*(n*d)*count f = (n*count f)*(3*d) := by ring
    _ ≤ (n*count f)*(2*count g) := Nat.mul_le_mul_left _ hh
    _ = 2*n*(count f*count g) := by ring
    _ ≤ 2*n*count big := Nat.mul_le_mul_left _ ((paired_count f g).trans (pull_count e (paired f g)))

end STP

open STP in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_446791.main) := by
  rintro ⟨K,hK⟩
  obtain ⟨seed,hseed⟩ := exists_positive_seed
  have step := one_step
    (fun p q r _ _ _ => ⟨planes p q r, planes_count p q r⟩)
    (fun n hn => by
      letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
      exact exists_amplifying_primes n)
  obtain ⟨m,hm,g,hg⟩ := unbounded_of_step step seed hseed K
  letI := hm
  have up := hK m (Nat.pos_of_ne_zero (NeZero.ne m)) _ _ _ (admiss g)
  rw [num_eq] at up
  exact (not_lt_of_ge up) hg
