import OMAStatements.S_mo_498132
import Mathlib

/-!
# Interval contributions to the failure of h-symmetry

The general link identity is a face-enumerator form of the non-Eulerian
Dehn–Sommerville theory. See Sawaske and Xue, arXiv:2003.00160. Compare
Nyman and Swartz on h-vector inequalities for geometric lattices. For
the fine Bergman fan we use a signed interval recurrence and Weisner's
complement argument. The quantitative bound sums local contributions
from all gaps of all chains simultaneously.
-/

open Finset OMA.S_mo_498132
open scoped Classical
namespace FanDefects
noncomputable section

private lemma symmetry_iff (d : ℕ) (f : ℚ → ℚ) :
    symmetric d f ↔ ∀ t : ℚ, t ≠ 0 → t ≠ -1 → (-1:ℚ)^d * f (-1-t) = f t := by
  have eq (q : ℚ) (h0 : q ≠ 0) (h1 : q ≠ 1) :
      orbit d f q = q^d * orbit d f q⁻¹ ↔
      (-1:ℚ)^d * f (-1-(q-1)⁻¹) = f ((q-1)⁻¹) := by
    have u : (q⁻¹-1)⁻¹ = -1-(q-1)⁻¹ := by
      have w : q⁻¹-1 ≠ 0 := sub_ne_zero.mpr (by simpa using h1)
      have z := sub_ne_zero.mpr h1
      field_simp
      ring
    have v : q * (q⁻¹-1) = (q-1)*(-1) := by rw [mul_sub,mul_inv_cancel₀ h0]; ring
    rw [orbit,orbit,u,←mul_assoc,←mul_pow,v,mul_pow,mul_assoc,eq_comm]
    exact mul_right_inj' (pow_ne_zero _ (sub_ne_zero.mpr h1))
  constructor
  · intro h t ht hn
    have hu : t⁻¹ + 1 ≠ 0 := by
      intro hbad
      apply hn
      have e : t⁻¹ = -1 := by linarith
      simpa using congrArg Inv.inv e
    have hv : t⁻¹+1 ≠ 1 := by simpa using ht
    simpa using (eq _ hu hv).mp (h _ hu hv)
  · intro h q h0 h1
    apply (eq q h0 h1).mpr
    refine h _ (inv_ne_zero (sub_ne_zero.mpr h1)) ?_
    intro e
    apply h0
    have t := congrArg Inv.inv e
    simp only [inv_inv,inv_neg,inv_one] at t
    linarith

private lemma general {V : Type} (K : Finset (Finset V)) (d : ℕ)
    (down : ∀ B ∈ K, ∀ F, F ⊆ B → F ∈ K) (dim : ∀ B ∈ K, B.card ≤ d) :
    (∀ q : ℚ, q ≠ 1 → orbit d (facePoly K) q = ∑ B ∈ K, (q-1)^(d-B.card)) ∧
    (symmetric d (facePoly K) ↔ ∀ t : ℚ, t ≠ 0 → t ≠ -1 →
      (∑ F ∈ K, (linkWeight K d F - 1) * t^F.card) = 0) := by
  constructor
  · intro q h
    rw [orbit,facePoly,Finset.mul_sum]
    apply sum_congr rfl
    intro B hB
    rw [inv_pow,pow_sub₀ _ (sub_ne_zero.mpr h) (dim B hB)]
  have iden (t : ℚ) : ∑ F ∈ K, linkWeight K d F * t^F.card =
      (-1:ℚ)^d * facePoly K (-1-t) := by
    simp only [linkWeight,facePoly,mul_assoc,Finset.sum_mul,← Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro B hb
    have e : K.filter (fun F => F ⊆ B) = B.powerset := by
      ext F
      rw [mem_filter,mem_powerset,and_iff_right_iff_imp]
      exact down B hb F
    have p : ∑ F ∈ B.powerset, t^F.card = (1+t)^B.card := by
      simpa using (Finset.prod_one_add (f := fun _ : V => t) B).symm
    simp only [ite_mul,zero_mul,←sum_filter,e,←Finset.mul_sum,p,←mul_pow]
    rw [show (-1:ℚ)*(1+t) = -1-t by ring]
  rw [symmetry_iff]
  simp only [sub_mul,one_mul,Finset.sum_sub_distrib,iden,sub_eq_zero,facePoly]

variable {L : Type} [Lattice L] [Fintype L] {r : L → ℕ} {a b p : L}
private lemma mid {x : L} : x ∈ inside a b ↔ a < x ∧ x < b := by simp [inside]

private lemma stab (hr : geometric r) (u : ℕ → L → ℚ)
    (init : L → ℚ) (g : L → L → ℚ → ℚ)
    (h0 : ∀ x, u 0 x = init x)
    (hstep : ∀ n x, u (n+1) x = init x + ∑ z ∈ inside a x, g x z (u n z))
    (x : L) (n : ℕ) (hn : r x ≤ n) : u n x = u (r x) x := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    cases n with
    | zero => rw [Nat.eq_zero_of_le_zero hn]
    | succ k =>
      rw [hstep]
      cases e : r x with
      | zero =>
        have he : inside a x = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro z hz
          have := hr.1 (mid.mp hz).2
          omega
        simp [he,h0]
      | succ j =>
        rw [hstep]
        congr 1
        apply sum_congr rfl
        intro z hz
        have l := hr.1 (mid.mp hz).2
        rw [ih k (by omega) z (by omega),ih j (by omega) z (by omega)]

private lemma chainRec (hr : geometric r) (a b : L) (t : ℚ) :
    chains r a b t = 1 + t * ∑ z ∈ inside a b, chains r a z t := by
  have hs := stab (a := a) hr (chainsAux t a) (fun _ => 1) (fun _ _ x => t*x)
    (fun x => rfl) (by intro n x; rw [chainsAux,mul_sum])
  unfold chains
  rw [←hs b (r b+1) (by omega),chainsAux]
  congr 2
  exact sum_congr rfl fun z hz => hs z _ (hr.1 (mid.mp hz).2).le

private lemma chargeRec (hr : geometric r) (s : L → L → L) (a b : L) (t : ℚ) :
    charge s r a b t = cost s a b + t * ∑ z ∈ inside a b,
      (charge s r a z t + chains r a z t * cost s z b) := by
  have hs := stab (a := a) hr (chargeAux s r t a) (cost s a)
    (fun b z x => t * (x + chains r a z t * cost s z b))
    (fun x => rfl) (by intro n x; rw [chargeAux,mul_sum])
  unfold charge
  rw [←hs b (r b+1) (by omega),chargeAux]
  congr 2
  apply sum_congr rfl
  intro z hz
  rw [hs z _ (hr.1 (mid.mp hz).2).le]

private def interval (a b : L) : Finset L := univ.filter fun z => a ≤ z ∧ z ≤ b
private lemma inI {z : L} : z ∈ interval a b ↔ a ≤ z ∧ z ≤ b := by simp [interval]
private lemma inC {z : L} : z ∈ complements a b p ↔ a ≤ z ∧ z < b ∧ z ⊔ p = b := by
  simp [complements]

private def mu (r : L → ℕ) (a b : L) : ℚ :=
  if a = b then 1 else -chains r a b (-1)

private def mass (r : L → ℕ) (a b : L) : ℚ :=
  (-1:ℚ)^(r b-r a) * mu r a b

private lemma mu_lt (r : L → ℕ) (h : a < b) : mu r a b = -chains r a b (-1) :=
  if_neg h.ne

private lemma sumZero (hr : geometric r) (h : a < b) :
    ∑ z ∈ interval a b, mu r a z = 0 := by
  have e : interval a b = insert a (insert b (inside a b)) := by
    ext x
    rw [inI,mem_insert,mem_insert,mid]
    constructor
    · rintro ⟨ha,hb⟩
      rcases ha.eq_or_lt with e|p
      · exact Or.inl e.symm
      exact Or.inr (hb.eq_or_lt.imp_right fun t => ⟨p,t⟩)
    · rintro (rfl|rfl|⟨u,v⟩)
      · exact ⟨le_rfl,h.le⟩
      · exact ⟨h.le,le_rfl⟩
      · exact ⟨u.le,v.le⟩
  have u : ∑ z ∈ inside a b, mu r a z = -∑ z ∈ inside a b, chains r a z (-1) := by
    rw [←sum_neg_distrib]
    exact sum_congr rfl fun z hz => mu_lt _ (mid.mp hz).1
  rw [e,sum_insert (by simp [mid,h.ne]),sum_insert (by simp [mid]),u,mu_lt r h,chainRec hr a b]
  simp [mu]

private def fiber (a p b : L) : Finset L := univ.filter fun z => a ≤ z ∧ z ⊔ p = b

/-- The Möbius sum over each fiber of joining with p vanishes. -/
private lemma weisner (hr : geometric r) (hp : a < p) (pb : p ≤ b) :
    ∑ z ∈ fiber a p b, mu r a z = 0 := by
  induction k : r b using Nat.strong_induction_on generalizing b with
  | h k ih =>
    have sub (z : L) (hz : z ∈ interval a b) : z ⊔ p ∈ interval p b :=
      inI.mpr ⟨le_sup_right,sup_le (inI.mp hz).2 pb⟩
    have sum : ∑ w ∈ interval p b, ∑ z ∈ fiber a p w, mu r a z = 0 := by
      rw [←sumZero hr (hp.trans_le pb),←sum_fiberwise_of_maps_to (g := fun z => z ⊔ p) sub]
      refine sum_congr rfl fun w hw => ?_
      have e : fiber a p w = (interval a b).filter fun z => z ⊔ p = w := by
        ext z
        simp only [fiber,mem_filter,mem_univ,true_and,inI]
        refine ⟨fun h => ⟨⟨h.1,?_⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
        exact (le_sup_left : z ≤ z ⊔ p).trans (h.2.symm ▸ (inI.mp hw).2)
      rw [e]
    rw [sum_eq_single b] at sum
    · exact sum
    · intro w hw ne
      have l := hr.1 (lt_of_le_of_ne (inI.mp hw).2 ne)
      exact ih (r w) (by omega) (inI.mp hw).1 rfl
    · exact fun h => (h (inI.mpr ⟨pb,le_rfl⟩)).elim

private lemma rankStep (hr : geometric r) (hp : atom a b p)
    {z : L} (hz : z ∈ complements a b p) : r b = r z + 1 := by
  obtain ⟨ha,hz,e⟩ := inC.mp hz
  have h : ¬ p ≤ z := fun ple => hz.ne ((sup_eq_left.mpr ple).symm.trans e)
  rw [←e,hr.2.2 _ _ _ ha hp.1 h]

private lemma has_comp (hr : geometric r) (hp : atom a b p) :
    (complements a b p).Nonempty := by
  let s := (interval a b).filter fun x => ¬p ≤ x
  have mem : a ∈ s := mem_filter.mpr ⟨inI.mpr ⟨le_rfl,hp.1.lt.le.trans hp.2⟩,hp.1.lt.not_ge⟩
  obtain ⟨z,hz,high⟩ := s.exists_max_image r ⟨a,mem⟩
  obtain ⟨hm,np⟩ := mem_filter.mp hz
  obtain ⟨az,zb⟩ := inI.mp hm
  refine ⟨z,inC.mpr ⟨az,lt_of_le_of_ne zb (fun e => np (e.symm ▸ hp.2)),?_⟩⟩
  by_contra bad
  have l : z ⊔ p < b := lt_of_le_of_ne (sup_le zb hp.2) bad
  obtain ⟨q,hq,nq⟩ := hr.2.1 _ _ _ (az.trans le_sup_left) l
  have r1 := hr.2.2 a z p az hp.1 np
  have r2 := hr.2.2 a z q az hq.1 (fun e => nq (e.trans le_sup_left))
  have np' : ¬ p ≤ z ⊔ q := by
    intro ple
    have t : z ⊔ p < z ⊔ q := lt_of_le_of_ne (sup_le le_sup_left ple)
      (fun e => nq (le_sup_right.trans e.ge))
    have := hr.1 t
    omega
  have u := high (z ⊔ q) (mem_filter.mpr ⟨inI.mpr
    ⟨az.trans le_sup_left,sup_le zb hq.2⟩,np'⟩)
  omega

private lemma massRec (hr : geometric r) (hp : atom a b p) :
    mass r a b = ∑ z ∈ complements a b p, mass r a z := by
  have eq : fiber a p b = insert b (complements a b p) := by
    ext z
    simp only [fiber,mem_filter,mem_univ,true_and,mem_insert,inC]
    constructor
    · rintro ⟨ha,he⟩
      by_cases ez : z=b
      · exact Or.inl ez
      exact Or.inr ⟨ha,lt_of_le_of_ne (le_sup_left.trans he.le) ez,he⟩
    · rintro (rfl|⟨h,_,e⟩)
      · exact ⟨hp.1.lt.le.trans hp.2,sup_eq_left.mpr hp.2⟩
      · exact ⟨h,e⟩
  have u := weisner hr hp.1.lt hp.2
  rw [eq,sum_insert (by simp [inC])] at u
  rw [mass,eq_neg_of_add_eq_zero_left u,mul_neg,mul_sum,←sum_neg_distrib]
  apply sum_congr rfl
  intro z hz
  have r1 := rankStep hr hp hz
  have r2 := hr.1.monotone (inC.mp hz).1
  rw [mass,show r b-r a=r z-r a+1 by omega,pow_succ]
  ring

private lemma mass_ge (hr : geometric r) (h : a ≤ b) : 1 ≤ mass r a b := by
  induction k : r b using Nat.strong_induction_on generalizing b with
  | h k ih =>
    rcases h.eq_or_lt with e|lt
    · subst b; simp [mass,mu]
    obtain ⟨p,hp,_⟩ := hr.2.1 a a b le_rfl lt
    rw [massRec hr hp]
    have bound : ∑ _z ∈ complements a b p, (1:ℚ) ≤ ∑ z ∈ complements a b p, mass r a z := by
      apply sum_le_sum
      intro z hz
      have v := hr.1 (inC.mp hz).2.1
      exact ih (r z) (by omega) (inC.mp hz).1 rfl
    apply le_trans _ bound
    simp only [sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast (show 1 ≤ (complements a b p).card from card_pos.mpr (has_comp hr hp))

private lemma mass_card (hr : geometric r) (hp : atom a b p) :
    ((complements a b p).card:ℚ) ≤ mass r a b := by
  rw [massRec hr hp]
  simpa using (sum_le_sum (s := complements a b p) (f := fun _ => (1:ℚ)) (g := mass r a)
    (fun z hz => mass_ge hr (inC.mp hz).1))

private lemma mass_one (hr : geometric r) (h : a ≤ b) (th : thin a b) : mass r a b = 1 := by
  induction k : r b using Nat.strong_induction_on generalizing b with
  | h k ih =>
    rcases h.eq_or_lt with e|lt
    · subst b; simp [mass,mu]
    obtain ⟨p,hp,_⟩ := hr.2.1 a a b le_rfl lt
    rw [massRec hr hp]
    apply (sum_congr (s₁ := complements a b p) (s₂ := complements a b p)
      (g := fun _ => (1:ℚ)) rfl ?_).trans
    · simp [th a b p le_rfl lt le_rfl hp]
    intro z hz
    obtain ⟨le,l,_⟩ := inC.mp hz
    have t := hr.1 l
    exact ih (r z) (by omega) le (fun x y q u v w =>
      th x y q u v (w.trans l.le)) rfl

/-- Reverse the order of the two intermediate flats. -/
private lemma nested (a b : L) (f : L → L → ℚ) :
    (∑ z ∈ inside a b, ∑ x ∈ inside a z, f x z) =
      ∑ x ∈ inside a b, ∑ z ∈ inside x b, f x z := by
  have left (z : L) (hz : z ∈ inside a b) :
      inside a z = (inside a b).filter (fun x => x < z) := by
    ext x
    rw [mem_filter,mid,mid]
    exact ⟨fun h => ⟨⟨h.1,h.2.trans (mid.mp hz).2⟩,h.2⟩, fun h => ⟨h.1.1,h.2⟩⟩
  have right (x : L) (hx : x ∈ inside a b) :
      inside x b = (inside a b).filter (fun z => x < z) := by
    ext z
    rw [mem_filter,mid,mid]
    exact ⟨fun h => ⟨⟨(mid.mp hx).1.trans h.1,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩
  calc
    _ = ∑ z ∈ inside a b, ∑ x ∈ inside a b, if x < z then f x z else 0 :=
      sum_congr rfl fun z hz => by rw [left z hz,sum_filter]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun x hx => by rw [right x hx,sum_filter]

/-- Expand at -1 and split a marked chain at its last marked flat. -/
private lemma transform (hr : geometric r) (a b : L) (t : ℚ) :
    chains r a b (-1-t) = chains r a b (-1) -
      t * ∑ z ∈ inside a b, chains r a z (-1-t) * chains r z b (-1) := by
  induction k : r b using Nat.strong_induction_on generalizing b with
  | h k ih =>
    have e : ∑ z ∈ inside a b, chains r a z (-1-t) =
        (∑ z ∈ inside a b, chains r a z (-1)) -
          t * ∑ z ∈ inside a b, ∑ x ∈ inside a z,
            chains r a x (-1-t) * chains r x z (-1) := by
      rw [mul_sum,←sum_sub_distrib]
      apply sum_congr rfl
      intro z hz
      have q := hr.1 (mid.mp hz).2
      exact ih (r z) (by omega) z rfl
    rw [nested a b (fun x z => chains r a x (-1-t) * chains r x z (-1))] at e
    have z : ∑ x ∈ inside a b, ∑ y ∈ inside x b, chains r a x (-1-t) * chains r x y (-1) =
        (∑ x ∈ inside a b, chains r a x (-1-t)) -
        ∑ x ∈ inside a b, chains r a x (-1-t) * chains r x b (-1) := by
      rw [←sum_sub_distrib]
      apply sum_congr rfl
      intro x _
      rw [chainRec hr x b (-1),←Finset.mul_sum]
      ring
    rw [z] at e
    rw [chainRec hr a b (-1-t),chainRec hr a b (-1)]
    linarith

private def dual (r : L → ℕ) (a b : L) (t : ℚ) :=
  (-1:ℚ)^(r b-r a-1) * chains r a b (-1-t)

private lemma mass_pos_sign (hr : geometric r) (h : a < b) :
    mass r a b = (-1:ℚ)^(r b-r a-1) * chains r a b (-1) := by
  have l := hr.1 h
  unfold mass
  rw [mu_lt r h,show r b-r a=(r b-r a-1)+1 by omega,pow_succ,Nat.add_sub_cancel]
  ring

private lemma dualRec (hr : geometric r) (h : a < b) (t : ℚ) :
    dual r a b t = mass r a b + t * ∑ z ∈ inside a b, dual r a z t * mass r z b := by
  rw [dual,transform hr, mass_pos_sign hr h,mul_sub,sub_eq_add_neg]
  congr 1
  rw [mul_left_comm,←mul_neg,Finset.mul_sum,←sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro z hz
  obtain ⟨ha,hb⟩ := mid.mp hz
  have u := hr.1 ha
  have v := hr.1 hb
  have e : r b-r a-1 = (r z-r a-1)+(r b-r z-1)+1 := by omega
  rw [dual,mass_pos_sign hr hb,e,pow_succ,pow_add]
  ring

private lemma gapRec (hr : geometric r) (h : a < b) (t : ℚ) :
    defect r a b t = mass r a b - 1 + t * ∑ z ∈ inside a b,
      (defect r a z t + dual r a z t * (mass r z b - 1)) := by
  have e : ∑ z ∈ inside a b, (defect r a z t + dual r a z t * (mass r z b - 1)) =
      (∑ z ∈ inside a b, dual r a z t * mass r z b) - ∑ z ∈ inside a b, chains r a z t := by
    rw [←sum_sub_distrib]
    apply sum_congr rfl
    intro z _
    change dual r a z t - chains r a z t + _ = _
    ring
  rw [e]
  change dual r a b t - chains r a b t = _
  rw [dualRec hr h,chainRec hr a b t]
  ring

private lemma positive (hr : geometric r) (h : a < b) {t : ℚ} (ht : 0 ≤ t) :
    1 ≤ chains r a b t ∧ chains r a b t ≤ dual r a b t := by
  induction k : r b using Nat.strong_induction_on generalizing b with
  | h k ih =>
    have prev {z : L} (hz : z ∈ inside a b) :
        1 ≤ chains r a z t ∧ chains r a z t ≤ dual r a z t := by
      have l := hr.1 (mid.mp hz).2
      exact ih (r z) (by omega) (mid.mp hz).1 rfl
    have s : 0 ≤ ∑ z ∈ inside a b, chains r a z t :=
      sum_nonneg fun _ h => zero_le_one.trans (prev h).1
    rw [dualRec hr h,chainRec hr a b t]
    refine ⟨le_add_of_nonneg_right (mul_nonneg ht s),add_le_add (mass_ge hr h.le)
      (mul_le_mul_of_nonneg_left (sum_le_sum fun z hz => ?_) ht)⟩
    obtain ⟨c,e⟩ := prev hz
    exact e.trans (le_mul_of_one_le_right (zero_le_one.trans (c.trans e))
      (mass_ge hr (mid.mp hz).2.le))

private lemma zero_of_thin (hr : geometric r) (h : a < b) (th : thin a b) (t : ℚ) :
    defect r a b t = 0 := by
  induction k : r b using Nat.strong_induction_on generalizing b with
  | h k ih =>
    rw [gapRec hr h,mass_one hr h.le th,sub_self]
    have e : ∑ z ∈ inside a b, (defect r a z t + dual r a z t * (mass r z b - 1)) = 0 := by
      apply sum_eq_zero
      intro z hz
      obtain ⟨l,u⟩ := mid.mp hz
      have p := hr.1 u
      have t₁ : thin a z := fun x y q h1 h2 h3 => th x y q h1 h2 (h3.trans u.le)
      have t₂ : thin z b := fun x y q h1 => th x y q (l.le.trans h1)
      rw [ih (r z) (by omega) l t₁ rfl,mass_one hr u.le t₂]
      ring
    rw [e,mul_zero,zero_add]

private lemma one_complement (hr : geometric r) (h : mass r a b = 1) (hp : atom a b p) :
    (complements a b p).card = 1 := by
  have t := mass_card hr hp
  rw [h] at t
  exact le_antisymm (by exact_mod_cast t) (card_pos.mpr (has_comp hr hp))

private lemma thin_of_zero (hr : geometric r) (h : a < b) {t : ℚ} (ht : 0 < t)
    (zero : defect r a b t = 0) : thin a b := by
  induction k : r b using Nat.strong_induction_on generalizing b with
  | h k ih =>
    let e := fun z => defect r a z t + dual r a z t * (mass r z b - 1)
    have bounds (z : L) (hz : z ∈ inside a b) :
        0 ≤ defect r a z t ∧ 0 < dual r a z t ∧ 0 ≤ mass r z b - 1 := by
      obtain ⟨l,u⟩ := mid.mp hz
      obtain ⟨f,g⟩ := positive hr l ht.le
      exact ⟨sub_nonneg.mpr g,zero_lt_one.trans_le (f.trans g),sub_nonneg.mpr (mass_ge hr u.le)⟩
    have good (z : L) (hz : z ∈ inside a b) : 0 ≤ e z := by
      obtain ⟨f,g,k⟩ := bounds z hz
      exact add_nonneg f (mul_nonneg g.le k)
    rw [gapRec hr h] at zero
    change mass r a b - 1 + t * ∑ z ∈ inside a b, e z = 0 at zero
    have f : mass r a b = 1 := by
      linarith [mass_ge hr h.le, mul_nonneg ht.le (sum_nonneg good)]
    have s : ∑ z ∈ inside a b, e z = 0 := by
      rw [f,sub_self,zero_add] at zero
      exact (mul_eq_zero.mp zero).resolve_left ht.ne'
    have recs (z : L) (hz : z ∈ inside a b) :
        defect r a z t = 0 ∧ mass r z b = 1 := by
      have q := (sum_eq_zero_iff_of_nonneg good).mp s z hz
      obtain ⟨lo,hi,j⟩ := bounds z hz
      unfold e at q
      have m := mul_nonneg hi.le j
      have w : dual r a z t * (mass r z b - 1) = 0 := by linarith
      exact ⟨by linarith,sub_eq_zero.mp ((mul_eq_zero.mp w).resolve_left hi.ne')⟩
    intro x y p ax xy yb hp
    rcases yb.eq_or_lt with rfl|lt
    · rcases ax.eq_or_lt with rfl|lt
      · exact one_complement hr f hp
      · exact one_complement hr (recs x (mid.mpr ⟨lt,xy⟩)).2 hp
    · have ay := ax.trans_lt xy
      have p' := hr.1 lt
      have th := ih (r y) (by omega) ay (recs y (mid.mpr ⟨ay,lt⟩)).1 rfl
      exact th x y p ax xy le_rfl hp

private lemma price (hr : geometric r) {s : L → L → L} (hs : selector s) (h : a < b) :
    0 ≤ cost s a b ∧ cost s a b ≤ mass r a b - 1 := by
  have t := hs a b h
  have u : (1:ℚ) ≤ (complements a b (s a b)).card := by
    exact_mod_cast (show 1 ≤ (complements a b (s a b)).card from card_pos.mpr (has_comp hr t))
  exact ⟨sub_nonneg.mpr u,sub_le_sub (mass_card hr t) le_rfl⟩

/-- In each maximal gap of a chain retain the chosen complement count.
On concatenating chains we retain every single charge and discard only
nonnegative cross terms. -/
private lemma estimate (hr : geometric r) (h : a < b) {s : L → L → L}
    (hs : selector s) {t : ℚ} (ht : 0 ≤ t) :
    0 ≤ charge s r a b t ∧ charge s r a b t ≤ defect r a b t := by
  induction k : r b using Nat.strong_induction_on generalizing b with
  | h k ih =>
    have prev (z : L) (hz : z ∈ inside a b) :
        0 ≤ charge s r a z t ∧ charge s r a z t ≤ defect r a z t := by
      have lt := hr.1 (mid.mp hz).2
      exact ih (r z) (by omega) (mid.mp hz).1 rfl
    obtain ⟨lo,hi⟩ := price hr hs h
    rw [chargeRec hr s a b t, gapRec hr h t]
    constructor
    · refine add_nonneg lo (mul_nonneg ht (sum_nonneg fun z hz => ?_))
      obtain ⟨l,u⟩ := mid.mp hz
      exact add_nonneg (prev z hz).1 (mul_nonneg
        (zero_le_one.trans (positive hr l ht).1) (price hr hs u).1)
    · apply add_le_add hi
      apply mul_le_mul_of_nonneg_left _ ht
      apply sum_le_sum
      intro z hz
      obtain ⟨l,u⟩ := mid.mp hz
      obtain ⟨p,q⟩ := positive hr l ht
      obtain ⟨i,j⟩ := price hr hs u
      exact add_le_add (prev z hz).2 (mul_le_mul q j i (zero_le_one.trans (p.trans q)))

private lemma bergman (hr : geometric r) (h : a < b) :
    symmetric (r b-r a-1) (chains r a b) ↔ thin a b := by
  rw [symmetry_iff]
  constructor
  · intro hs
    exact thin_of_zero hr h (by norm_num : (0:ℚ) < 1)
      (sub_eq_zero.mpr (hs 1 (by norm_num) (by norm_num)))
  · intro th t _ _
    exact sub_eq_zero.mp (zero_of_thin hr h th t)

end
end FanDefects

open FanDefects

theorem OMA.solution : type_of% @OMA.S_mo_498132.main := by
  refine ⟨general,?_⟩
  intro P _ _ r hr a b h
  exact ⟨bergman hr h,
    fun t ht => ⟨thin_of_zero hr h ht,fun th => zero_of_thin hr h th t⟩,
    fun _ hs _ ht => estimate hr h hs ht⟩
