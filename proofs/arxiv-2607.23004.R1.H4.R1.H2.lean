import OMAReductions.R_arxiv_2607_23004_R1_H4_R1

/-!
# Arithmetic-progression intersections on thirteen points

Zhanfu Yang (arXiv:2607.23004, Conjecture 1.3) asks whether Endre Szabó's
construction attains the maximum for every interval. This proof addresses
the thirteen-point small-member step of @ogawa-tdu's public OMA reduction.
The finite masks, AP-table test, stable-row rules and weighted-cover
soundness use @ebyrwa's public R1.H4.R2 (blob 6a7a752893984c7216d258a271220a5ba8ab047f).

Remove a member of size two or three. The remaining masks form a clique.
Reflection identifies the equivalent anchors. For triples take the earliest
occupied reflection class, which excludes all earlier triples. In each
region, stable rows cover every eligible vertex at least D times with total
weight strictly below 82D. A clique therefore has at most 81 remaining
vertices. The tables are finite witnesses checked by the Lean kernel.
-/

namespace YangThirteenHost

/-! The finite-mask and weighted bitplane lemmas are due to @ebyrwa, OMA reduction arXiv 2607.23004 R1.H4.R2 (blob 6a7a7528). -/
namespace YangFiniteCover
namespace FiniteInterval13.Pure
private theorem and_pow (v i : ℕ) :
    v &&& 2^i = if v.testBit i then 2^i else 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hij : i=j
  · subst j
    cases h : v.testBit i <;> simp [h,Nat.testBit_and,Nat.testBit_two_pow]
  · cases h : v.testBit i <;> simp [h,hij,Nat.testBit_and,Nat.testBit_two_pow]

private theorem and_high (v j i : ℕ) (hj : j < 2^i) :
    v &&& (j+2^i) = (v &&& j) + (if v.testBit i then 2^i else 0) := by
  rw [←Nat.or_two_pow_eq_add_of_lt hj,Nat.and_or_distrib_left,and_pow]
  cases h : v.testBit i <;> simp [Nat.or_two_pow_eq_add_of_lt (Nat.and_lt_two_pow v hj)]

theorem lookup_bit (lookup : ℕ → ℕ → ℕ → ℕ)
    (base : ∀ v t, lookup 0 v t = t % 2)
    (next : ∀ d v t, lookup (d+1) v t =
      let b := 2^d
      let lo := lookup d v t % 2^b
      if v.testBit d then lo ||| (lookup d v (t >>> b) <<< b) else lo ||| (lo <<< b))
    (d v t x : ℕ) (hx : x < 2^d) :
    (lookup d v t).testBit x = t.testBit (v &&& x) := by
  induction d generalizing t x with
  | zero =>
    have : x=0 := by simpa using hx
    subst x
    simp only [base, Nat.and_zero]
    exact Nat.testBit_mod_two_pow t 1 0
  | succ d ih =>
    by_cases hlt : x < 2^d
    · cases hb : v.testBit d <;>
        simp [next,hb,hlt,show ¬2^d≤x by omega,ih _ _ hlt]
    · obtain ⟨j,hj,rfl⟩ : ∃ j, j<2^d ∧ x=j+2^d := by
        refine ⟨x-2^d, ?_, by omega⟩
        rw [pow_succ] at hx
        omega
      have hnot : ¬j+2^d<2^d := by omega
      have hge : j+2^d≥2^d := by omega
      rw [and_high _ _ _ hj]
      cases hb : v.testBit d <;>
        simp [next,hb,hnot,hge,hj,ih _ _ hj, Nat.add_comm]

theorem hull_no_edge_with {w t s h x y : Nat} {up : Nat → Nat}
    (hu : ∀ s x, x < 2^w → ((up s).testBit x = true ↔ s &&& x = s))
    (hx : x < 2^w) (hy : y < 2^w)
    (test : (t &&& up s) &&& up h = t &&& up s)
    (sx : (up s).testBit x = true) (sy : (up s).testBit y = true)
    (miss : (up h).testBit x = false) : t.testBit (x &&& y) = false := by
  by_contra! bad
  have hz := Nat.and_lt_two_pow x hy
  have hs : (up s).testBit (x &&& y) = true := (hu _ _ hz).mpr (by
    rw [← Nat.and_assoc,(hu _ _ hx).mp sx,(hu _ _ hy).mp sy])
  have ht := congrArg (fun n : Nat => n.testBit (x &&& y)) test
  simp only [Nat.testBit_and,bad,hs,Bool.true_and] at ht
  have hab := (hu _ _ hz).mp ht
  have hcontain : h &&& x = h := by
    calc
      h &&& x = (h &&& (x &&& y)) &&& x := congrArg (· &&& x) hab.symm
      _ = h &&& (x &&& y) := by simp [Nat.and_left_comm,Nat.and_comm]
      _ = h := hab
  have := (hu _ _ hx).mpr hcontain
  simp_all

private theorem outside_bit (p q x : Nat) :
    (p ^^^ (p &&& q)).testBit x = true ↔ p.testBit x = true ∧ q.testBit x = false := by
  simp only [Nat.testBit_xor,Nat.testBit_and]
  cases p.testBit x <;> cases q.testBit x <;> decide

private theorem bitOr {m n i : Nat} : (m ||| n).testBit i = true ↔
    m.testBit i = true ∨ n.testBit i = true := by simp [Nat.testBit_or]


/-- The recipe records individual vertices and cones above possible intersections.
Each operation removes every possible neighbor of the vertices it contributes. -/
theorem recipeSound {w t : ℕ} (up edge member hull : ℕ → ℕ)
    (hupp : ∀ s x, x < 2^w → ((up s).testBit x = true ↔ s &&& x = s))
    (he : ∀ v y, y < 2^w → (edge v).testBit y = t.testBit (v &&& y))
    (run : List ℕ → ℕ → ℕ) (empty : ∀ p, run [] p = 0)
    (step : ∀ op ops p, run (op::ops) p =
      let u := member op
      if op%2=0 then
        if p.testBit u then
          2^u ||| run ops (p ^^^ (p &&& (2^u ||| edge u)))
        else run ops p
      else
        let lo := up u
        let hi := up (hull op)
        if (t &&& lo) &&& hi = t &&& lo then
          let q := p &&& lo
          (q ^^^ (q &&& hi)) ||| run ops (q &&& hi)
        else 0)
    (ops : List ℕ) (p : ℕ) (hp : ∀ x, p.testBit x = true → x < 2^w) :
    (∀ x, (run ops p).testBit x = true → p.testBit x = true) ∧
      ∀ x y, (run ops p).testBit x = true → (run ops p).testBit y = true →
        x ≠ y → t.testBit (x &&& y) = false := by
  let rowValid (pool m : Nat) : Prop :=
    (∀ x, m.testBit x = true → pool.testBit x = true) ∧
    ∀ x y, m.testBit x = true → m.testBit y = true → x ≠ y → t.testBit (x &&& y) = false
  change rowValid p (run ops p)
  induction ops generalizing p with
  | nil => simp [rowValid,empty]
  | cons op ops ih =>
    let u := member op
    by_cases even : op%2=0
    · by_cases hu : p.testBit u = true
      · let q := p ^^^ (p &&& (2^u ||| edge u))
        have incl {x : Nat} (hx : q.testBit x = true) := (outside_bit _ _ _ |>.mp hx).1
        have nonedge {x : Nat} (hx : q.testBit x = true) : t.testBit (u &&& x) = false := by
          have hn := (outside_bit _ _ _ |>.mp hx).2
          rw [←he _ _ (hp x (incl hx))]
          exact (Bool.or_eq_false_iff.mp (by simpa only [Nat.testBit_or] using hn)).2
        have tail := ih q (fun x hx => hp x (incl hx))
        simp only [step,if_pos even,show member op=u from rfl,hu,if_true]
        change rowValid p (2^u ||| run ops q)
        constructor
        · intro x hx
          simp only [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at hx
          rcases hx with rfl | hx
          · exact hu
          · exact incl (tail.1 _ hx)
        · intro x y hx hy hne
          simp only [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at hx hy
          rcases hx with rfl | hx <;> rcases hy with rfl | hy
          · exact (hne rfl).elim
          · exact nonedge (tail.1 _ hy)
          · simpa [Nat.and_comm] using nonedge (tail.1 _ hx)
          · exact tail.2 _ _ hx hy hne
      · simpa [step,even,show member op=u from rfl,hu] using ih p hp
    · let low := up u
      let high := up (hull op)
      let q := p &&& low
      by_cases test : (t &&& low) &&& high = t &&& low
      · have inside {x : Nat} (hx : (q &&& high).testBit x = true) :
            p.testBit x = true ∧ low.testBit x = true := by
          have ht : (p.testBit x = true ∧ low.testBit x = true) ∧ high.testBit x = true := by
            simpa only [q,Nat.testBit_and,Bool.and_eq_true] using hx
          exact ht.1
        have chosen {x : Nat} (hx : ((q ^^^ (q &&& high))).testBit x = true) :
            (p.testBit x = true ∧ low.testBit x = true) ∧ high.testBit x = false := by
          simpa only [q,Nat.testBit_and,Bool.and_eq_true] using (outside_bit _ _ _).mp hx
        have tail := ih (q &&& high) (fun x hx => hp _ (inside hx).1)
        simp only [step,if_neg even,show member op=u from rfl,show up u=low from rfl,
          show up (hull op)=high from rfl,if_pos test]
        change rowValid p ((q ^^^ (q &&& high)) ||| run ops (q &&& high))
        constructor
        · intro x hx
          rcases bitOr.mp hx with hx | hx
          · exact (chosen hx).1.1
          · exact (inside (tail.1 _ hx)).1
        · intro x y hx hy hne
          have both {z : Nat} (hz : ((q ^^^ (q &&& high)) ||| run ops (q &&& high)).testBit z = true) :
              p.testBit z = true ∧ low.testBit z = true := by
            rcases bitOr.mp hz with hz | hz
            · exact (chosen hz).1
            · exact inside (tail.1 _ hz)
          have sx := both hx
          have sy := both hy
          rcases bitOr.mp hx with bx | tx
          · exact hull_no_edge_with hupp (hp _ sx.1) (hp _ sy.1) test sx.2 sy.2 (chosen bx).2
          rcases bitOr.mp hy with by' | ty
          · simpa [Nat.and_comm] using hull_no_edge_with hupp (hp _ sy.1) (hp _ sx.1) test sy.2 sx.2 (chosen by').2
          · exact tail.2 _ _ tx ty hne
      · simp only [step,if_neg even,show member op=u from rfl,show up u=low from rfl,
          show up (hull op)=high from rfl,if_neg test]
        simp [rowValid]


end FiniteInterval13.Pure

namespace FiniteInterval13.Pure
open Finset OMA.S_arxiv_2607_23004

private theorem setMaskBit (s : Finset ℕ) (i : ℕ) :
    (equivBitIndices.symm s).testBit i = true ↔ i ∈ s := by
  rw [← Nat.mem_bitIndices, ← List.mem_toFinset]
  exact Iff.of_eq (congrArg (i ∈ ·) (equivBitIndices.apply_symm_apply s))

private theorem setMaskInter (s t : Finset ℕ) :
    equivBitIndices.symm (s ∩ t) = equivBitIndices.symm s &&& equivBitIndices.symm t := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  simp only [Nat.testBit_and,Bool.and_eq_true,setMaskBit,mem_inter]

private theorem setMaskSmall {s : Finset ℕ} {n : ℕ} (hs : s ⊆ Icc 1 n) :
    equivBitIndices.symm s < 2^(n+1) := by
  change (∑ x ∈ s, 2^x) < _
  have h : s ⊆ range (n+1) := fun i hi => mem_range.mpr (by have := (mem_Icc.mp (hs hi)).2; omega)
  have sum := sum_le_sum_of_subset_of_nonneg (f := fun x : ℕ => (2:ℕ)^x) h (by simp)
  have geom : ∀ k : ℕ, (∑ x ∈ range k, 2^x)+1=2^k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ,pow_succ]; omega
  have := geom (n+1)
  omega

/-- Checking the possible starting terms, differences, and lengths covers every progression. -/
theorem liftAP {n t : ℕ} (hn : 1 ≤ n)
    (check : ∀ a d k : Fin (n+1), 0<a.val ∧ 0<d.val ∧ 0<k.val ∧
      a.val+(k.val-1)*d.val ≤ n →
      t.testBit (equivBitIndices.symm ((range k.val).image (fun i => a.val+i*d.val)) / 2) = true)
    {S : Finset ℕ} (hs : S ⊆ Icc 1 n) (ap : IsAP S) :
    t.testBit (equivBitIndices.symm S/2) = true := by
  obtain ⟨a,d,k,hk,hd,rfl⟩ := ap
  have first : 1≤a ∧ a≤n := mem_Icc.mp (hs (mem_image.mpr ⟨0,mem_range.mpr hk,by simp⟩))
  have last := (mem_Icc.mp (hs (mem_image.mpr ⟨k-1,mem_range.mpr (by omega),rfl⟩))).2
  by_cases hk1 : k=1
  · subst k
    have tested := check ⟨a,by omega⟩ ⟨1,by omega⟩ ⟨1,by omega⟩
    simpa using tested ⟨first.1,Nat.zero_lt_one,Nat.zero_lt_one,by simpa using first.2⟩
  · have hd' : d ≤ (k-1)*d := Nat.le_mul_of_pos_left d (by omega)
    have hk' : k-1 ≤ (k-1)*d := Nat.le_mul_of_pos_right _ hd
    exact check ⟨a,by omega⟩ ⟨d,by omega⟩ ⟨k,by omega⟩ ⟨first.1,hd,hk,last⟩

/-- Encode members of an interval family as binary words and apply the clique bound. -/
theorem liftBound {n m k t pool : ℕ}
    (hAP : ∀ S : Finset ℕ, S ⊆ Icc 1 n → IsAP S → t.testBit (equivBitIndices.symm S/2) = true)
    (contains : (List.range (2^n)).all (fun x =>
      !(decide (m ≤ (2*x).bitIndices.length)) || pool.testBit x) = true)
    (bounded : ∀ V : Finset ℕ, (∀ x ∈ V, x<2^n ∧ pool.testBit x = true) →
      (∀ x ∈ V, ∀ y ∈ V, x ≠ y → t.testBit (x &&& y) = true) → V.card ≤ k)
    (F : Finset (Finset ℕ)) (hf : IsArithInterFamily n F) (hsizes : ∀ S ∈ F, m ≤ S.card) :
    F.card ≤ k := by
  classical
  let code := fun s : Finset ℕ => equivBitIndices.symm s / 2
  have sub {s} (hs : s ∈ F) : s ⊆ Icc 1 n := mem_powerset.mp (hf.1 hs)
  have small {s} (hs : s ∈ F) : code s < 2^n := by
    have h := setMaskSmall (sub hs)
    rw [pow_succ] at h
    dsimp [code]
    omega
  have twice {s} (hs : s ∈ F) : 2*code s = equivBitIndices.symm s := by
    have z : (equivBitIndices.symm s).testBit 0 = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      have := (mem_Icc.mp (sub hs ((setMaskBit _ _).mp h))).1
      omega
    have hm : equivBitIndices.symm s%2=0 := by simpa [Nat.testBit_zero,Bool.decide_eq_false] using z
    dsimp [code]
    omega
  have result := bounded (F.image code) (by
    intro x hx
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
    have card : (equivBitIndices.symm s).bitIndices.length = s.card := by
      calc
        _ = (equivBitIndices.symm s).bitIndices.toFinset.card :=
          (List.toFinset_card_of_nodup Nat.bitIndices_nodup).symm
        _ = s.card := congrArg Finset.card (equivBitIndices.apply_symm_apply s)
    have check := List.all_eq_true.mp contains (code s) (List.mem_range.mpr (small hs))
    rw [twice hs,card] at check
    exact ⟨small hs,by simpa [hsizes s hs] using check⟩) (by
    intro x hx y hy hxy
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
    have intersect := hAP (s∩u) (inter_subset_left.trans (sub hs))
      (hf.2 s hs u hu (fun h => hxy (congrArg code h)))
    have hmul : 2*(code s &&& code u) = equivBitIndices.symm (s∩u) := by
      rw [setMaskInter, ←twice hs, ←twice hu]
      simpa [Nat.shiftLeft_eq,Nat.mul_comm] using
        (Nat.shiftLeft_and_distrib (a:=code s) (b:=code u) (i:=1))
    rwa [←hmul,Nat.mul_div_cancel_left _ (by decide)] at intersect)
  rwa [card_image_of_injOn (by
    intro a ha b hb eq
    apply equivBitIndices.symm.injective
    rw [←twice ha,←twice hb,eq])] at result

end FiniteInterval13.Pure

namespace FamilyFolded

/-- A weighted list of masks bounds a family that meets each mask at most once. -/
theorem weightedMaskBound (V : Finset ℕ) (rows : List (ℕ × ℕ)) (d k : ℕ)
    (hrow : ∀ r ∈ rows, (V.filter (fun v => r.2.testBit v)).card ≤ 1)
    (hcover : ∀ v ∈ V, d ≤ (rows.map (fun r => if r.2.testBit v then r.1 else 0)).sum)
    (hd : 0 < d) (htotal : (rows.map Prod.fst).sum < (k+1)*d) : V.card ≤ k := by
  classical
  have count (rs : List (ℕ × ℕ))
      (hs : ∀ r ∈ rs, (V.filter (fun v => r.2.testBit v)).card ≤ 1) :
      (∑ v ∈ V, (rs.map (fun r => if r.2.testBit v then r.1 else 0)).sum)
        ≤ (rs.map Prod.fst).sum := by
    induction rs with
    | nil => simp
    | cons r rs ih =>
      have once : (∑ v ∈ V, if r.2.testBit v then r.1 else 0) ≤ r.1 := by
        rw [← Finset.sum_filter]
        simpa using Nat.mul_le_mul_right r.1 (hs r (by simp))
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
      exact Nat.add_le_add once (ih (fun s h => hs s (List.mem_cons_of_mem _ h)))
  have lower : V.card*d ≤ (rows.map Prod.fst).sum := by
    calc
      _ = ∑ _v ∈ V, d := by simp
      _ ≤ _ := (Finset.sum_le_sum hcover).trans (count rows hrow)
  by_contra! h
  have upper := Nat.mul_le_mul_right d (show k+1 ≤ V.card by omega)
  omega

end FamilyFolded

namespace FamilyFolded

/-- The bitplane threshold test certifies the total covering weight at every pool vertex. -/
theorem weightedPlanesCover (rows : List (ℕ × ℕ)) (pool d : ℕ) :
    let carry (xs : List ℕ) (c : ℕ) := List.rec (motive := fun _ => ℕ → List ℕ)
      (fun z => if z = 0 then [] else [z])
      (fun x tail go z => if z = 0 then x :: tail else (x ^^^ z) :: go (x &&& z)) xs c
    let add (fuel m w : ℕ) (xs : List ℕ) := Nat.rec (motive := fun _ => ℕ → List ℕ → List ℕ)
      (fun _ ys => ys) (fun _ go weight ys => if weight = 0 then ys else
        let b := if weight % 2 = 1 then carry ys m else ys
        b.headD 0 :: go (weight / 2) b.tail) fuel w xs
    let planes (rs : List (ℕ × ℕ)) := rs.foldr (fun r ys => add r.1 r.2 r.1 ys) []
    let threshold (xs : List ℕ) (b state : ℕ) := xs.foldr
      (fun x go t s => go (t/2) (if t%2=1 then x &&& s else x ||| s))
      (fun t s => if t=0 then s else 0) b state
    threshold (planes rows) d pool &&& pool = pool →
      ∀ v, pool.testBit v = true →
        d ≤ (rows.map (fun r => if r.2.testBit v then r.1 else 0)).sum := by
  intro carry add planes threshold h v hv
  let value (xs : List ℕ) (j : ℕ) :=
    xs.foldr (fun x n => (x.testBit j).toNat + 2*n) 0
  have carryVal (xs : List ℕ) (c j : ℕ) :
      value (carry xs c) j = value xs j + (c.testBit j).toNat := by
    induction xs generalizing c with
    | nil => by_cases hz : c=0 <;> simp [carry,value,hz]
    | cons x tail ih =>
      by_cases hz : c=0
      · simp [carry,value,hz]
      · change value (if c=0 then x::tail else (x ^^^ c)::carry tail (x &&& c)) j = _
        rw [if_neg hz]
        change ((x ^^^ c).testBit j).toNat + 2*value (carry tail (x &&& c)) j =
          (x.testBit j).toNat + 2*value tail j + (c.testBit j).toNat
        rw [ih,Nat.testBit_xor,Nat.testBit_and]
        cases x.testBit j <;> cases c.testBit j <;> simp <;> omega
  have headVal (xs : List ℕ) (j : ℕ) :
      value xs j = ((xs.headD 0).testBit j).toNat + 2*value xs.tail j := by
    cases xs <;> simp [value]
  have addVal (fuel m w : ℕ) (xs : List ℕ) (j : ℕ) (hw : w < 2^fuel) :
      value (add fuel m w xs) j = value xs j + w*(m.testBit j).toNat := by
    induction fuel generalizing w xs with
    | zero =>
      have hz : w=0 := by simpa using hw
      simp [add,hz]
    | succ fuel ih =>
      by_cases hz : w=0
      · subst w
        change value xs j = value xs j + 0 * (m.testBit j).toNat
        simp
      have half : w/2 < 2^fuel := by rw [pow_succ] at hw; omega
      let b := if w%2=1 then carry xs m else xs
      change value (if w=0 then xs else b.headD 0 :: add fuel m (w/2) b.tail) j = _
      rw [if_neg hz]
      change ((b.headD 0).testBit j).toNat + 2*value (add fuel m (w/2) b.tail) j = _
      rw [ih _ _ half]
      have hb : value b j = value xs j + (w%2)*(m.testBit j).toNat := by
        change value (if w%2=1 then carry xs m else xs) j = _
        by_cases hodd : w%2=1
        · rw [if_pos hodd,hodd,Nat.one_mul]
          exact carryVal _ _ _
        · have he : w%2=0 := by omega
          rw [if_neg hodd,he,Nat.zero_mul,Nat.add_zero]
      have hb' := headVal b j
      cases hm : m.testBit j <;> simp [hm] at hb hb' ⊢ <;> omega
  have planesVal (rs : List (ℕ × ℕ)) :
      value (planes rs) v = (rs.map (fun r => if r.2.testBit v then r.1 else 0)).sum := by
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      change value (add r.1 r.2 r.1 (planes rs)) v = _
      rw [addVal _ _ _ _ _ (show r.1 < 2^r.1 from Nat.lt_two_pow_self),ih]
      cases hr : r.2.testBit v <;> simp [hr,Nat.add_comm]
  have compare (xs : List ℕ) (b state : ℕ) :
      (threshold xs b state).testBit v = true ↔
        b < value xs v ∨ (b = value xs v ∧ state.testBit v = true) := by
    induction xs generalizing b state with
    | nil => by_cases hz : b=0 <;> simp [threshold,value,hz]
    | cons x xs ih =>
      change (threshold xs (b/2) (if b%2=1 then x &&& state else x ||| state)).testBit v = true ↔
        b < (x.testBit v).toNat + 2*value xs v ∨
        (b = (x.testBit v).toNat + 2*value xs v ∧ state.testBit v = true)
      rw [ih]
      by_cases hd : b%2=1 <;> cases hx : x.testBit v <;> cases hs : state.testBit v <;>
        simp [hd,Nat.testBit_and,Nat.testBit_or,hx,hs] <;> omega
  have hb := congrArg (fun z : ℕ => z.testBit v) h
  have hc : (threshold (planes rows) d pool).testBit v = true := by
    simpa [Nat.testBit_and,hv] using hb
  rw [compare,planesVal] at hc
  omega

end FamilyFolded
namespace FiniteInterval13.Pure
open Finset OMA.S_arxiv_2607_23004

def code (s : Finset ℕ) : ℕ := equivBitIndices.symm s / 2

theorem code_bound {s : Finset ℕ} (hs : s ⊆ Icc 1 13) : code s < 8192 := by
  have small := setMaskSmall hs
  change equivBitIndices.symm s < 16384 at small
  unfold code
  omega

theorem twice_code {s : Finset ℕ} (hs : s ⊆ Icc 1 13) : 2*code s = equivBitIndices.symm s := by
  have z : (equivBitIndices.symm s).testBit 0 = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have := (mem_Icc.mp (hs ((setMaskBit _ _).mp h))).1
    omega
  have hm : equivBitIndices.symm s%2=0 := by simpa [Nat.testBit_zero,Bool.decide_eq_false] using z
  unfold code
  omega

theorem code_injective {a b : Finset ℕ} (ha : a ⊆ Icc 1 13) (hb : b ⊆ Icc 1 13)
    (eq : code a = code b) : a=b := by
  apply equivBitIndices.symm.injective
  rw [←twice_code ha,←twice_code hb,eq]

theorem code_inter {a b : Finset ℕ} (ha : a ⊆ Icc 1 13) (hb : b ⊆ Icc 1 13) :
    code (a∩b) = code a &&& code b := by
  have hmul : 2*(code a &&& code b) = equivBitIndices.symm (a∩b) := by
    rw [setMaskInter,←twice_code ha,←twice_code hb]
    simpa [Nat.shiftLeft_eq,Nat.mul_comm] using
      (Nat.shiftLeft_and_distrib (a:=code a) (b:=code b) (i:=1))
  rw [←twice_code (inter_subset_left.trans ha)] at hmul
  omega

theorem card_code {a : Finset ℕ} (ha : a ⊆ Icc 1 13) :
    (2*code a).bitIndices.length = a.card := by
  rw [twice_code ha]
  calc
    _ = (equivBitIndices.symm a).bitIndices.toFinset.card :=
      (List.toFinset_card_of_nodup Nat.bitIndices_nodup).symm
    _ = a.card := congrArg Finset.card (equivBitIndices.apply_symm_apply a)

end FiniteInterval13.Pure
end YangFiniteCover

/-! Weighted finite clique certificates using the mask recipes and bitplanes of @ebyrwa's public Yang reduction. -/
namespace YangWeight
open Finset YangFiniteCover YangFiniteCover.FiniteInterval13.Pure

set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
def lookup : ℕ → ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ → ℕ)
  (fun _ t => t%2) (fun d f v t =>
    let b:=2^d
    let lo:=f v t % 2^b
    if v.testBit d then lo ||| (f v (t >>> b) <<< b) else lo ||| (lo <<< b))
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
def up (v : ℕ) := lookup 13 v (2^v)
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
def edge (t v : ℕ) := lookup 13 v t
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
def member (op : ℕ) := op/2%8192
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
def hull (op : ℕ) := op/16384
end YangWeight

namespace YangTileArithmetic
open YangWeight YangFiniteCover.FiniteInterval13.Pure

set_option maxHeartbeats 0 in
theorem or_add {a b : Nat} (h : a &&& b = 0) : a ||| b = a+b := by
  let w:=a+b+1
  let x:=BitVec.ofNat w a
  let y:=BitVec.ofNat w b
  have a' : a<2^w := lt_trans (show _ < w by dsimp [w];omega) (show w < 2^w from Nat.lt_two_pow_self)
  have b' : b<2^w := lt_trans (show _ < w by dsimp [w];omega) (show w < 2^w from Nat.lt_two_pow_self)
  have xx : x.toNat=a := by simpa [x,BitVec.toNat_ofNat] using Nat.mod_eq_of_lt a'
  have yy : y.toNat=b := by simpa [y,BitVec.toNat_ofNat] using Nat.mod_eq_of_lt b'
  have dis : x &&& y=0#w := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_and,xx,yy,h]
  have z:=congrArg BitVec.toNat (BitVec.add_eq_or_of_and_eq_zero x y dis)
  rw [BitVec.toNat_add_of_and_eq_zero dis,BitVec.toNat_or,xx,yy] at z
  exact z.symm

set_option maxHeartbeats 0 in
theorem and_pow (x i : Nat) : x &&& 2^i = if x.testBit i then 2^i else 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases eq : i=j
  · subst j; cases h:x.testBit i <;> simp [h,Nat.testBit_and]
  · cases h:x.testBit i <;> simp [eq,Nat.testBit_and]

set_option maxHeartbeats 0 in
theorem low_bit (i x : Nat) (hx : x<8192) : (lookup 13 (2^i) 1).testBit x = !x.testBit i := by
  rw [lookup_bit lookup (by intros; rfl) (by intros; rfl) 13 _ _ _ hx,Nat.and_comm,and_pow]
  cases h:x.testBit i
  · simp
  · have nz : (2:ℕ)^i ≠ 0 := Nat.ne_of_gt (Nat.two_pow_pos i)
    have bit : (1:ℕ).testBit (2^i)=false := by
      change (2^0:ℕ).testBit (2^i)=false
      rw [Nat.testBit_two_pow]
      simp [nz,Ne.symm nz]
    simpa using bit

set_option maxHeartbeats 0 in
private theorem consts : ∀ i : Fin 13,
    (8191-2^i.val) ||| 2^i.val = 8191 ∧ (8191-2^i.val) &&& 2^i.val = 0 := by decide

set_option maxHeartbeats 0 in
theorem tile (i x : ℕ) (hi : i<13) (hx : x<8192) :
    if (lookup 13 (2^i) 1).testBit x then
      x &&& (8191-2^i)=x ∧ (x<2^i ∨ (lookup 13 (2^i) 1).testBit (x-2^i)=false)
    else 2^i≤x ∧ (lookup 13 (2^i) 1).testBit (x-2^i)=true ∧ x &&& (8191-2^i)=x-2^i := by
  obtain ⟨cover,dis⟩:=consts ⟨i,hi⟩
  change (8191-2^i) ||| 2^i = 8191 at cover
  change (8191-2^i) &&& 2^i = 0 at dis
  have a : (x &&& (8191-2^i)) &&& (x &&& 2^i) = 0 := by
    calc
      _ = (x &&& x) &&& ((8191-2^i) &&& 2^i) := by ac_rfl
      _ = 0 := by rw [dis,Nat.and_zero]
  have eq:=congrArg (fun z : ℕ => x &&& z) cover
  change x &&& ((8191-2^i) ||| 2^i) = x &&& 8191 at eq
  have right : x &&& (2^13-1)=x := by rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt hx]
  change x &&& 8191 = x at right
  rw [Nat.and_or_distrib_left,or_add a,and_pow,right] at eq
  have sub : x-2^i<8192 := (Nat.sub_le ..).trans_lt hx
  simp only [low_bit i x hx,low_bit i _ sub]
  cases h:x.testBit i with
  | false =>
    simp only [h,Bool.false_eq_true,if_false,Nat.add_zero] at eq
    simp only [Bool.not_false,if_true,eq,true_and]
    by_cases lo : x<2^i
    · exact Or.inl lo
    · right
      have e:=Nat.testBit_two_pow_add_eq (x-2^i) i
      rw [show 2^i+(x-2^i)=x by omega,h] at e
      exact e.symm
  | true =>
    simp only [h,if_true] at eq
    have le : 2^i≤x := by omega
    have e:=Nat.testBit_two_pow_add_eq (x-2^i) i
    rw [show 2^i+(x-2^i)=x by omega,h] at e
    simp only [Bool.not_true,Bool.false_eq_true,if_false]
    exact ⟨le,e.symm,by omega⟩

end YangTileArithmetic

namespace YangBitCover
open YangWeight YangFiniteCover.FiniteInterval13.Pure

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def keep (i : ℕ) := 8191-2^i
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def lowPlane (i : ℕ) := lookup 13 (2^i) 1
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def copyLow (t i : ℕ) : ℕ :=
  let lo:= t &&& lowPlane i
  lo ||| (lo <<< (2^i))

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem tileFacts : ∀ i : Fin 13, ∀ x : Fin 8192,
    if (lowPlane i).testBit x then
      x.val &&& keep i=x.val ∧ (x.val<2^i.val ∨ (lowPlane i).testBit (x.val-2^i.val)=false)
    else 2^i.val≤x.val ∧ (lowPlane i).testBit (x.val-2^i.val)=true ∧
      x.val &&& keep i=x.val-2^i.val := fun i x => YangTileArithmetic.tile i x i.isLt x.isLt

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem copy_bit (t i x : ℕ) (hi : i<13) (hx : x<8192) :
    (copyLow t i).testBit x = t.testBit (x &&& keep i) := by
  have fact:=tileFacts ⟨i,hi⟩ ⟨x,hx⟩
  change (if (lowPlane i).testBit x then _ else _) at fact
  cases h : (lowPlane i).testBit x with
  | true =>
    simp only [h,if_true] at fact
    obtain ⟨eq,lo|blank⟩:=fact
    · simp [copyLow,Nat.testBit_shiftLeft,h,eq,Nat.not_le_of_lt lo]
    · simp [copyLow,Nat.testBit_shiftLeft,h,eq,blank]
  | false =>
    simp only [h,Bool.false_eq_true,if_false] at fact
    obtain ⟨le,valid,eq⟩:=fact
    simp [copyLow,Nat.testBit_shiftLeft,h,eq,le,valid]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def stage (t v : ℕ) : ℕ → ℕ
  | 0 => t
  | i+1 => let prev:=stage t v i; if v.testBit i then prev else copyLow prev i

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def partialMask (v : ℕ) : ℕ → ℕ
  | 0 => 8191
  | i+1 => let prev:=partialMask v i; if v.testBit i then prev else keep i &&& prev

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem stage_bit (t v i x : ℕ) (hi : i≤13) (hx : x<8192) :
    (stage t v i).testBit x = t.testBit (x &&& partialMask v i) := by
  induction i generalizing x with
  | zero =>
    have b : x &&& (2^13-1) = x := by rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt hx]
    simpa only [stage,partialMask,show (8191:ℕ)=2^13-1 from rfl,b]
  | succ i ih =>
    by_cases h : v.testBit i=true
    · simp only [stage,partialMask,h,if_true]
      exact ih _ (by omega) hx
    · simp only [stage,partialMask,if_neg h]
      rw [copy_bit _ _ _ (by omega) hx, ih _ (by omega) (lt_of_le_of_lt Nat.and_le_left hx),Nat.and_assoc]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem planeBits : ∀ i j : Fin 13, (keep i).testBit j = decide (j.val≠i.val) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem partial_bit (v i j : ℕ) (hi : i≤13) (hj : j<13) :
    (partialMask v i).testBit j = if j < i then v.testBit j else true := by
  induction i with
  | zero =>
    change (2^13-1 : ℕ).testBit j = _
    rw [Nat.testBit_two_pow_sub_one]
    simp [hj]
  | succ i ih =>
    have old := ih (by omega)
    have kb := planeBits ⟨i,by omega⟩ ⟨j,hj⟩
    change (keep i).testBit j=decide (j≠i) at kb
    by_cases e : j=i
    · subst j
      cases h : v.testBit i <;> simp [partialMask,h,kb,old]
    · have le : j < i+1 ↔ j < i := by omega
      cases h : v.testBit i <;> simp [partialMask,h,kb,old,le,e]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem partial_le (v i : ℕ) : partialMask v i≤8191 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    cases h : v.testBit i
    · simpa [partialMask,h] using (show keep i &&& partialMask v i ≤ 8191 from Nat.and_le_right.trans ih)
    · simpa [partialMask,h] using ih

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem endMask (v : Fin 8192) : partialMask v 13=v.val := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j<13
  · simpa [hj] using partial_bit v 13 j (by decide) hj
  · have d : (8192:ℕ)≤2^j := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 13≤j by omega)
    have lo : partialMask v 13<8192 := lt_of_le_of_lt (partial_le _ _) (by decide)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le lo d),Nat.testBit_lt_two_pow (lt_of_lt_of_le v.isLt d)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def lookupFast (v t : ℕ) := if v<8192 then stage t v 13 else lookup 13 v t

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem lookupFast_bit (v t x : ℕ) (hx : x<8192) :
    (lookupFast v t).testBit x=t.testBit (v &&& x) := by
  by_cases h : v<8192
  · rw [lookupFast,if_pos h,stage_bit _ _ _ _ (by decide) hx,endMask ⟨v,h⟩,Nat.and_comm]
  · rw [lookupFast,if_neg h]
    exact lookup_bit lookup (by intros; rfl) (by intros; rfl) 13 v t x hx

end YangBitCover

namespace YangPairKernel
open Finset YangFiniteCover YangFiniteCover.FiniteInterval13.Pure YangBitCover

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
def tab : ℕ := 0xd101000100000001000000000000000100000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000310001000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000301000000000000000100000000000000000000000000000000000000000000000000000000000300010000000000000000000000000000001100000000000000030000000100010117d1010001000000010000000000000001000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000501000000010000000000000000000000000000000100000000000000000000000000000000000000000000000000000011000000010000000000000000000000000000010100000000000000050000000100010117d101000100000001000000000000000100000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000031000100000000000000010000000000000000000000000005000100000000000000110000000300010117d1010001000000010000000000000001000000000000000000000000000000010000000000000000000005010000000100000000000003010000000500010117d101000100000001000000000000000100000000003100010000001100030117d1010001000000010000050100050117d101000100310317d1010517d137d7fe
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
def minTwo : ℕ := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffefffffffefffefee8
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
def full : ℕ := 2^8192-1
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
def pool (a : ℕ) := (minTwo &&& lookupFast a tab) &&& (full ^^^ 2^a)

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
def closure (u : ℕ) : ℕ :=
  let pts:=u.bitIndices
  let a:=pts.headD 0
  let b:=pts.getLastD 0
  let d:=pts.foldl (fun g j => Nat.gcd g (j-a)) 0
  if d=0 then u else (List.range ((b-a)/d+1)).foldl (fun m j => m ||| (1 <<< (a+j*d))) 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
def op (k : ℕ) := if k<8192 then 2*k else
  let u:=k-8192
  1+2*u+16384*closure u

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
def unpack : ℕ → ℕ → List ℕ
  | 0,_ => []
  | n+1,x => if x=0 then [] else op (x%16384) :: unpack n (x >>> 14)

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
def upF (v : ℕ) := lookupFast v (2^v)
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
def edgeF (v : ℕ) := lookupFast v tab
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
def piece (o : ℕ) (next : ℕ → ℕ) (p : ℕ) :=
  let u := YangWeight.member o
  if o%2=0 then
    if p.testBit u then 2^u ||| next (p ^^^ (p &&& (2^u ||| edgeF u))) else next p
  else
    let lo:=upF u
    let hi:=upF (YangWeight.hull o)
    if (tab &&& lo) &&& hi = tab &&& lo then
      let q:=p &&& lo
      (q ^^^ (q &&& hi)) ||| next (q &&& hi)
    else 0
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
def run (os : List ℕ) : ℕ → ℕ := os.foldr piece (fun _ => 0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
def rows (a : ℕ) (src : List ℕ) : List (ℕ × ℕ) :=
  src.map (fun w => (w%16777216,run (unpack 200 (w >>> 24)) (pool a)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
def covers (rs : List (ℕ × ℕ)) (p d : ℕ) : Bool :=
  let carry (xs : List ℕ) (c : ℕ) := List.rec (motive := fun _ => ℕ → List ℕ)
    (fun z => if z=0 then [] else [z])
    (fun x tail go z => if z=0 then x::tail else (x ^^^ z)::go (x &&& z)) xs c
  let add (fuel m w : ℕ) (xs : List ℕ) := Nat.rec (motive := fun _ => ℕ → List ℕ → List ℕ)
    (fun _ ys => ys) (fun _ go weight ys => if weight=0 then ys else
      let b:=if weight%2=1 then carry ys m else ys
      b.headD 0 :: go (weight/2) b.tail) fuel w xs
  let planes := rs.foldr (fun r ys => add r.1 r.2 r.1 ys) []
  let threshold (xs : List ℕ) (b state : ℕ) := xs.foldr
    (fun x go t s => go (t/2) (if t%2=1 then x &&& s else x ||| s))
    (fun t s => if t=0 then s else 0) b state
  decide (threshold planes d p &&& p=p)

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
def valid (a d : ℕ) (src : List ℕ) : Bool :=
  let rs:=rows a src
  decide (0<d) && decide ((rs.map Prod.fst).sum<82*d) && covers rs (pool a) d

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem bound (a d : ℕ) (src : List ℕ) (h : valid a d src=true) (V : Finset ℕ)
    (inside : ∀ v∈V,(pool a).testBit v=true)
    (adj : ∀ v∈V,∀ u∈V,v≠u → tab.testBit (v &&& u)=true) : V.card≤81 := by
  obtain ⟨⟨hd,ht⟩,hc⟩ : (0<d ∧ ((rows a src).map Prod.fst).sum<82*d) ∧ covers (rows a src) (pool a) d=true := by
    simpa only [valid,Bool.and_eq_true,decide_eq_true_eq] using h
  have hu (s x : ℕ) (hx : x<2^13) : (upF s).testBit x=true ↔ s &&& x=s := by
    rw [show (upF s).testBit x=(2^s : ℕ).testBit (s &&& x) from lookupFast_bit s _ x hx,Nat.testBit_two_pow]
    simp [eq_comm]
  have he (v x : ℕ) (hx : x<2^13) : (edgeF v).testBit x=tab.testBit (v &&& x) :=
    lookupFast_bit v tab x hx
  have sound := recipeSound upF edgeF YangWeight.member YangWeight.hull hu he run (by intros; rfl) (by intros; rfl)
  have small (x : ℕ) (hx : (pool a).testBit x=true) : x<2^13 := by
    have hp : pool a ≤ minTwo := Nat.and_le_left.trans Nat.and_le_left
    have top : minTwo < 2^(2^13) := by decide +kernel
    by_contra! big
    have z:=Nat.testBit_lt_two_pow (lt_of_le_of_lt hp (lt_of_lt_of_le top (Nat.pow_le_pow_right (by decide) big)))
    simp [z] at hx
  apply FamilyFolded.weightedMaskBound V (rows a src) d 81 _ _ hd ht
  · intro r hr
    obtain ⟨w,_,rfl⟩:=List.mem_map.mp hr
    apply card_le_one.mpr
    intro x hx y hy
    by_contra ne
    obtain ⟨vx,bx⟩:=mem_filter.mp hx
    obtain ⟨vy,by'⟩:=mem_filter.mp hy
    have bad:=(sound (unpack 200 (w >>> 24)) (pool a) small).2 x y bx by' ne
    rw [adj x vx y vy ne] at bad
    exact Bool.noConfusion bad
  · have ok := FamilyFolded.weightedPlanesCover (rows a src) (pool a) d (of_decide_eq_true hc)
    exact fun v hv => ok v (inside v hv)

end YangPairKernel

namespace YangReflection
open Finset OMA.S_arxiv_2607_23004 YangFiniteCover.FiniteInterval13.Pure

set_option maxHeartbeats 0 in
def mirror (S : Finset ℕ) : Finset ℕ := S.image (fun x => 14-x)
set_option maxHeartbeats 0 in
theorem inside {S : Finset ℕ} (sub : S⊆Icc 1 13) : mirror S⊆Icc 1 13 := by
  intro x hx
  obtain ⟨i,hi,rfl⟩:=mem_image.mp hx
  have b:=mem_Icc.mp (sub hi)
  exact mem_Icc.mpr ⟨by omega,by omega⟩

set_option maxHeartbeats 0 in
theorem twice {S : Finset ℕ} (sub : S⊆Icc 1 13) : mirror (mirror S)=S := by
  ext x
  constructor
  · intro h
    obtain ⟨a,ha,rfl⟩:=mem_image.mp h
    obtain ⟨b,hb,rfl⟩:=mem_image.mp ha
    have l: b≤13 := (mem_Icc.mp (sub hb)).2
    simpa only [show 14-(14-b)=b from by omega] using hb
  · intro h
    have l:= (mem_Icc.mp (sub h)).2
    exact mem_image.mpr ⟨14-x,mem_image.mpr ⟨x,h,rfl⟩,by omega⟩

set_option maxHeartbeats 0 in
theorem inter {S T : Finset ℕ} (ss : S⊆Icc 1 13) (st : T⊆Icc 1 13) :
    mirror S ∩ mirror T = mirror (S∩T) := by
  ext x
  constructor
  · intro h
    obtain ⟨a,ha,rfl⟩:=mem_image.mp (mem_inter.mp h).1
    obtain ⟨b,hb,eq⟩:=mem_image.mp (mem_inter.mp h).2
    have la: a≤13 := (mem_Icc.mp (ss ha)).2
    have lb: b≤13 := (mem_Icc.mp (st hb)).2
    have same : b=a := by change 14-b=14-a at eq;omega
    exact mem_image.mpr ⟨a,mem_inter.mpr ⟨ha,same ▸ hb⟩,rfl⟩
  · intro h
    obtain ⟨a,ha,rfl⟩:=mem_image.mp h
    exact mem_inter.mpr ⟨mem_image.mpr ⟨a,(mem_inter.mp ha).1,rfl⟩,
      mem_image.mpr ⟨a,(mem_inter.mp ha).2,rfl⟩⟩

set_option maxHeartbeats 0 in
theorem card {S : Finset ℕ} (sub : S⊆Icc 1 13) : (mirror S).card=S.card :=
  card_image_of_injOn (by
    intro x hx y hy h
    change 14-x=14-y at h
    have a: x≤13 := (mem_Icc.mp (sub hx)).2
    have b: y≤13 := (mem_Icc.mp (sub hy)).2
    omega)

set_option maxHeartbeats 0 in
theorem ap {S : Finset ℕ} (sub : S⊆Icc 1 13) (apS : IsAP S) : IsAP (mirror S) := by
  obtain ⟨a,d,k,hk,hd,rfl⟩:=apS
  have last : a+(k-1)*d≤13 := (mem_Icc.mp (sub (mem_image.mpr ⟨k-1,mem_range.mpr (by omega),rfl⟩))).2
  let b:=14-(a+(k-1)*d)
  have coord (i : ℕ) (hi : i<k) : b+(k-1-i)*d=14-(a+i*d) := by
    have eq := congrArg (fun n : ℕ => n*d) (show i+(k-1-i)=k-1 by omega)
    change (i+(k-1-i))*d=(k-1)*d at eq
    rw [Nat.add_mul] at eq
    dsimp [b];omega
  refine ⟨b,d,k,hk,hd,?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨u,hu,rfl⟩:=mem_image.mp hx
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hu
    have h:=mem_range.mp hi
    exact mem_image.mpr ⟨k-1-i,mem_range.mpr (by omega),coord i h⟩
  · intro hx
    obtain ⟨j,hj,rfl⟩:=mem_image.mp hx
    have h:=mem_range.mp hj
    have g : k-1-j<k := by omega
    have e:=coord (k-1-j) g
    rw [show k-1-(k-1-j)=j from by omega] at e
    exact mem_image.mpr ⟨a+(k-1-j)*d,mem_image.mpr ⟨k-1-j,mem_range.mpr g,rfl⟩,e.symm⟩

set_option maxHeartbeats 0 in
theorem family {F : Finset (Finset ℕ)} (fam : IsArithInterFamily 13 F) :
    IsArithInterFamily 13 (F.image mirror) ∧ (F.image mirror).card=F.card := by
  have sub {S : Finset ℕ} (h : S∈F) : S⊆Icc 1 13 := mem_powerset.mp (fam.1 h)
  constructor
  · constructor
    · intro S hs
      obtain ⟨U,u,rfl⟩:=mem_image.mp hs
      exact mem_powerset.mpr (inside (sub u))
    · intro S s T t ne
      obtain ⟨U,u,rfl⟩:=mem_image.mp s
      obtain ⟨V,v,rfl⟩:=mem_image.mp t
      rw [inter (sub u) (sub v)]
      exact ap (inter_subset_left.trans (sub u)) (fam.2 U u V v (fun eq => ne (congrArg mirror eq)))
  · apply card_image_of_injOn
    intro S s T t eq
    simpa only [twice (sub s),twice (sub t)] using congrArg mirror eq

set_option maxHeartbeats 0 in
def decode (v : ℕ) : Finset ℕ := equivBitIndices (2*v)
set_option maxHeartbeats 0 in
def flipCode (v : ℕ) := code (mirror (decode v))
set_option maxHeartbeats 0 in
theorem flip_code {S : Finset ℕ} (sub : S⊆Icc 1 13) : flipCode (code S)=code (mirror S) := by
  unfold flipCode decode
  rw [twice_code sub,equivBitIndices.apply_symm_apply]

end YangReflection

namespace YangPairTransfer
open Finset OMA.S_arxiv_2607_23004 YangFiniteCover.FiniteInterval13.Pure
open YangPairKernel YangBitCover YangReflection

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def MaskBound (a : ℕ) : Prop :=
  ∀ V : Finset ℕ, (∀ v∈V,(pool a).testBit v=true) →
    (∀ v∈V,∀ u∈V,v≠u → tab.testBit (v &&& u)=true) → V.card≤81

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem bitAP {S : Finset ℕ} (h : S ⊆ Icc 1 13) (apS : IsAP S) :
    tab.testBit (code S)=true := liftAP (t:=tab) (n:=13) (by decide) (by decide +kernel) h apS

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem original_fixed (F : Finset (Finset ℕ)) (fam : IsArithInterFamily 13 F)
    (large : ∀ S∈F,2≤S.card) (P : Finset ℕ) (hP : P∈F) (bnd : MaskBound (code P)) : F.card≤82 := by
  classical
  let B:=F.erase P
  let V:=B.image code
  have sub {S : Finset ℕ} (h : S∈F) : S⊆Icc 1 13 := mem_powerset.mp (fam.1 h)
  have edge {S T : Finset ℕ} (s : S∈F) (t : T∈F) (ne : S≠T) : tab.testBit (code S &&& code T)=true := by
    rw [←code_inter (sub s) (sub t)]
    exact bitAP (inter_subset_left.trans (sub s)) (fam.2 S s T t ne)
  have allTwo : (List.range 8192).all (fun v =>
    minTwo.testBit v || !(decide (2≤(2*v).bitIndices.length)))=true := by decide +kernel
  have res:=bnd V (by
    intro x hx
    obtain ⟨S,hS,rfl⟩:=mem_image.mp hx
    obtain ⟨ne,s⟩:=mem_erase.mp hS
    have small:=code_bound (sub s)
    have length : 2≤(2*code S).bitIndices.length := by rw [card_code (sub s)];exact large S s
    have row:=List.all_eq_true.mp allTwo (code S) (List.mem_range.mpr small)
    have inTwo : minTwo.testBit (code S)=true := by simpa only [length,decide_true,Bool.not_true,Bool.or_false] using row
    have diff : code P≠code S := fun e => ne (code_injective (sub s) (sub hP) e.symm)
    have cut : (full ^^^ 2^code P).testBit (code S)=true := by
      simp [full,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow,small,diff,Ne.symm diff]
    simp only [pool,Nat.testBit_and,inTwo,lookupFast_bit _ _ _ small,edge hP s ne.symm,cut,Bool.true_and]) (by
      intro x hx y hy ne
      obtain ⟨S,hS,rfl⟩:=mem_image.mp hx
      obtain ⟨T,hT,rfl⟩:=mem_image.mp hy
      exact edge (mem_erase.mp hS).2 (mem_erase.mp hT).2 (fun e => ne (congrArg code e)))
  have sc : V.card=B.card := card_image_of_injOn (fun S hS T hT e =>
    code_injective (sub (mem_erase.mp hS).2) (sub (mem_erase.mp hT).2) e)
  have er : B.card=F.card-1 := card_erase_of_mem hP
  omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def representatives : List ℕ := [3,5,6,9,10,12,17,18,20,24,33,34,36,40,48,65,66,68,72,80,96,129,130,132,136,144,160,257,258,260,264,272,513,514,516,520,1025,1026,1028,2049,2050,4097]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem normalize {P : Finset ℕ} (sub : P⊆Icc 1 13) (size : P.card=2) :
    code P∈representatives ∨ flipCode (code P)∈representatives := by
  have t : (List.range 8192).all (fun x => !((2*x).bitIndices.length==2) ||
      decide (x∈representatives ∨ flipCode x∈representatives))=true := by decide +kernel
  have row:=List.all_eq_true.mp t (code P) (List.mem_range.mpr (code_bound sub))
  have two : ((2*code P).bitIndices.length==2)=true := beq_iff_eq.mpr ((card_code sub).trans size)
  simpa only [two,Bool.not_true,Bool.false_or,decide_eq_true_eq] using row

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem all_pairs (cases : ∀ a∈representatives,MaskBound a) (F : Finset (Finset ℕ))
    (fam : IsArithInterFamily 13 F) (large : ∀ S∈F,2≤S.card)
    (P : Finset ℕ) (pF : P∈F) (size : P.card=2) : F.card≤82 := by
  have sub {S : Finset ℕ} (s : S∈F) : S⊆Icc 1 13 := mem_powerset.mp (fam.1 s)
  rcases normalize (sub pF) size with direct|back
  · exact original_fixed F fam large P pF (cases _ direct)
  · rw [flip_code (sub pF)] at back
    obtain ⟨valid,same⟩:=YangReflection.family fam
    rw [←same]
    apply original_fixed _ valid _ (mirror P) (mem_image.mpr ⟨P,pF,rfl⟩) (cases _ back)
    intro S hs
    obtain ⟨T,t,rfl⟩:=mem_image.mp hs
    simpa only [YangReflection.card (sub t)] using large T t

end YangPairTransfer

namespace YangPairEscape
open Finset YangFiniteCover YangFiniteCover.FiniteInterval13.Pure YangBitCover YangPairKernel YangPairTransfer

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem restricted (a d bad : ℕ) (src : List ℕ) (hd : 0<d)
    (ht : ((rows a src).map Prod.fst).sum<82*d)
    (hc : covers (rows a src) (pool a &&& (full ^^^ bad)) d=true) (V : Finset ℕ)
    (inside : ∀ v∈V,(pool a &&& (full ^^^ bad)).testBit v=true)
    (adj : ∀ v∈V,∀ u∈V,v≠u → tab.testBit (v &&& u)=true) : V.card≤81 := by
  have hu (s x : ℕ) (hx : x<2^13) : (upF s).testBit x=true ↔ s &&& x=s := by
    rw [show (upF s).testBit x=(2^s : ℕ).testBit (s &&& x) from lookupFast_bit s _ x hx,Nat.testBit_two_pow]
    simp [eq_comm]
  have he (v x : ℕ) (hx : x<2^13) : (edgeF v).testBit x=tab.testBit (v &&& x) :=
    lookupFast_bit v tab x hx
  have sound := recipeSound upF edgeF YangWeight.member YangWeight.hull hu he run (by intros; rfl) (by intros; rfl)
  have small (x : ℕ) (hx : (pool a).testBit x=true) : x<2^13 := by
    have hp : pool a ≤ minTwo := Nat.and_le_left.trans Nat.and_le_left
    have top : minTwo < 2^(2^13) := by decide +kernel
    by_contra! big
    have z:=Nat.testBit_lt_two_pow (lt_of_le_of_lt hp (lt_of_lt_of_le top (Nat.pow_le_pow_right (by decide) big)))
    simp [z] at hx
  apply FamilyFolded.weightedMaskBound V (rows a src) d 81 _ _ hd ht
  · intro r hr
    obtain ⟨w,_,rfl⟩:=List.mem_map.mp hr
    apply card_le_one.mpr
    intro x hx y hy
    by_contra ne
    obtain ⟨vx,bx⟩:=mem_filter.mp hx
    obtain ⟨vy,by'⟩:=mem_filter.mp hy
    have bad:=(sound (unpack 200 (w >>> 24)) (pool a) small).2 x y bx by' ne
    rw [adj x vx y vy ne] at bad
    exact Bool.noConfusion bad
  · have ok := FamilyFolded.weightedPlanesCover (rows a src) (pool a &&& (full ^^^ bad)) d (of_decide_eq_true hc)
    exact fun v hv => ok v (inside v hv)


set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem small {a v : ℕ} (h : (pool a).testBit v=true) : v<8192 := by
  have top : minTwo < 2^8192 := by decide +kernel
  have hp : pool a ≤ minTwo := Nat.and_le_left.trans Nat.and_le_left
  by_contra! big
  have z:=Nat.testBit_lt_two_pow (lt_of_le_of_lt hp (lt_of_lt_of_le top (Nat.pow_le_pow_right (by decide) big)))
  simp [z] at h

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem row_iff {a v : ℕ} (h : v<8192) : (pool a).testBit v=true ↔
    minTwo.testBit v=true ∧ tab.testBit (a &&& v)=true ∧ a≠v := by
  have hr : full.testBit v=true := by simp [full,Nat.testBit_two_pow_sub_one,h]
  simp only [pool,Nat.testBit_and,Nat.testBit_xor,lookupFast_bit _ _ _ h,hr,Nat.testBit_two_pow]
  by_cases eq : a=v
  · subst v; simp
  · simp [eq,Ne.symm eq,and_assoc]

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
def escapes : List ℕ := [17, 18, 20, 24, 48, 65, 66, 68, 72, 96, 144, 272]
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
def bad : ℕ := 0x100000000000000000000000000000001000000000001000001160001000001160000
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
def certificate : List ℕ := [
  0x7e09900011000001,0xfe0a900011000002,0x4104012000001,0x1fc0e100012000001,0xf82260007c01b005c013000001,0x4900014000001,0x12498905dcb732c014000001,0x1fe0c300014000006,
  0xfe0a180015000002,0x1fe0a180015000002,0x1540c500015000002,0x1fc0e100015000002,0x3fe0611058016000003,0x500018000001,0x3c08d0003d00ec039007c01d006c019000004,0x7fe1420074019000003,
  0x830801c000001,0x890801c000001,0xfc0a50001c000002,0x1fe0a18001c000001,0x7f8dfe2c18001c000003,0x7c09900030000004,0xfc0a900030000001,0x3fe0c110d843200d8032000002,
  0x7f214800dc03600d4034000002,0xfc0b10103540d003c00d4034000002,0x7c08b00038000002,0x3c08d00038000001,0x1fc0e100038000005,0xc10803c000001,0xc060041000002,0x840042000001,
  0x8848044000001,0xb040044000002,0x3fe0325135445413504511344450134045000004,0x15565106195845419504521948450194045000001,0xc0c0048000001,0xa048049000003,0xe040049000001,0xc048049000004,
  0x3ff88441ca05280ca013804a000002,0x7fe0911d2864a152844a0d2824a052804a000001,0x3ffa01aa84004a000002,0x1fe031093004c000002,0x1fe031513104c113004c000003,0x54000008,0xffe21201b40690194061000002,0x7fa1067675d9c7655d947455d14667599c66559946455914567559c56555945455514467519c44551143674d9c3654d943474d1c3454d14267499c2654994247491c2454914167459c1654594147451c1454514098819d067011d04701150450062000004,
  0x3fa0943988c62298886219884620988062000001,0xff221477a9de875a9d6873a9ce871a9c6867a99e865a996863a98e861a986857a95e855a956853a94e851a946847a91e845a916843a90e841a906837a8de835a8d6833a8ce831a8c6827a89e825a896823a88e821a886817a85e815a856813a84e811a846807a81e805a816803a80e801a8068000004,0xfe231001a8068000002,0x70000008,0x1248c120090000002,0xfff803684406cc1b1064c19102cc0b1024c091000002,0x1ffe4422e54b912a54a91265499122548910e543910a5429106541910254091000001,0x1ffe44246e51b1466519142e50b1426509106e41b1066419102e40b10264091000002,
  0x924092000002,0x12498904092000004,0x1540d100092000002,0x3f20683258c94225889412584940258094000002,0x3fa04a0650094000002,0x3fa04606e019802e0098000002,0x7f20345d115444d1114422ec8ba22e48b822cc8b222c48b01d105440d1014402ec0ba02e40b802cc0b202c40b0000001,0x3f204c3ac0cb02ac08b01ac04b00ac00b0000002,
  0x3fa0460ac00b0000001,0x3f204c42c00b0000001,0xfe81180b0000001,0x10400c0000002,0x3f80640c0000003,0xc0600c0000005,0xffa212630d8c2430d0c2230c8c21cf07381c7071818f063818706180cf03380c7031808f02380870218030c0c2000002,0xff2218731dcc67315cc4631d8c663158c4531d4c653154c4431d0c643150c4331ccc63314cc4231c8c623148c4131c4c613144c4031c0c603140c4000003,
  0x7f21184b912c443910c40b902c403900c4000002,0x44400e0000002,0x1f804c0e0000001,0x1111c0440e0000005,0xc108110000001,0x920111000004,0x2108111000005,0x7fe0c10c683120468112000004,
  0x7f20c4046c11a0464118000002,0x7fa0c24cf533c4ce53384c7531c4c6531844f513c44e5138447511c44651180cf433c0ce43380c7431c0c6431804f413c04e4138047411c0464118000001,0x1fe841a06244651180464118000003,0x1f88320130000001,0xa050140000002,0xd040140000005,0x3ffaa1055091421508142000002,0x7f209415285480528148000001,
  0x7e20b00d20148000002,0x150000008,0xa8401e00584160000003,0x1fc24604e5d3964e553944e4d3924e45390465d1964655194464d19246451900e5c3960e543940e4c3920e44390065c1960654194064c1920644190000004,0x1fe24604e5d3964e553944e4d3924e45390465d1964655194464d19246451900e5c3960e543940e4c3920e44390065c1960654194064c1920644190000002,0x7e20685649590464919016485900648190000002,0x1e80681c0000002,0x3e80681c0000004,
  0x3e80c81c0000002,0x1500210000004,0x1540d100210000003,0x7ff9108211000002,0x1ffa1422a70a942870a140a702940870214000001,0x3fc8320214000001,0x1fe24482ac4ab028c4a300ac42b008c4230000004,0x1ffa14258f163858d163048f123848d123018f063818d063008f023808d0230000001,
  0xfe22188320230000002,0x3e8068240000001,0x3f804c240000002,0x4929048240000002,0xc240240000003,0x3ff880e0916929a4249292422928a420928242000004,0xffa11259112441910244000001,0xb040248000004,
  0x3fe8448260000002,0x3fe28184b052c00b042c0000001,0xfe0310f002c0000003,0x3fe28600c543140c44310000001,0x1ffa4422c64b182c44b100c643180c44310000001,0xffa0460c44310000003,0x3fc8250340000002,0x3e08980410000002,
  0xa120410000004,0x1ffe2421054411000002,0x555704412c449110c4411000002,0x7ff900e04654454111444411000001,0x28411248412000002,0x1556141127849c1258494107841c1058414000002,0x5558504414000001,0x3ff2a4010f443c10e4438107441c1064418000005,
  0x1ff22443268c983068c1812684981068418000003,0x7fc8910430000003,0x4040440000001,0x4440440000002,0x8844440000004,0x1111c044440000001,0x1fff8036814550d541510d441150c541110c441000001,0x1ffa2145709542530944217085421308442000002,
  0xa440444000005,0xe040444000003,0x7f88a40d493520c4915245481124448000002,0x1ff22901128448000002,0x1ffa2123780d603380c6017805601380460000001,0x810c490000002,0x2498904490000006,0x1fc22303700cc017004c0000001,
  0xa0c0540000003,0xc240540000001,0x7fe30601a546941a4469018546141844610000001,0x1ffa0c23870e183850e1018706181850610000002,0xff0a500610000001,0x7fe309039b8e6c39a8e683998e643988e603938e4c3928e483918e443908e4019b866c19a866819986641988660193864c192864819186441908640000002,0x1ffc80d30301d00640000001,0x1e08580810000003,
  0x3e08b00810000002,0x7e08980810000003,0x1f824c0207c81d206c819205c815204c811000003,0x49270482448812000001,0xf82260205c8162054814000001,0x7821602070818000002,0xfffa00e0c170e1c1860e181830e0c1820e0818000002,0xff89180818000001,
  0x492704830d0c3020d0830000002,0x3fe264022c0830000001,0xff8a0620c88d00830000001,0x3ff280c8910830000001,0x1f804c840000002,0x3c80d0840000004,0x1111c044840000002,0xd040842000002,
  0xc840842000001,0x3ffa8068848844000001,0x3ff20349840844000002,0x7fe32103124c482124848000002,0x3ff28188a40848000001,0xffea01a1123b80e603380c602b80a602380860000002,0xfffa00e04326c099022c0890000003,0xfffa00e0432640890000001,
  0x7fc321023088c0000005,0xff89120910000001,0x3fe26102508940000002,0x1ffe88530442848a10000001,0xffe8908c10000001,0x3fe23107129c413128c40000001,0x3e08b01010000002,0x7e09181010000001,
  0xfe0b101010000005,0x1ffe814a8c048692124069012000003,0x1ffe806a84844dd11740c9012000001,0x3f02940407d01e407501c405d0164055014000003,0x55564416051014000005,0x1ffec01a1424065018000001,0x7ffe84140f903c40e903840d903440c9030000002,0x7ff284440e1030000003,
  0x7ffa01aa121030000001,0x1e8059040000005,0x1e8069040000001,0x1f804d040000002,0x8849041000003,0xa049041000004,0x1fff80ca890413d04e412d04a411d046410d042000002,0x7ffe81451894424189042000004,
  0x5552510493524c4915244413504c4115044000002,0x1ffc80d28905111044000002,0x15559045044000001,0x49290492484125048000004,0xa4412484125048000002,0x1ffe80cac104189060000001,0x7fc30308a41060000003,0x810d090000002,
  0x7fe28185f057c05b056c057055c053054c04f053c04b052c047051c043050c0000002,0xa105110000004,0x15549051140000004,0x1ffc80d303090c1140000002,0x1f804d240000001,0x3e80c9240000001,0xa045240000005,0x7fe284856c55b0564559054c5530544551052c54b0524549050c54305045410000001,
  0x55521145181440000001,0xf20347f01f407b01e407301c405f017405b016405301440000001,0x1e8059e4071016405501440000001,0x1f024c060658186045810000004,0x156045000001,0x556045000002,0x156051000007,0x556051000001,
  0x1e2058000008,0x1e2068000001,0x1f204c000001,0x1f2064000008,0x1fa04a000001,0x1fa052000008,0x1fe061000003,0x3c20d0000008,
  0x3e2098000006,0x3e20c8000002,0x3f20c8000002,0x3f20c4000001,0x3fa0c2000002,0x552114000003,0x552144000005,0x1552144000002,
  0x556141000005,0x7c2130000008,0x7e2148000003,0xfc2250000008,0xfe2218000004,0x1542450000008,0x1552510000005,0x1552414000001,
  0x1556411000002,0x1556441000002,0x1fc2430000003,0x3fc2850000008,0x5543050000008,0x5553014000001
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem close (other : ∀ b∈escapes,MaskBound b) : MaskBound 80 := by
  classical
  intro V vin adj
  have vin' (v : ℕ) (hv : v∈V) := (row_iff (small (vin v hv))).mp (vin v hv)
  by_cases alt : ∃ b∈V,b∈escapes
  · obtain ⟨b,bv,be⟩:=alt
    have absent : 80∉V := fun mem => (vin' _ mem).2.2 rfl
    have forward := other b be (insert 80 (V.erase b)) (by
      intro v hv
      rcases mem_insert.mp hv with rfl|ins
      · apply (row_iff (by decide : 80<8192)).mpr
        exact ⟨by decide +kernel,by rw [Nat.and_comm];exact (vin' b bv).2.1,Ne.symm (vin' b bv).2.2⟩
      · obtain ⟨ne,hv⟩:=mem_erase.mp ins
        exact (row_iff (small (vin _ hv))).mpr ⟨(vin' _ hv).1,adj b bv v hv ne.symm,ne.symm⟩) (by
      intro v hv w hw ne
      rcases mem_insert.mp hv with rfl|hv <;> rcases mem_insert.mp hw with rfl|hw
      · exact (ne rfl).elim
      · exact (vin' _ (mem_erase.mp hw).2).2.1
      · rw [Nat.and_comm];exact (vin' _ (mem_erase.mp hv).2).2.1
      · exact adj _ (mem_erase.mp hv).2 _ (mem_erase.mp hw).2 ne)
    have miss : 80∉V.erase b := fun mem => absent (mem_erase.mp mem).2
    rw [card_insert_of_notMem miss,card_erase_of_mem bv] at forward
    have := card_pos.mpr (show V.Nonempty from ⟨b,bv⟩)
    omega
  · apply restricted 80 8 bad certificate (by decide) (by decide +kernel) (by decide +kernel) V _ adj
    intro v hv
    have sm:=small (vin v hv)
    have row : (List.range 8192).all (fun i => !bad.testBit i || decide (i∈escapes))=true := by decide +kernel
    have no : bad.testBit v=false := by
      cases e : bad.testBit v with
      | false => rfl
      | true =>
        have i:=List.all_eq_true.mp row v (List.mem_range.mpr sm)
        exact (alt ⟨v,hv,by simpa only [e,Bool.not_true,Bool.false_or,decide_eq_true_eq] using i⟩).elim
    have f : full.testBit v=true := by simp [full,Nat.testBit_two_pow_sub_one,sm]
    simp [Nat.testBit_and,Nat.testBit_xor,vin v hv,f,no]

end YangPairEscape

namespace YangFiniteRegion
open Finset YangFiniteCover YangFiniteCover.FiniteInterval13.Pure YangBitCover YangPairKernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
def regionRows (p : ℕ) (src : List ℕ) : List (ℕ × ℕ) :=
  src.map (fun w => (w%16777216,run (unpack 200 (w >>> 24)) p))

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
def valid (p d : ℕ) (src : List ℕ) : Bool :=
  let rs:=regionRows p src
  decide (0<d) && decide ((rs.map Prod.fst).sum<82*d) && covers rs p d

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem bounded {p d : ℕ} {src : List ℕ} (ok : valid p d src=true)
    (small : ∀ x,p.testBit x=true → x<2^13) (V : Finset ℕ) (inside : ∀ x∈V,p.testBit x=true)
    (adj : ∀ x∈V,∀ y∈V,x≠y → tab.testBit (x &&& y)=true) : V.card≤81 := by
  obtain ⟨⟨hd,ht⟩,hc⟩ : (0<d ∧ ((regionRows p src).map Prod.fst).sum<82*d) ∧ covers (regionRows p src) p d=true := by
    simpa only [valid,Bool.and_eq_true,decide_eq_true_eq] using ok
  have hu (s x : ℕ) (hx : x<2^13) : (upF s).testBit x=true ↔ s &&& x=s := by
    rw [show (upF s).testBit x=(2^s : ℕ).testBit (s &&& x) from lookupFast_bit s _ x hx,Nat.testBit_two_pow]
    simp [eq_comm]
  have he (v x : ℕ) (hx : x<2^13) : (edgeF v).testBit x=tab.testBit (v &&& x) :=
    lookupFast_bit v tab x hx
  have sound := recipeSound upF edgeF YangWeight.member YangWeight.hull hu he run (by intros; rfl) (by intros; rfl)
  apply FamilyFolded.weightedMaskBound V (regionRows p src) d 81 _ _ hd ht
  · intro r hr
    obtain ⟨w,_,rfl⟩:=List.mem_map.mp hr
    apply card_le_one.mpr
    intro x hx y hy
    by_contra ne
    obtain ⟨vx,bx⟩:=mem_filter.mp hx
    obtain ⟨vy,by'⟩:=mem_filter.mp hy
    have bad:=(sound (unpack 200 (w >>> 24)) p small).2 x y bx by' ne
    rw [adj x vx y vy ne] at bad
    exact Bool.noConfusion bad
  · have ok := FamilyFolded.weightedPlanesCover (regionRows p src) p d (of_decide_eq_true hc)
    exact fun v hv => ok v (inside v hv)


end YangFiniteRegion

namespace YangTripleRegions
open Finset YangPairKernel YangBitCover YangReflection YangFiniteCover.FiniteInterval13.Pure

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
def order : List (ℕ × ℕ) := [
  (11,6656),(13,5632),(22,3328),(26,2816),(44,1664),(52,1408),(88,832),(104,704),
  (176,416),(208,352),(19,6400),(25,4864),(38,3200),(50,2432),(76,1600),(100,1216),
  (152,800),(200,608),(304,400),(35,6272),(37,5248),(41,4736),(49,4480),(70,3136),
  (74,2624),(82,2368),(98,2240),(140,1568),(148,1312),(164,1184),(196,1120),(280,784),
  (296,656),(328,592),(392,560),(67,6208),(69,5184),(81,4416),(97,4288),(134,3104),
  (138,2592),(162,2208),(194,2144),(268,1552),(276,1296),(324,1104),(388,1072),(536,776),
  (552,648),(131,6176),(133,5152),(137,4640),(145,4384),(161,4256),(193,4192),(262,3088),
  (266,2576),(274,2320),(290,2192),(322,2128),(386,2096),(524,1544),(532,1288),(548,1160),
  (580,1096),(644,1064),(772,1048),(259,6160),(261,5136),(265,4624),(289,4240),(321,4176),
  (385,4144),(518,3080),(522,2568),(530,2312),(578,2120),(642,2088),(770,2072),(1036,1540),
  (1044,1284),(1060,1156),(515,6152),(517,5128),(521,4616),(529,4360),(545,4232),(577,4168),
  (641,4136),(769,4120),(1030,3076),(1034,2564),(1042,2308),(1058,2180),(1090,2116),(1154,2084),
  (1282,2068),(1538,2060),(1027,6148),(1029,5124),(1033,4612),(1041,4356),(1089,4164),(1153,4132),
  (1281,4116),(1537,4108),(2054,3074),(2058,2562),(2066,2306),(2082,2178),(2051,6146),(2053,5122),
  (2057,4610),(2065,4354),(2081,4226),(2113,4162),(2177,4130),(2305,4114),(2561,4106),(3073,4102),
  (4099,6145),(4101,5121),(4105,4609),(4113,4353),(4129,4225),(7,7168),(14,3584),(28,1792),
  (56,896),(112,448),(224,224),(21,5376),(42,2688),(84,1344),(168,672),(336,336),
  (73,4672),(146,2336),(292,1168),(584,584),(273,4368),(546,2184),(1092,1092),(1057,4228),
  (2114,2114),(4161,4161)
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
def first : List ℕ := order.map Prod.fst
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
def rank (a : ℕ) := order.findIdx (fun v => v.1==a || v.2==a)
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
def minThree : ℕ := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffefffffffefffefee8fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffefffffffefffefee8fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffefffffffefffefee8fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffefffffffefffefee8fffffffffffffffffffffffffffffffefffffffffffffffefffffffefffefee8fffffffffffffffefffffffefffefee8fffffffefffefee8fffefee8fee8e880
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
def before (a : ℕ) := order.take (rank a)
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
def ban (L : List (ℕ × ℕ)) : ℕ :=
  L.foldr (fun z m => (2^z.1 ||| 2^z.2) ||| m) 0
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
def region (a : ℕ) := (minThree &&& lookupFast a tab) &&& (full ^^^ (2^a ||| ban (before a)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem ban_bit (L : List (ℕ × ℕ)) (v : ℕ) :
    (ban L).testBit v=true ↔ ∃ z∈L,z.1=v ∨ z.2=v := by
  induction L with
  | nil => simp [ban]
  | cons z zs ih =>
    change ((2^z.1 ||| 2^z.2) ||| ban zs).testBit v=true ↔ _
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons]
    aesop

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem ban_earlier (a v : ℕ) (ht : (ban (before a)).testBit v=true) : rank v<rank a := by
  obtain ⟨z,hz,hit⟩:=(ban_bit _ _).mp ht
  obtain ⟨i,hi,eq⟩:=List.getElem_of_mem hz
  have both : i<rank a ∧ i<order.length := by simpa only [before,List.length_take,lt_min_iff] using hi
  obtain ⟨small,il⟩:=both
  have orig : order[i]=z := by simpa only [before,List.getElem_take] using eq
  have sat : (fun e : ℕ × ℕ => e.1==v || e.2==v) order[i]=true := by
    rw [orig];simpa only [Bool.or_eq_true,beq_iff_eq] using hit
  have low : rank v ≤ i := by
    by_contra! earlier
    have no:=List.not_of_lt_findIdx (xs:=order) (p:=fun e : ℕ × ℕ => e.1==v || e.2==v) earlier
    exact Bool.noConfusion (sat.symm.trans no)
  exact low.trans_lt small

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private def tripleBits : ℕ := 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000100000000000000010000000100010116000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000010000000000000001000000010001011600000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000100000000000000010000000100010116000000000000000000000000000000010000000000000001000000010001011600000000000000010000000100010116000000010001011600010116011616680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000100000000000000010000000100010116000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000001000000000000000100000001000101160000000000000000000000000000000100000000000000010000000100010116000000000000000100000001000101160000000100010116000101160116166800000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000100000000000000010000000100010116000000000000000000000000000000010000000000000001000000010001011600000000000000010000000100010116000000010001011600010116011616680000000000000000000000000000000100000000000000010000000100010116000000000000000100000001000101160000000100010116000101160116166800000000000000010000000100010116000000010001011600010116011616680000000100010116000101160116166800010116011616680116166816686880

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem tripleBits_eq : ban order=tripleBits := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem rank_mirror {S : Finset ℕ} (ss : S⊆Icc 1 13) (sz : S.card=3) :
    rank (code (mirror S))=rank (code S) ∧ (code S∈first ∨ code (mirror S)∈first) := by
  have covered : (List.range 8192).all (fun x => !((2*x).bitIndices.length==3) || tripleBits.testBit x)=true := by decide +kernel
  have tr : ((2*code S).bitIndices.length==3)=true := beq_iff_eq.mpr ((card_code ss).trans sz)
  have mem : (ban order).testBit (code S)=true := by
    simpa only [tripleBits_eq,tr,Bool.not_true,Bool.false_or] using List.all_eq_true.mp covered (code S)
      (List.mem_range.mpr (code_bound ss))
  obtain ⟨z,hz,e⟩:=(ban_bit _ _).mp mem
  have flips : order.all (fun t => decide (flipCode t.1=t.2 ∧ flipCode t.2=t.1))=true := by decide +kernel
  obtain ⟨f,b⟩:=of_decide_eq_true (List.all_eq_true.mp flips z hz)
  have ranks : order.all (fun t => decide (rank t.1=rank t.2))=true := by decide +kernel
  have eq:=of_decide_eq_true (List.all_eq_true.mp ranks z hz)
  have origin : z.1∈first := List.mem_map.mpr ⟨z,hz,rfl⟩
  rw [← flip_code ss]
  rcases e with e|e
  · rw [←e,f];exact ⟨eq.symm,Or.inl origin⟩
  · rw [←e,b];exact ⟨eq,Or.inr origin⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem region_bit {a v : ℕ} (sv : v<8192) (size : 3≤(2*v).bitIndices.length)
    (edge : tab.testBit (a &&& v)=true) (neq : a≠v)
    (eligible : (2*v).bitIndices.length=3 → rank a≤rank v) : (region a).testBit v=true := by
  have too : minThree.testBit v=true := by
    have t : (List.range 8192).all (fun x => !(decide (3≤(2*x).bitIndices.length)) || minThree.testBit x)=true := by decide +kernel
    simpa only [size,decide_true,Bool.not_true,Bool.false_or] using List.all_eq_true.mp t v (List.mem_range.mpr sv)
  have no : (ban (before a)).testBit v=false := by
    cases eq : (ban (before a)).testBit v with
    | false => rfl
    | true =>
      obtain ⟨z,mem,matchv⟩:=(ban_bit _ _).mp eq
      have good : order.all (fun z => decide ((2*z.1).bitIndices.length=3 ∧ (2*z.2).bitIndices.length=3))=true := by decide +kernel
      have zz:=of_decide_eq_true (List.all_eq_true.mp good z (List.mem_of_mem_take mem))
      have is3 : (2*v).bitIndices.length=3 := by rcases matchv with h|h <;> subst v <;> tauto
      exact (not_lt.mpr (eligible is3) (ban_earlier _ _ eq)).elim
  have f : full.testBit v=true := by simp [full,Nat.testBit_two_pow_sub_one,sv]
  simp [region,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,lookupFast_bit _ _ _ sv,
    Nat.testBit_two_pow,too,edge,f,neq,no]

end YangTripleRegions

namespace YangTripleTransfer
open Finset OMA.S_arxiv_2607_23004 YangFiniteCover.FiniteInterval13.Pure
open YangTripleRegions YangPairKernel YangReflection

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
def Bounded (a : ℕ) : Prop :=
  ∀ V : Finset ℕ, (∀ v∈V,(region a).testBit v=true) →
    (∀ v∈V,∀ u∈V,v≠u → tab.testBit (v &&& u)=true) → V.card≤81

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem toBound {a d : ℕ} {src : List ℕ} (h : YangFiniteRegion.valid (region a) d src=true) : Bounded a := by
  apply YangFiniteRegion.bounded h
  intro v inside
  have hp : region a ≤ minThree := Nat.and_le_left.trans Nat.and_le_left
  have top : minThree<2^(2^13) := by decide +kernel
  by_contra! big
  have z:=Nat.testBit_lt_two_pow (lt_of_le_of_lt hp (lt_of_lt_of_le top (Nat.pow_le_pow_right (by decide) big)))
  simp [z] at inside

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem of_cert {a d : ℕ} {src : List ℕ} (h : YangFiniteRegion.valid (region a) d src=true) : Bounded a := toBound h

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem fixed (F : Finset (Finset ℕ)) (fam : IsArithInterFamily 13 F)
    (large : ∀ S∈F,3≤S.card) (P : Finset ℕ) (hP : P∈F)
    (best : ∀ S∈F,S.card=3 → rank (code P)≤rank (code S)) (bnd : Bounded (code P)) : F.card≤82 := by
  classical
  let B := F.erase P
  let V := B.image code
  have sub {S : Finset ℕ} (s : S∈F) : S⊆Icc 1 13 := mem_powerset.mp (fam.1 s)
  have edge {S T : Finset ℕ} (s : S∈F) (t : T∈F) (ne : S≠T) : tab.testBit (code S &&& code T)=true := by
    rw [←code_inter (sub s) (sub t)]
    exact liftAP (t:=tab) (n:=13) (by decide) (by decide +kernel) (inter_subset_left.trans (sub s)) (fam.2 S s T t ne)
  have res:=bnd V (by
    intro x hx
    obtain ⟨S,hs,rfl⟩:=mem_image.mp hx
    obtain ⟨ne,s⟩:=mem_erase.mp hs
    apply region_bit (code_bound (sub s)) (by rw [card_code (sub s)];exact large S s) (edge hP s ne.symm)
    · exact fun e => ne (code_injective (sub s) (sub hP) e.symm)
    · rw [card_code (sub s)]
      exact best S s) (by
    intro x hx y hy ne
    obtain ⟨S,hs,rfl⟩:=mem_image.mp hx
    obtain ⟨T,ht,rfl⟩:=mem_image.mp hy
    exact edge (mem_erase.mp hs).2 (mem_erase.mp ht).2 (fun e => ne (congrArg code e)))
  have eq : V.card=B.card := card_image_of_injOn (fun S hs T ht e =>
    code_injective (sub (mem_erase.mp hs).2) (sub (mem_erase.mp ht).2) e)
  have er : B.card=F.card-1 := card_erase_of_mem hP
  omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem all_triples (casewise : ∀ a∈first,Bounded a) (F : Finset (Finset ℕ)) (fam : IsArithInterFamily 13 F)
    (large : ∀ S∈F,3≤S.card) (trip : ∃ S∈F,S.card=3) : F.card≤82 := by
  classical
  let Q:=F.filter (fun S => S.card=3)
  have q : Q.Nonempty := by
    obtain ⟨T,t,sz⟩:=trip
    exact ⟨T,mem_filter.mpr ⟨t,sz⟩⟩
  obtain ⟨P,p,hp⟩:=Finset.exists_min_image Q (fun S => rank (code S)) q
  obtain ⟨pF,sz⟩:=mem_filter.mp p
  have sub {S : Finset ℕ} (s : S∈F) : S⊆Icc 1 13 := mem_powerset.mp (fam.1 s)
  obtain ⟨same,direct|back⟩:=rank_mirror (sub pF) sz
  · exact fixed F fam large P pF (fun T t z => hp T (mem_filter.mpr ⟨t,z⟩)) (casewise _ direct)
  · obtain ⟨ok,sc⟩:=YangReflection.family fam
    rw [←sc]
    apply fixed _ ok _ (mirror P) (mem_image.mpr ⟨P,pF,rfl⟩) _ (casewise _ back)
    · intro S s
      obtain ⟨T,t,rfl⟩:=mem_image.mp s
      simpa only [YangReflection.card (sub t)] using large T t
    · intro S s s3
      obtain ⟨T,t,rfl⟩:=mem_image.mp s
      rw [YangReflection.card (sub t)] at s3
      rw [same,(rank_mirror (sub t) s3).1]
      exact hp T (mem_filter.mpr ⟨t,s3⟩)

end YangTripleTransfer

namespace YangRankedThirteen
open Finset OMA.S_arxiv_2607_23004

set_option maxHeartbeats 0 in
theorem short_member (pairs : ∀ a∈YangPairTransfer.representatives,YangPairTransfer.MaskBound a)
    (triples : ∀ a∈YangTripleRegions.first,YangTripleTransfer.Bounded a)
    (F : Finset (Finset ℕ)) (fam : IsArithInterFamily 13 F)
    (noStar : ¬∃ x : ℕ,∀ S∈F,x∈S) (short : ∃ S∈F,S.card≤3) : F.card≤82 := by
  classical
  by_contra! big
  have large (S : Finset ℕ) (s : S∈F) : 2≤S.card := by
    by_contra! small
    have meet (T : Finset ℕ) (t : T∈F) (ne : T≠S) : (T∩S).Nonempty := by
      obtain ⟨a,d,k,hk,_,eq⟩:=fam.2 T t S s ne
      rw [eq]
      exact ⟨a,mem_image.mpr ⟨0,mem_range.mpr hk,by simp⟩⟩
    obtain ⟨T,t,ne⟩:=exists_mem_ne (by omega : 1<F.card) S
    obtain ⟨x,hx⟩:=meet T t ne
    have pos:=card_pos.mpr (show S.Nonempty from ⟨x,(mem_inter.mp hx).2⟩)
    obtain ⟨y,eq⟩:=card_eq_one.mp (show S.card=1 by omega)
    apply noStar
    refine ⟨y,fun U u => ?_⟩
    by_cases e : U=S
    · simp [e,eq]
    · obtain ⟨z,hz⟩:=meet U u e
      have zy : z=y := mem_singleton.mp (eq ▸ (mem_inter.mp hz).2)
      exact zy ▸ (mem_inter.mp hz).1
  by_cases hp : ∃ S∈F,S.card=2
  · obtain ⟨P,p,size⟩:=hp
    exact (not_le.mpr big) (YangPairTransfer.all_pairs pairs F fam large P p size)
  have three (S : Finset ℕ) (s : S∈F) : 3≤S.card := by
    have low:=large S s
    have ne : S.card≠2 := fun eq => hp ⟨S,s,eq⟩
    omega
  obtain ⟨T,t,t3⟩:=short
  exact (not_le.mpr big) (YangTripleTransfer.all_triples triples F fam three ⟨T,t,t3.antisymm (three T t)⟩)

set_option maxHeartbeats 0 in
theorem original (pairs : ∀ a∈YangPairTransfer.representatives,YangPairTransfer.MaskBound a)
    (triples : ∀ a∈YangTripleRegions.first,YangTripleTransfer.Bounded a) :
    OMA.R_arxiv_2607_23004_R1_H4_R1.H2 := by
  intro F fam noStar four
  obtain ⟨S,s⟩:=card_pos.mp (by omega : 0<(F.filter (fun S => S.card≤3)).card)
  exact short_member pairs triples F fam noStar ⟨S,(mem_filter.mp s).1,(mem_filter.mp s).2⟩

end YangRankedThirteen



namespace YangSharedTree
private def w0 (j : ℕ) : ℕ := ([0x8068005,0x80c8005,0xa408005,0x24006,0x8a04006,0xb004006,0xd004006,0x7,0x248009,0x8c08009,0x4929048009,0x9808009,0x821400a,0x830400a,0xa80400a,0xb00400a,0x824400e,0x888400e,0xa04400e,0xc08400e,0xaa8228011,0x8488011,0xc108011,0x84012] : List ℕ)[j]?.getD 0
private def w1 (j : ℕ) : ℕ := ([0x80a4012,0x8114012,0x8308015,0x9108015,0xa408015,0xc408015,0x280912d849600d8016,0x28060804016,0x1fe0614058016,0x302204741190074019,0x28220074019,0x3fe0620264019,0x8608021,0xc018021,0x8c04022,0x5559014022,0xa104022,0xc204022,0xfc023,0x1ffe50260f583560b582540f503540b502520f483520b482500f403500b4025,0x205200b4025,0xd008029,0x555841402a,0x8c0402a] : List ℕ)[j]?.getD 0
private def w2 (j : ℕ) : ℕ := ([0x1111c40402a,0x1555c01402a,0xe00402a,0xa02843100d4031,0x210a13c44b111c443103c40b101c4031,0x492700904d813200d8032,0x822543650c903210d843200d8032,0x50100f8032,0x208908c8032,0x8418041,0xc028041,0xc208041,0x9204042,0xa014042,0xa204042,0x12020154045,0x320125188460518046,0x8488049,0x8608049,0x8848049,0x9088049,0xc048049,0x7ff900e4120384061,0x28121184061] : List ℕ)[j]?.getD 0
private def w3 (j : ℕ) : ℕ := ([0x28111b8866213884620ba82e209a826203a80e201a8062,0x200d2b88a6223888620b882620388062,0x7e8128081,0x8448081,0x558114082,0x1558504082,0x9024082,0xc084082,0x3102125448502740950234085,0x205242b50a5423508502b40a50234085,0x3fe0621a142850614085,0x20291658586125848606581860258086,0x21210318086,0x900e1420a24089,0x8188089,0xffe121433908e03380ca023808a,0x28068218ada236889a10042da026808a,0x7fe1216a2988a4a2908a2a2888a0a2808a,0x28110a2808a,0x2c020a6429106641910264091,0x8184092,0x2498824092,0x2498904092,0xa084092] : List ℕ)[j]?.getD 0
private def w4 (j : ℕ) : ℕ := ([0x3ffe8061e846a116844a10e842a106840a1,0x5581446a212882a202a80a2,0x1d55d0042aa0a880a2,0x94040c2,0x3e8098101,0x2242a808101,0xc808101,0x8034102,0x8304102,0xa804102,0x2aa82881550454105,0x2baa88214545050454105,0x22420454105,0x22110438106,0x20681e1c6810a04106,0x8304106,0x3ffe60205641490464109,0x24060da43490ca430905a414904a4109,0x205204a4109,0x828411e046810a,0x2601252810a,0x8118111,0x8128111,0x2aa8828111] : List ℕ)[j]?.getD 0
private def w5 (j : ℕ) : ℕ := ([0xd008111,0x3ffe82105581520458112,0x200d5649512464911216485120648112,0x2c0245851210584121,0x2aaa8225555551551554145551514515141154454515041510514141,0xa048141,0x1ff840e02545291420528142,0x9014142,0x9204142,0x20460ec43a10e4438106c41a10644181,0x4ffd1ff809605166091822608182,0x3fa052680560148041ee,0x1fe8448201,0x9108201,0x9408201,0x8604202,0x5559044202,0x9024202,0xc084202,0x84882550854205,0x7fff00a2c94b052894a050c943050894205,0xd008205,0x24110898206,0x21094a35289483520930c8c2220c88220a342890834209] : List ℕ)[j]?.getD 0
private def w6 (j : ℕ) : ℕ := ([0x8218e193824a19282461918242490864209,0xe0082490864209,0xc0483090924209,0x555515581471012a28a2a0aa828a08a820a,0x210618c461108c4211,0x214208c4211,0x8604212,0x7a01a1e847211a846210e843210a84221,0x8424222,0x7775d5d9104222,0xa024222,0xa404222,0x94082c10924241,0x7fff0812d48b422948a420d483420948242,0x44470110a28282,0x8094282,0xa048301,0xfe8218401,0x3fe8818401,0x8284402,0xa014402,0x1249c024402,0x224212544851054405,0x7ff900e04a14545051054405] : List ℕ)[j]?.getD 0
private def w7 (j : ℕ) : ℕ := ([0x89044be127848610f841e1038406,0x900e05214a450910a4409,0x22821124409,0xc01851110c4411,0x23021144411,0x30813158c523058c1211584521058412,0x9262091248412,0x2108421,0x1e8068421,0x8908421,0xa208421,0x1fffc00f20110a8422,0x20c138c8e2230c8c2218c862210c8422,0x28815c8952250887221488422,0x8c04422,0x28225705541530544117045411304441,0xfa0261b046411304441,0x280559094421908442,0x202971094423108442,0x380216945a1161458112944a11214481,0x280a5a054811a04481,0xa8044961218482,0x1558144482,0x7fff02215445411444501] : List ℕ)[j]?.getD 0
private def w8 (j : ℕ) : ℕ := ([0xa0487851e047051c045851604501,0x20c11448502,0xaa8228601,0x1fe8508601,0x3ffe90118986221818602,0x1ffe0311b086821908602,0x4008801,0x13fe8848801,0xc018801,0x8034802,0x20859104802,0x9804802,0x200dc014802,0x201c803,0x300a2814805,0x84855814d251c146051414404806,0x22062564949246490921648492064809,0x25022aa4a8928a4a0922a488920a4809,0x205224a490920a4809,0x209128a8a0a20a880a,0x809480a,0x940885120c4811,0xfff2ffe20630a4c2120a4821,0x9808821] : List ℕ)[j]?.getD 0
private def w9 (j : ℕ) : ℕ := ([0x228161a986260a982221a886220a8822,0x7a0162184841,0x8224842,0x8414842,0x8844842,0x1111c044842,0x301232a4ca13224c8122a48a12224881,0x7ffe803881a02663058812304881,0x49262412248882,0x30053208882,0x30123424d012424901,0x1fa0466404901,0xfe8308901,0x30213d08f023508d022d08b022508902,0x208974099023408902,0x8814902,0x5561053a88e823888e022a88a822888a02,0x8604a02,0x22823084c01,0x1fe821a01a3804c01,0xff82fe02fa0267004c01,0x4ff91fe8428c01,0x200d7249c827049c023248c823048c02,0x8844c02] : List ℕ)[j]?.getD 0
private def w10 (j : ℕ) : ℕ := ([0x7fe9029001,0x558115002,0x8a05002,0x5559015002,0xa105002,0xc00e0324415005,0x20a26525909612580945251094125009,0x57fd1ff8609609512540949252094125009,0x2211622980a422900a,0x2121422900a,0xaaaa809011,0x2a025085021,0x209149a926248a922241a906240a9022,0x220552894224289022,0x43fe08558894224889022,0xaaa8829041,0x8c09041,0x4929209041,0xaaaa029041,0x23014189042,0x7e8149081,0x8909081,0x22214309082,0xa045082] : List ℕ)[j]?.getD 0
private def w11 (j : ℕ) : ℕ := ([0xa2093414c051414445101,0x24064445101,0x28415c297024c293024609102,0xc00e0194c09102,0x44fe02974099025409102,0x2c024d053014905201,0x24124925201,0x1fe8309201,0x200d5809202,0xffa2127005401,0x28055c89702588960254895025089402,0xaaa20a7105c016105801,0x24066405801,0xaa8289801,0x80c5802,0x1ffec049fef,0x3e00b,0x7f810e00b,0x3e00d,0x7e013,0xfe013,0x7e019,0x2023,0xfe023] : List ℕ)[j]?.getD 0
private def w12 (j : ℕ) : ℕ := ([0xff02fe023,0xfe025,0xfe029,0xfe031,0x1ffec01a046,0x2043,0x1fe043,0x880e043,0x1fe061,0x3fe083,0x7fe083,0x8036141,0x2103,0x7fe103,0x17fe103,0x7fe121,0x1ffec02a282,0xffea01a302,0x2203,0xffe203,0x2211,0x2403,0x1ffe403,0x3ffa822] : List ℕ)[j]?.getD 0
private def w13 (j : ℕ) : ℕ := ([0x3ffa806,0x3ffa812,0x3ffac02,0x2803,0x3ffe803,0x2901,0x5557005,0x7ffb042,0x7ffb082,0x7ffb802,0x3003,0x7fff003,0x3801,0xffca030003,0x1ffcc030003,0x1ffcc810003,0x8224006,0x8504006,0x8844006,0x9804006,0xa050009,0xa810009,0xe010009,0x2492824596d64b586d60b516d44b506d40b496d24b486d20b416d04b406d00b196c64b186c60b116c44b106c40b096c24b086c20b016c04b006c00b] : List ℕ)[j]?.getD 0
private def w14 (j : ℕ) : ℕ := ([0xffe304022c00b,0x860400c,0x940400c,0xa10400c,0xa40400c,0xe00400c,0x884400e,0xd00400e,0x924a090011,0xc090011,0x8604014,0xa104014,0xc404014,0x8a041160078016,0xc090059006c019,0x890401c,0x8c0401c,0x900c01c,0x980401c,0xa00c01c,0xb010021,0x7751d54c110021,0xa11013300cc023,0xa00c024] : List ℕ)[j]?.getD 0
private def w15 (j : ℕ) : ℕ := ([0x1249c024024,0x2409c804024,0x1fe01948990260898026,0x155250442ad0a940ad02902ac0a900ac029,0x555304420a4029,0xb00432c08b012c00f002c,0x820d82c40b082c00f002c,0x248420e483100e4031,0x7fe10c2bc4ab129c4a3123c48b121c48310bc42b109c423103c40b101c4031,0xa21047110c4031,0x89050b440d00b400f0034,0x1e8058041,0xd010041,0x7fe1036cf1b346c71b1464f193464719144cf13344c7131444f113444711142cf0b342c70b1424f09342470914130c4430cf03340c7031404f01340470114030c043,0x8484044,0xa084044,0xc084044,0x1ff840e02929188460918046,0x490049,0x8610049,0xa210049,0x2304014c051,0x300619e4671196465111e447109e4271096425101e40710164051,0x808c054] : List ℕ)[j]?.getD 0
private def w16 (j : ℕ) : ℕ := ([0x840c054,0xfe8309e016804e01295ca0106f81b6067819605d816e059815602f80b601d8056,0x7c8130081,0x5549410081,0xc018081,0x7fff804122c483022c083,0x7c80d0083,0x8844084,0xa024084,0x2409c804084,0x1fff5ffe05142390860238086,0x2409c024086,0x7ffd7ffd004086,0x8851d54115041402a4089,0x2221227088c027008c,0x242426448910644091,0x26010650094,0xff8184094,0x28064ae52a902c40a1,0xc0504a312842a30a840a1,0x1ff81300a1,0x7a0160f843c10b842c107841c103840c1,0x7e80b0101,0xa030101] : List ℕ)[j]?.getD 0
private def w17 (j : ℕ) : ℕ := ([0xa018101,0xfc8250103,0x8184104,0x8844104,0x9024104,0xc00c104,0x1ffe4090618106,0x20c40c2c309042c109,0x20a40524109,0x8910111,0xc030111,0xe010111,0x808d11c44501540470114,0x1ffe20c4484121,0x4104124,0x802c124,0x8a04124,0xc00c124,0x7a0161d045410d04141,0x4ffe2144504141,0x20830550144,0x1f204c2e049810e04181,0x2085c110181,0x7e8190201] : List ℕ)[j]?.getD 0
private def w18 (j : ℕ) : ℕ := ([0x240c8250201,0x1fe8418201,0x7f208c280c203,0x5548510203,0x1554c410203,0x8144204,0x9044204,0x24110838206,0x280918586060858206,0x7ff8484206,0x861060b1824249082c209,0x2ffe121097024c087020c,0x860420c,0x920420c,0x8304214,0x5549410221,0x7ff848644108b0224,0xa204224,0x924a4106c119042c10924241,0xb0112410924241,0x1fa0463a04a811a04281,0x21412a10284,0xa0243a40c90304,0xfe8310401] : List ℕ)[j]?.getD 0
private def w19 (j : ℕ) : ℕ := ([0x3fe8890401,0x3fc8430403,0x8425be36f85bc36f05ba36e85b836e05b636d85b436d05b236c85b036c059e367859c367059a36685983660596365859436505923648590364053e34f853c34f053a34e853834e053634d853434d053234c853034c051e347851c347051a3468518346051634585143450512344851034404404,0x8244404,0x46e5191c044404,0xc204404,0x888448e12184461038406,0x20313a18e063218c061a186061218406,0x7ffd7ff90260a41124409,0x17fc4ff824454c143044c103840c,0x1111c40440c,0x23041244411,0x2281117845c115041e1070414,0x7ffe9015351494515141413504941150414,0x8218421,0x8818421,0xa410421,0xc410421,0xfff88914cb53254c3530544b5125441132c4c9130c4c1112c449110c441,0x8a10441,0x8224444,0xa204444,0xc084444,0xc204444] : List ℕ)[j]?.getD 0
private def w20 (j : ℕ) : ℕ := ([0x1ffe24412a44a1122c489120c481,0x5521441224481,0x23041284481,0xfc8230501,0x7ffe8441c847011884601,0x281119306441830604,0x3fc8850801,0x7fc9210801,0x7fc8832064600c803,0x1fc8610803,0x8184804,0x8884804,0x8c04804,0x1111c044804,0x20896018806,0x9104806,0x22843524d093124c0925249092124809,0x228464c591160c581124c491120c4811,0x20c4388ce21308cc21288ca21208c821,0x5553044288ca21208c821,0x8a10c21208c821,0x904492420b882c2098824,0xfa02c7305c4163058413304c412304841,0x300c3104841] : List ℕ)[j]?.getD 0
private def w21 (j : ℕ) : ℕ := ([0x3014320cc81220c881,0xc084884,0x3ffe8059050901,0x124988249242418904,0x8304904,0x7f20a4380ce01280ca01,0x1fa0642a04a01,0x30212c58b062858a142818a04,0x20612818a04,0x25012818a04,0x1fe8131c013804c01,0x3fe8910c01,0x3fc8c11001,0xffe9019001,0xffea031001,0xffea111001,0xf2034590d603510d403490d203410d003,0xffc2ff220c8231003,0xffc9031003,0x802d004,0x8065004,0x840d004,0xb005004,0x1fffc00e22146191064219006] : List ℕ)[j]?.getD 0
private def w22 (j : ℕ) : ℕ := ([0x5556504416d059414d051406d019404d011,0x90192714945231484511141c505140c5011,0x9811011,0x1fffc00e30143f90fc43d90f443790dc43590d442f90bc42d109e427109441f907c41d9074417905c415905440f903c40d101e4071014,0x28144285021,0x3e8099041,0x8611041,0x24244245081,0xfa02c53054814305081,0x249290453054814305081,0x8425084,0x2498825084,0x30038285104,0xa805104,0x1fffc00e1067b05e817905e016b05a816905a015b0568159056014b052814905201,0x1fe84320348451201,0x24094a11204,0x22059105204,0x7fa0865da574958055695525401,0x3fe8431401,0x92620954515045051404,0x1ffa4846c45801,0x7fe8819801,0x7fe9811801] : List ℕ)[j]?.getD 0
private def w23 (j : ℕ) : ℕ := ([0x1fff6ffe30163918c4629188461918446091804,0x22116211804,0x3fe085,0x1ffe085,0x3ffa80c8432114,0x556105,0xffe205,0x1ffe205,0x1ffa424,0x1ffcc032424,0x3ff2814,0x3ffe805,0x7ffb024,0x7ffb006,0x7ff2034a840003,0x1ff8a060003,0x3f888c0005,0x3fe24c09140005,0x5509440005,0xff8a440005,0x1f88460007,0x7f88860007,0x1ff8c060007,0x7fc28308c40009] : List ℕ)[j]?.getD 0
private def w24 (j : ℕ) : ℕ := ([0xff090c0009,0x1ff0a0c0009,0x1ff0a140009,0x7c2190003c00b,0x1fc2250003c00b,0xfc2250402c00b,0x1ff0a44000b,0x550944020d003c00d,0x7fc3030003c00d,0x3090093420f013400d,0x104012,0x124012,0x8214012,0x28098824012,0xc204012,0x880c014,0x22210078016,0xa404018,0xb004018,0x108401c,0x830401c,0x60021,0x540021,0x4929048021] : List ℕ)[j]?.getD 0
private def w25 (j : ℕ) : ℕ := ([0x5521143a8ce23328cc232a8ca23228c8231a8c623128c4230a8c223028c023,0x5543410208c023,0x3090309cc25209c825109c425009c025,0x281218944250894025,0x7fe1900894025,0x155241440a4029,0x28098824030,0x9104030,0xc404030,0x7fe10940c8032,0x244100f0034,0x8214038,0x8304038,0x840c038,0xa014038,0xc00c038,0x810c03c,0x60041,0xc0c0041,0xc048041,0x3ffe8054bb52e54b352c549b5265493524543b50e543350c541b506541350453448d103048c100bb42e50b342c509b4265093424503b40e503340c501b40650134045,0x2890451504d41141450134045,0x55574100514045,0xb040049] : List ℕ)[j]?.getD 0
private def w26 (j : ℕ) : ℕ := ([0xc840049,0x808c050,0x8484050,0x900c050,0x1084054,0x8884054,0xa204054,0xc084054,0x821485a21600780168058,0x260121600780168058,0x1fe01a6195861419506121948610194061,0x7a01651850611184061,0x9024070,0xa804070,0xc804070,0xc00c070,0xc204070,0x218141d087401f0074,0x820c078,0x55d9556c050081,0xe040081,0x1e2058720d883520d083320c883120c083,0x28120614085,0xe040089] : List ℕ)[j]?.getD 0
private def w27 (j : ℕ) : ℕ := ([0xf802c090,0x810c090,0x8484090,0xe004090,0x8504092,0x9024092,0x155251042a50a102a40a1,0x1e80580a1,0x94040f002d00b0,0x8814cb022c04b003c00b0,0x788160101,0x3fa0328340101,0xc060101,0x3c20b0041c103,0x3e20980c0c103,0x3e20984414105,0x2498904110,0x880c110,0xa084110,0xd004110,0x7fe1038184112,0x888419606501540458114,0x7f210c3f9cfe53d94de73794d652f9cbe52f1cbc52d94b4524547e71f94765179c5e515943e70f943c70f143650d141e707941c707141650514115,0x28900494121] : List ℕ)[j]?.getD 0
private def w28 (j : ℕ) : ℕ := ([0x55570142f84bc12d84b4127849c125849410f843c10d8434107841c10584141,0xfa0166f05b4167059414f0534147051412f04b4127049410f043410704141,0x9204150,0x220307c01d006c0190,0x3fa0328340201,0x1554c140201,0x1f88460203,0x7e2130181c605081c205,0x1f084c0205,0x1542510082c209,0x20438034210,0x808c210,0x820c210,0xa024210,0xa104210,0x1ffe0894850214,0xa1402290894221,0x28120924241,0xa04964149252411904241,0x24092940250,0x28184a04281,0x1554c140281,0x82174010fc03d00ec03900bc02d00ac0290,0xffe1412a40290] : List ℕ)[j]?.getD 0
private def w29 (j : ℕ) : ℕ := ([0x28145e057014e053011e047010e04301,0xfc8250f012c04301,0x1ffe0850d40310,0x8304310,0x3c80d0401,0x1548450401,0x7f2118180c403,0x3f88c40403,0xfe2230701dc05501d405301cc05101c405,0x3f088c0409,0x22038034410,0x8304410,0x1249c024410,0x249890449210c8412,0x20611248412,0xc048421,0x7ff1ff4e0406251814425,0x7ff900e08910d0430,0x7c8190a0110d8434,0x820c55011d04701150450,0x7c8160481,0x8424490,0x2045c804490,0xfe8148501] : List ℕ)[j]?.getD 0
private def w30 (j : ℕ) : ℕ := ([0x220955415101448510,0x1ffe40382145581460510,0xf882c0601,0x7f203484c0601,0x7f88940801,0x1ffa03490c0801,0x1550d040801,0xff2218300c803,0xff2214600c803,0x1fc2610203c80d201c805,0x1fe2418201c805,0x1fc2610603d80d602d809203c80d202c809,0x1f08340809,0x810c810,0x8284810,0xc084810,0x94048d22248812,0x8484c922248812,0x30092a58a942858a1422588942058814,0x2601255091c24508542070814,0xc00f0097ff9fde7bf9ede24d091420d0814,0x212160698182068818,0x1e8068821,0x218120e0830] : List ℕ)[j]?.getD 0
private def w31 (j : ℕ) : ℕ := ([0xfff2ffe21227049412304841,0x1fa0522a04881,0x280381849902250890,0x1fff80c7030261c985260c981241c905240c901,0x3f20987c0db033404901,0x20252540910,0x1552450688da21680da01288ca21280ca01,0x8224a10,0xffa0328940c01,0x49270093240c10,0xfff900e0433440c10,0x1ffa0469051001,0x3ffa01a9061001,0xff0a0c1001,0xff8a141001,0x3ffa032a241001,0x1ff2214600d003,0x3ff28188461003,0xff8a141003,0x3ff2034a841003,0x3fc2c10401d005,0xff8a141005,0x4ffe21261258094125009,0x80a5010] : List ℕ)[j]?.getD 0
private def w32 (j : ℕ) : ℕ := ([0x8115010,0x8485010,0x8605010,0x2498825010,0x8a05010,0x804e4414a69012,0xa085012,0x1fffc00e12149512144151014,0x222141710584071018,0x154245062a58a160a582142a50a140a5021,0x23105085021,0x208940d1030,0x3c80d1041,0x3e80c9041,0x8a41041,0x5549441081,0x20434e412904641090,0x2a015241090,0x3c20d04c0d301440d101,0x1f203456055014605101,0xfa0326405101,0x8815110,0x9015110,0x900d110] : List ℕ)[j]?.getD 0
private def w33 (j : ℕ) : ℕ := ([0xa025110,0x49290493094c052494825201,0xfe8149a015805201,0x8095b5069413504941210,0x7e2190701dc05700dc01501d405500d401,0x3fe8851401,0x7fc80d2610600d801,0x7fe90320348641801,0x1ffa4068449801,0x7f810e013,0xfe019,0x7f810e019,0x1ffe403840e031,0x156051,0x556051,0x7fe103810e051,0x7fc9032094,0x7fe089,0x3fe091,0x7fa112,0xffa212,0xffe211,0x1fffc00e211,0xffc8132414] : List ℕ)[j]?.getD 0
private def w34 (j : ℕ) : ℕ := ([0x1ffa418,0x1ffe5ffa418,0x1fff5ffe409,0x3ffe811,0x7ffe811,0x1ffcc813014,0x7ffb090,0x7ffb210,0x7fc9090003,0x3fe2068a180003,0x7ff2064c280003,0x7ff2064c480003,0x7f890c0006,0x7f890a0006,0x1ff8a0c0006,0x1ff0d080006,0x7fe2068e080006,0x1ff8c0c0006,0x3fc286062a18a02ea0ba02280007,0xfe0a180007,0x7fe1fe8c280007,0xff090c000a,0xaa0a28000a,0x1fe0c48000a] : List ℕ)[j]?.getD 0
private def w35 (j : ℕ) : ℕ := ([0x7f0928180b402c80b003c00b,0x7fc3060003c00b,0x7f0928000e,0xfe0b08000e,0x1ff0c18000e,0x1fe0c88000e,0x7e09480012,0xfe0b080012,0x7f83420007c01b005c013,0xff8284016,0xa18041b106801e006c01a,0x8448021,0x9108021,0x408024,0x9408024,0xc048024,0xc408024,0x3ff880e28200b4025,0x3ffe81200b4025,0xa408028,0xc208028,0xd008028,0x281216a452912a442906a412902a4029,0x810c1ac04b00ac00f002c] : List ℕ)[j]?.getD 0
private def w36 (j : ℕ) : ℕ := ([0x3fe884802c,0xa018030,0xb008030,0xfffa00e80a0cc423104c4031,0x304204c4031,0xc4082f40af02b409d023403f00f402f00b401d0034,0x1ff8508034,0x8118038,0x8908038,0xa808038,0xc018038,0xe008038,0x924a090042,0xaa8a880042,0xffe2211118046,0x2a82a20413d04e412d04a013c04e012c04a,0x3ffa04ab0800de03680ce032805e013804a,0x24928245b2964a532944a4b2924a432904a1b2864a132844a0b2824a032804a,0x1ffa424212804a,0x2aa28281148052,0x8218060,0x4929048060,0xa048060,0xc028060] : List ℕ)[j]?.getD 0
private def w37 (j : ℕ) : ℕ := ([0xc00c060,0x3012318496121844610584061,0xffa2120194064,0x1fe0134d9126445910640d902640590064,0x208325a016801e0068,0xa0197e95de57695be56e959e566957a556953a54690fe03e80de03680be02e809e026807a016803a0068,0x840c070,0x9028070,0x9408070,0x9808070,0x7c80b0082,0x80a4082,0x80c4082,0xc0c0082,0x1ffe22102780960238086,0x7fe0294218086,0xff820e025222808a,0x490092,0x8884092,0xc084092,0x91080a0,0xc0280a0,0xc8080a0,0x810c0a8] : List ℕ)[j]?.getD 0
private def w38 (j : ℕ) : ℕ := ([0x880c0a8,0xa4080a8,0x90190b842c00f002e00b0,0x7fa130030c0c2,0x3fe02947491c243490c207481c203480c2,0xc0904d203480c2,0x3ff0bfe03123080c2,0x84180e0,0x8c080e0,0xa8080e0,0xc0180e0,0x209424080f0,0x2080102,0x80a4102,0xfc8290102,0x1f2034260c903060c103,0x1fff7fef0281c0c5030c0c103,0x1e20680c1c306041c106,0x3c20b034189061418106,0xffa2604418106,0x7fff021053814a043810a,0x7fe0a13438d0a243890a143850a043810a,0xfff2ffe0a16549912454911225489120548112,0x1e8058120] : List ℕ)[j]?.getD 0
private def w39 (j : ℕ) : ℕ := ([0x9018120,0xc208120,0xffe0865c855214c851211c845210c84121,0x4929048124,0x4929208124,0x7ff90a0142,0x300a15c01f005c0160,0x1ffa4602608182,0xd008be82ee0bb02ea0ba027a09b826c09a826803e80ee03b00ea03a007e01e806e01b006a01a0,0x1f884a060608181a0,0x7c80d0202,0xf082c0202,0x1f08680202,0x1f2064580d203180c203,0x1e08580203,0x1f084c020a,0x38200b482920948212,0x9028220,0xc048220,0xc108220,0x21821884221,0x8148221,0xfffa01a2068308224,0x840c2a809e026808e0228] : List ℕ)[j]?.getD 0
private def w40 (j : ℕ) : ℕ := ([0x3030093c24e092c24a091c246090c242,0x900c3e00dc03600bc02e009c0260,0xffe0612e18b822a18a820e183820a18282,0x85082a0,0xa00c2a0,0xc0182a0,0x1e20684e193824c193020e183820c18302,0x3ff8284302,0x900c3e00ec03a00dc03600cc0320,0xffa0465cc17204cc13201cc07200cc0320,0x3fe841a0521e807200e80320,0xff210c8190402,0x3f888c0402,0x3fc8890402,0x7c2130180c403,0x3f08c80403,0xfe2188101c406,0xfc2230101c406,0x3e0898040f103840a,0x7fff0243668d1a3448c9a3068c12166851a144849a1068412,0xfff8884412,0x1f8068420,0x8128420,0xa028420] : List ℕ)[j]?.getD 0
private def w41 (j : ℕ) : ℕ := ([0xc028421,0xaa0a280442,0xc0907821a085821248482,0x3e2068341cd033408507140c502,0x1ffe1211908602,0xa2087241c806241884620,0xfc8290802,0x1e08580802,0x7e09180802,0x1fe20689280802,0x1fc24a0203c80b201c803,0x1e2068241c903201c803,0x1fe20689180806,0x1fc24a0203c80e202c80a,0xfc2230203880a,0x24242a48a1a28488922068812,0x2203804c820,0x810c820,0x8818820,0x248220c4821,0x25022aa0a2823e087820e0828,0xffea01a30222a0828,0xfffa01a20621e087020e0830,0x98088f021c0830] : List ℕ)[j]?.getD 0
private def w42 (j : ℕ) : ℕ := ([0x2a888a0842,0x90c0842,0xc084842,0xf802c920,0x8a08920,0xc108920,0x3e20b03c0cf02380ce022c0cb02280ca02,0xf202c7d09f027909e026d09b026909a023d08f023908e022d08b022908a02,0xaaa8228a20,0x3ffe8068428a20,0x7e2128300cc02,0xf20343308c823108c02,0x3ff20649481002,0x7e09881002,0x3fe2818a0a1002,0xff8a0c1002,0x7821a0406d013402d003,0x3ff20649481003,0xffc9091003,0x3ff2064b081003,0x3f888620c8401d006,0xfe0948100a,0x1f804d020,0x8119020] : List ℕ)[j]?.getD 0
private def w43 (j : ℕ) : ℕ := ([0x820d020,0x230261f586d41f506d40e1028,0x214240e1028,0x810d028,0xc01a04644c1030,0x1fffc01a10a52c14a042c10a0,0xf202c6c0d102,0x221264919204491120,0x1ffea209120,0x7f21285809202,0x1fc8291202,0x28124c81220,0x782160502d40a500d402,0x3e20b07019c025019402,0x7fff0068449420,0x7fc8192620600d802,0x7fc90a1b576d59b536d1db17695da56694da47685d802,0x1f884c1802,0x810d820,0xfe821a032,0x1fa062,0x2aa0a2,0xaaa0a2,0x7f2128] : List ℕ)[j]?.getD 0
private def w44 (j : ℕ) : ℕ := ([0x7fa122,0x7fe122,0xaa2228,0xaaa20a,0xf82320,0xff2224,0x1fc2620,0x1ffa422,0x3ffa422,0x2aaa822,0xffea01a822,0x7ff3028,0x7ff3024,0x3022,0x7ffb022,0x88011,0x1e08680011,0x3e08c80011,0x2068d080011,0x3f826206891a202d90b602c90b202990a242880012,0x7e09880012,0x1fe0e080012,0xff8290013,0x2aa8288014] : List ℕ)[j]?.getD 0
private def w45 (j : ℕ) : ℕ := ([0x8186860a280014,0xfe0a180014,0x1fe0c180014,0x1fe0c280014,0x2aa88a0015,0x3e08c80015,0xaaaa088015,0x1fe0c880015,0x2480018,0x7e09480018,0xaa0a880018,0xfe0a180018,0xa084018,0x1fe0620074019,0x7f83060007801a,0x7f818401a,0x8285be03f80be0a28001c,0x7f88fe2a18001c,0x1fe0c28001c,0xc08401c,0xa060021,0xa048021,0x1554d040021,0xc048021] : List ℕ)[j]?.getD 0
private def w46 (j : ℕ) : ℕ := ([0xa440022,0xc060022,0x554251008bc22300bc023,0xfff3fcec10058c123018c023,0x55430502a8ca23228c8230a8c223028c023,0x444024,0x5509440024,0xa044024,0x7fe01a149446510941250194025,0x444028,0x4929048028,0x9840028,0xb040028,0xa050028,0x55530142aacaa928aca2922ac8a920ac8290aac2a908ac22902ac0a900ac029,0x1ffe019894251000ac029,0x1ffe21201b406900b4029,0x555904402a,0xa14002a,0x5556051d04002a,0xc84002a,0xe04002a,0x3fa0d000b802c,0x1fe844802c] : List ℕ)[j]?.getD 0
private def w47 (j : ℕ) : ℕ := ([0x280050,0xa80050,0x9880050,0xaa8a0a0155054c151014c051,0x1fe806a128214c852014c052,0x7fe12143590d2415905203580d20158052,0x3fa0a40168052,0x1fe0290548052,0xfe80b0052,0x7f8094052,0x2aa88a0054,0x9880054,0xaaaa088054,0x1fa0261160058,0x8844060,0xc240060,0xe040060,0xc048060,0xffe290218c861018c061,0xffa21407a81e205a816203a80e201a8062,0x3fe0190b8826207881620388062,0xff8064ae229888620b882620388062,0x3f209849910640990064,0xfe8068064] : List ℕ)[j]?.getD 0
private def w48 (j : ℕ) : ℕ := ([0xff231033b8cec33a8ce831b8c6c31a8c6823b88ec23a88e821b886c21a886813b84ec13a84e811b846c11a846803b80ec03a80e801b806c01a8068,0x7e219021a0068,0x9480090,0xd080090,0xe080090,0x880092,0xb080092,0xc880092,0x3fe083808c094,0x1f804c0a0,0x15484500a0,0x1111c0440a0,0xc0480a0,0x3ffe8184a850a10a840a1,0x321002a80a2,0x7fa1121ab06a412b04a40ab02a402b00a4,0xa1400a8,0x5556051c1400a8,0x3c00b0,0x7fa1223b60ed03360cd02b60ad023608d01b606d013604d00b602d003600d0,0x3fa02c1b404d00b400d0,0x20400e0,0x1f80640e0,0x2080110] : List ℕ)[j]?.getD 0
private def w49 (j : ℕ) : ℕ := ([0x2a888a0110,0x9090110,0xaaaa088110,0x7fe0a10548112,0x7fa0684448112,0xc88091524501540454114,0xfe2260247891c2468918047811c0468118,0x1fc8290118,0xe08051c055011e,0x840120,0x1f804c120,0x28038064120,0x8848120,0xc050120,0x3ff803621415845210584121,0x7fe0914c8912a448832204a8122,0x8244124,0xc240124,0xff229064b192844b112824b092804b0128,0x7f20942ca09280ca0128,0xc090150,0xc088150,0x7f209465811602580160,0xff2224574d5d257455d0564d5925645590474d1d247451d0464d1924645190174c5d217445d0164c5921644590074c1d207441d0064c1920644190] : List ℕ)[j]?.getD 0
private def w50 (j : ℕ) : ℕ := ([0x7f20645e415904e411901e405900e40190,0xb0401e006a81a8068c1a206841a0,0x7e205866859a046851a026849a006841a0,0x7f204c6e89ba066899a04e893a046891a02e88ba026889a00e883a006881a0,0x1e20687f7dddf6f7d7df3f7c1de,0x80a4210,0x90a0210,0xc480210,0x7ffb0282858a120858212,0xffa0648680212,0xffa12209542540854214,0x1fe24a00870218,0x3ff880e0253960e182960a1819606180960218,0xffa2068188218,0x8244220,0x5559050220,0x15559044220,0xa140220,0xa440220,0x5543050088c221,0x1554c050222,0xc060222,0xffa1121ab06a418b06240ab02a408b0224,0xff21182890224] : List ℕ)[j]?.getD 0
private def w51 (j : ℕ) : ℕ := ([0x15484502a808a8228,0x28500aa0228,0x55434100aa022b08a8229,0xffa1220b542d40b442d009542540944250,0x3ffa4226d41a504d412502d40a500d40250,0xfc21601a4c6921a446900a4c2920a44290,0xffe1217b51ed07a51e906b51ad06a51a905b516d05a516904b512d04a512903b50ed03a50e902b50ad02a50a901b506d01a506900b502d00a50290,0x55490502a0,0x1111c0442a0,0x1555c0502a0,0x1550d0402aa,0xffe0293d50f503c50f102d50b502c50b101d507501c507100d503500c50310,0x1fc24a04d513504c513100d503500c50310,0xff20982c80320,0x3e08c80410,0x924a090410,0xaaaa0a0410,0xc180410,0x3e0898041f107841c1054414,0x7ff900e1217179c5c7159c547079c1c7059c14517945c5159454507941c50594143178c5c3158c543078c1c3058c14117845c1158454107841c1058414,0x1ff20688980414,0x7fe818a3203064c181064418,0x7fe8890418,0x1f8064420] : List ℕ)[j]?.getD 0
private def w52 (j : ℕ) : ℕ := ([0x1558450420,0xa044420,0x1e8058421,0x8848421,0xa840421,0xc840421,0x3ffaa1010ac42a108c422,0x7fe80ca2505088422,0x7fc80d225010b442c1094424,0x1ffe21111984641098424,0x7fc8a405241190424,0x7ffb09010ac42a10a4428,0x1ff225012b44ac12a44a810b442c10a4428,0x1fe225012a0428,0x1fe231012a0428,0x20d05d557545d4575059456505155454514545020807551d5075019404551150450,0xc09065819405501160450,0x7fc80d23101188460,0x7fe80ca3101188460,0x1ff20348c40460,0x2480490,0x8484490,0xc090490,0x7ff28141b886e01a886a013884e012884a0] : List ℕ)[j]?.getD 0
private def w53 (j : ℕ) : ℕ := ([0x1fc225012a04a0,0xaa8a0a151454405541450510,0x1ffe21135a8d683588d6034a8d283488d20158856014a85281488520,0x1ffe80cb0901490520,0x7ff28145c815201c80520,0x1ffe1213850e101850610,0x3e08980810,0x1fff80670282c54b112854a1124549112054811,0x1fff80c72202054811,0xc180811,0xffe9090812,0xffc80d24a021548542054814,0x8484814,0xffe9088814,0x7fe26202460818,0x30213060818,0x8844820,0x4929048820,0x124a4122594961249492121948612094821,0x7fff0122284821,0x3ffa8128940822,0x124a4122490824,0xffe806a61024b092820b0828,0x3fe261060a0828] : List ℕ)[j]?.getD 0
private def w54 (j : ℕ) : ℕ := ([0xffc80d26206545950614585025449502144850,0x7fe30a025489502148850,0xffc9880956255095225408562150850,0xffc80d26102790860,0xff89060860,0xff890a1896625189022588942248890,0x3ffe0612248890,0x7fe31202260890,0x20292a40890,0x558144aa026a09a022a08a0,0x3ff24242c4cb122c44b10244c9122444910,0x7ff30243d4cf13354cd132d40b102540910,0x1f804c920,0x8844920,0xc060920,0x7fe31202968a582948a502868a182848a10,0x7fe31202868a182848a10,0x155581474102a80a20,0x30223c44f103844e103444d103044c10,0x7fe32103090c20,0xffc8860c20,0x1e08581010,0xfe0b081010,0xaa0a2811114055011] : List ℕ)[j]?.getD 0
private def w55 (j : ℕ) : ℕ := ([0xaaaa0891114055011,0x1f82460607981a604901e4069012,0x2061647191844711184071018,0x1e8059020,0x5549051020,0x1fff80c6a104285021,0x5549141021,0x1ff2a24106240a9022,0x1fffc04a61040a9022,0x55581465104889022,0x7ffe81144b112440b1024,0x7ffe81240b1024,0x154245042b90ac42a90a840b902c40a9028,0x1ffec01a42265559546545950615585461458504555154454515041550544145050,0x7ff28184381060,0x7ffa8124d812604581060,0x24928244245090,0x7ffa81243b10e843910e042b10a842910a0,0x7ff281443810a0,0x8095110,0x8885110,0xaa8a881110,0x1ff0c0c26104485120,0x8095210] : List ℕ)[j]?.getD 0
private def w56 (j : ℕ) : ℕ := ([0x7ff2034b041220,0x1ffc80d2860507941c506941850594145049410,0x558145c287081420,0x1558145420,0x8285810,0x1fff9089810,0x7a01a7481c206481820,0x7ffdbff8845820,0xf202c,0x1fa026,0xfa032,0x1fa032,0x1f2058,0x1e2068,0x3f2068,0x1f2064,0x1fa052,0x3fa062,0x3e20d0,0x3e2098,0x3f2098,0x3f2094,0x7c2130,0x7f2130] : List ℕ)[j]?.getD 0
private def w57 (j : ℕ) : ℕ := ([0x7c2190,0x7e2118,0x7e2128,0xfc2230,0xfe2218,0x1fc2430,0x7fc80d2430,0x7fc3030,0xff20648980003,0x1ffca110003,0x7fe2068c180003,0x7ff2064c180003,0x3f08940005,0xff8a140005,0x7fe20c8a500007,0x3fe20c8a900007,0x7fe2068a180007,0x7fe1fe8c180007,0x3f08940009,0x1fc20d09900009,0xff0a140009,0x7fc20d0e100009,0x802cff0a9000bb003c00b,0x20437fc2a4012fc4bb12bc4ab10fc43b02ec00b] : List ℕ)[j]?.getD 0
private def w58 (j : ℕ) : ℕ := ([0xfc225076bddab702d9af66ad80b56bd5ab502d1af46ad00b36bcdab302c9af26ac80b16bc5ab102c1af06ac00b,0x7e08d0081d203401d003c00d,0x1ff083430c0003c00d,0x7e0990081d203401f007400d,0x3fc20d0a90000d,0x1fe0a500011,0xfe0b100011,0x1fe0c300011,0x7f83840005c013,0x3e08d00015,0x7e09180015,0xfc0a500015,0x1fe0c300015,0x7821604875219407501908742190074019,0x1fc0a500021,0x1540c500021,0x1550c140021,0x1fc0c300021,0x1ffe24260f583560b582540f503540b502520f483520b482500f403500b4025,0x7f02a4000d4025,0x15424506aa5a2962a58294aa522942a50292aa4a2922a48290aa422902a4029,0x7f0384000fc03d00ec03900dc03500cc031,0x3f02c4040d503100d4031,0x404042] : List ℕ)[j]?.getD 0
private def w59 (j : ℕ) : ℕ := ([0x8604042,0x9024042,0xd004042,0x8224044,0x9024044,0x9204044,0xa024044,0xa404044,0x3fe04c7b1dec5791de45731dcc5711dc456b1dac5691da45631d8c5611d8455f1d7c55d1d7455b1d6c5591d645571d5c5551d545531d4c5511d4454f1d3c54d1d3454b1d2c5491d245471d1c5451d145431d0c5411d0453f1cfc53d1cf453b1cec5391ce45371cdc5351cd45331ccc5311cc452f1cbc52d1cb452b1cac5291ca45271c9c5251c945231c8c5211c8451f1c7c51d1c7451b1c6c5191c645171c5c5151c545131c4c5111c4450f1c3c50d1c3450b1c2c5091c245071c1c5051c145031c0c5011c045,0x1ffe2113138c46213884611384460138046,0x1fe0310518046,0x808c048,0xc00c048,0xc084048,0x7fe18121a884a01a804a,0x1ffe205032804a,0x1ff824404a,0x8c04050,0xa084050,0x288101f807a01d8072017805a0158052,0x9204054,0x9405b8f6e35b8b6e25b876e15b836e05b0f6c35b0b6c25b076c15b036c0598f663598b66259876615983660590f643590b64259076415903640538f4e3538b4e253874e153834e0530f4c3530b4c253074c153034c0518f463518b46251874615183460510f443510b442510744151034404060,0x8414060,0xa404060] : List ℕ)[j]?.getD 0
private def w60 (j : ℕ) : ℕ := ([0x3fe0852188062,0xa20407c01d807401b806c0198064,0xa20446a11a007801a8068,0x9025c075004bee2df8b6e2bf8aee29f8a6e27b896e23b886e0fe03e80de03680be02e809e026807a016803a0068,0x820c070,0x8a04070,0xa024070,0xa204070,0x1550d100081,0xc108081,0x5553050220c083,0x5553044222c889022c089,0x304212344890234089,0x550314022348890234089,0x155214402a4089,0x15424500a8c2a1028c0a1,0x220380a40c0,0x84240c0,0xa0440c0,0xb0040c0,0xffe30123388ca23188c203380ca03180c2,0x7ffd7ff900e1050ba82e20b282c203a80e203280c2,0xa8041f007400d0,0x84140e0] : List ℕ)[j]?.getD 0
private def w61 (j : ℕ) : ℕ := ([0x84240e0,0x880c0e0,0xa0140e0,0xc8040f0,0x140101,0x300101,0xfe8188101,0xfc8310101,0x1f204c060c103,0x788160103,0x7ff900e0c24c6530944651090c643090464109,0x1110111,0x2108111,0x8214140,0x9804140,0xa084140,0xb004140,0x2c010550144,0x8224150,0x8814150,0x8a04150,0x900c150,0xa804150,0x8284154] : List ℕ)[j]?.getD 0
private def w62 (j : ℕ) : ℕ := ([0x2a010780160,0xa04436a0da03620d801e005a8168,0xf80347701d805700dc03600780170,0x7fe0466645981464518126449810644181,0x1f20640e04181,0x1e206866051812604181,0x88841c0,0x90141c0,0x3e00b55805600dc01e0,0x7f210c8190201,0xfc8310201,0x1f08580201,0x7e2148681da03481d203281ca03081c203,0x3e20c8581d605481d205181c605081c205,0x7e20c8581d605481d205181c605081c205,0x55430502a3ca8d2a2ca89283ca0d282ca090a3c28d0a2c289083c20d082c209,0x3c20d0683da0d682da09483d20d482d209283ca0d282ca09083c20d082c209,0x80a68600a24209,0x5548510fbf3edcfaf3e9cf3f3cdcf2f3c9c221,0x2803804c240,0x8484240,0x1111c044240,0x1ffe2038244242,0x2c010ff03ec0f703cc09d02640950244] : List ℕ)[j]?.getD 0
private def w63 (j : ℕ) : ℕ := ([0x94059a766959a366859876615983660592764959236485907641590364051a746951a34685187461518346051274495123448510744151034404248,0x8484248,0x9204248,0x1f8065a604980a600f80260,0x17d5c0143f00f403700bc02e00b40270,0x1e20584e153814a152810e143810a14281,0x2203808d2c44b003c00b102c0,0xc0843c00b602d00b202c0,0x3fa0c25c053011c04301,0x38010f003520d40340,0x28038425ffa7fddff37bfdefb6fddbf36bfdafb5e8d6ab4e8cffe3fe8ff73fcceff3becbf72fccaff2bec85421407a31aac3a3,0xffa1068118401,0xffa1068188401,0x3fe8908401,0xf022c0101c403,0x3f881a2260300c403,0xfc8320403,0xf0234010fc43d10dc43510bc42d109c425107c41d105c415103c40d101c405,0xfe20c88d00405,0x3c20d0382ce09302cc09182c609102c409,0xfffa12051714545131444431105c415104c411,0x3c08b00421,0x3c08d00421,0x2803804c440] : List ℕ)[j]?.getD 0
private def w64 (j : ℕ) : ℕ := ([0x3f8094440,0x8424440,0x8844440,0x888455013604d011704581150450,0x7c81615815204481,0x7881a0481,0xa0847c01b586c017585c013584c0,0xa0456c057014c01f006c017004c0,0x5557044344cd11340cd01144c511140c501,0x3e2058740dd01540d501140c501,0xfe8188501,0x3f8094540,0x8244540,0xc804540,0x7fe901a1068148801,0x1fc20d09300801,0x1f02340201c803,0x1fe2448600c803,0x1f88520803,0x1ff20c49900803,0x1f08581a07601d805281ca05201c805,0x7f88940805,0x1f82460203c809,0x5548510821] : List ℕ)[j]?.getD 0
private def w65 (j : ℕ) : ℕ := ([0x7c09300821,0x2403804c840,0x880c840,0x1111c404840,0x80a4842,0x8484842,0x7fff0813920c482920848,0x200d9044848,0x555304422ac8a9228c8a1222c889220c881,0x5553050220c881,0x1fffa00e1033320cc023208c0,0xfe0313f00ec03700cc02f00ac027008c0,0x7ffe48190448c0,0x1548510a01,0xfe2148701cc01,0x3ffa8068119001,0x3ffa4068509001,0xffe9109001,0x3ffa0c2a301001,0xffca111001,0x1ff20649181003,0xffca111003,0x1fe2448465d195401d005,0x20853fc28c044d5005] : List ℕ)[j]?.getD 0
private def w66 (j : ℕ) : ℕ := ([0x3fc20d0a301009,0x3f82860405d015404d011,0x552144708dc21608d821508d421408d021,0x1f02640608d821408d021,0x3f8095040,0x820d040,0x8245040,0x8885040,0x9045040,0xb005040,0x7ffe90141990624119042,0x55564114b312c4493124443310c44131044,0x300984152484129048,0x808d2484161048,0xc00e1034921048,0x55565014bf92fc4be92f84bd92f44bc92f04b792dc4b692d84b592d44b492d049f927c49e927849d927449c9270497925c49692584959254494925043f90fc43e90f843d90f443c90f043790dc43690d843590d443490d041f907c41e907841d907441c9070417905c416905841590544149050,0x1fa0465e0568156054814e052814605081,0x1fa04a5e0568156054814e052814605081,0x1fff80c68505e0568156054814e052814605081,0x5509141081,0xc00e12149210c8,0x24424445101,0x3f80a55404f013404701140,0x808d9405501140] : List ℕ)[j]?.getD 0
private def w67 (j : ℕ) : ℕ := ([0x1bff4ffe2115501140,0x7e2148581d605580d601481d205480d201,0x1fc84320645805201,0x1fc8311201,0x1f8065240,0x8215240,0x8425240,0xff2244700dc01500d401,0x1fe841a0467cc5e0174c5c015cc560154c5401,0x22815551440,0x7f083422c0600d801,0x1fc24606025801,0x7fc8911801,0x7ff880e0438036045,0x1555c016045,0x7ff880e0438036051,0xff204c,0x1ff840e043,0x3fe061,0x3ff840e061,0x3fe0c1,0x7fe0c1,0x7ff880e0c1,0x1ffa142] : List ℕ)[j]?.getD 0
private def w68 (j : ℕ) : ℕ := ([0x1556441,0x1fe2448,0x1ff2448,0x1ffa442,0x7ffa442,0x3ff2850,0xffe3fea848,0x3ff2848,0x3ff2844,0x3ffe841,0x7ffe841,0x4927048,0x1ffcc813044,0x1ffec01b044,0x5548510021,0xfc0a900021,0x1fc0e100021,0x1558504022,0x3c08b00022,0x7c09900022,0x8911fc07735dcc7715dc45f657d85f457d05f257c85f057c057355cc57155c4d100022,0x7f030c000fc03b00dc03300bc02b009c023,0x55530441eec7b31cec73316ec5b314ec5330aac2a308ac22302ac0a300ac023,0x124024] : List ℕ)[j]?.getD 0
private def w69 (j : ℕ) : ℕ := ([0x1540c500024,0x1550c500024,0x1fc0e100024,0x1ffe44200f403500b4025,0x1fff830b0c000f403500b4025,0x7fff04200f403500b4025,0x3ffe8505295425429502512944250294025,0x7f030c000f803600b8026,0x3ff880e0c100d8026,0xffa14800d8026,0x1548510028,0x5558504028,0xa110028,0x1554c140028,0x1fc0e100028,0x3f0294000f403900b4029,0x1fe05208a4029,0x550914002a,0x555910402a,0x5556141d10002a,0x20c1e10002a,0x7f030c000f002c,0x1fa0524ab122c42b102c0ab022c02b002c,0x1fe850802c] : List ℕ)[j]?.getD 0
private def w70 (j : ℕ) : ℕ := ([0x124030,0x810c030,0x12498904030,0x1248c120030,0x3fe0c200f403900d4031,0x7fe14208e423100e4031,0x7fe04a54c543144c503114c443104c4031,0x7ffe84444c503104c4031,0xffa0c200d4034,0xffa24246d113442d103406d013402d0034,0x700038,0x7c09300038,0x7c09900038,0x1080041,0x3e8098041,0xb080041,0xc090041,0xaa8a0a0042,0xe080042,0xc0a0042,0x8284044,0xaa0a88104d41140550134045,0x3fe0292118046,0x9088048] : List ℕ)[j]?.getD 0
private def w71 (j : ℕ) : ℕ := ([0xaa0a880048,0xe080048,0xc0c0048,0xc480049,0xd080049,0xff2230533d4ce53354cc513d44e513544c433d0ce43350cc413d04e413504c133c4ce13344cc113c44e113444c033c0ce03340cc013c04e013404c,0x8284050,0xaa0a280050,0xaaaa088050,0xc0a0050,0x7ff900e121696da59694da51616d859614d851496d259494d251416d059414d051296ca59294ca51216c859214c85116905a01490520096c259094c251016c059014c051,0x2a888a10510154051,0xaa0a8801550544051,0xffe1038098051,0xffa11251490522eb4bac2ea4ba82e94ba42e84ba02cb4b2c2ca4b282c94b242c84b2011483ad0eb03a90ea03a50e903a10e8032d0cb03290ca03250c903210c80052,0xa80054,0x8284054,0xc880054,0xfe2320416d05a4165058016c05a0164058,0x3e0068,0x15000a0,0x555700585040a0,0x124989040a0,0xe1000a0] : List ℕ)[j]?.getD 0
private def w72 (j : ℕ) : ℕ := ([0x1ffe4420aa42a102a40a1,0x3fe05212a44a102a40a1,0x7fe05212a44a102a40a1,0x1540d1002b20a880b202a80a2,0x555304402a80a2,0x7fa1422ab0aa422b08a40ab02a402b00a4,0x3fa04a0ed03a40ad02a406d01a402d00a4,0x3f205822900a4,0x21080a8,0x55485100a8,0x554305022880aa,0x1fc264022ec8ba22e48b822cc8b222c48b002ec0ba02e40b802cc0b202c40b0,0xff224466e99b866c99b062e98b862c98b046e91b846c91b042e90b842c90b026e89b826c89b022e88b822c88b006e81b806c81b002e80b802c80b0,0xfc81300b0,0x4800c0,0xc0840c0,0x7fe12213644d113244c103640d103240c1,0xffe12213644d113244c103640d103240c1,0x3e80c90c107040c1,0xffe12213040c1,0x7fa03423288c203280c2,0x3fa0321f106c417104c40f102c407100c4,0xff2224432d0ca43250c8032c0ca03240c8,0x3f881a232013304c803300c8] : List ℕ)[j]?.getD 0
private def w73 (j : ℕ) : ℕ := ([0x108120,0xa120120,0x1ff840e05214945210494121,0x1ffe2422484121,0x1fe841a04c0688122,0x900124,0x2498904124,0x7f20c424a0128,0x1fc831093224c493004c8130,0x1fe8128130,0x880140,0x8890140,0xc0c0140,0xaaaa08914545041550544141,0x2aa88a0d4425105440550144,0x1fe24285ad16b05a916a052d14b052914a0252c94a25249481ad06b01a906a012d04b012904a0052c14a0524148,0xff22244565158452514805641580524148,0xaa8288150,0xd080150,0x7e205816801a0,0x3fc89101a0,0x10801c0,0xc0c01c0,0x5552144c500220] : List ℕ)[j]?.getD 0
private def w74 (j : ℕ) : ℕ := ([0x1555c110220,0x1110222,0x1558114222,0x5552144c500222,0x3fc8340224,0x15485102a808a8228,0x55034400aa823a08e022a,0x3fe881a0c248c0230,0x1080240,0x1084240,0xffe2038094242,0xff212819146440914244,0xc480248,0xc0c0248,0xc088248,0x3f884a0250,0x55591042a0,0x5552144d1002a0,0x1550c1402aa,0x3f084c02c0,0xfe20c87cd1f307c91f206cd1b306c91b205cd17305c917204cd13304c913203cd0f303c90f202cd0b302c90b201cd07301c907200cd03300c90320,0x3fe841a0462ea0ba02ca0b200ea03a00ca0320,0x1fe24286d05b404d053402d04b400d04340,0x808d3584d413484d003c00d603500d20340] : List ℕ)[j]?.getD 0
private def w75 (j : ℕ) : ℕ := ([0x3f80a53400f00340,0x12498904420,0x1548510421,0xc108421,0x3ffe84114d8532149852210d84321098422,0x1ffe818b84012c84a210c8422,0x3ffa24234d0d2430d0c2414d052410d0424,0x7fe8508424,0x7fe901a04612a0428,0x1ff224414cc53214c453010cc43210c4430,0x7fc891143150c043810c4430,0x7fc8910430,0x924a090440,0x3ffe4038488441,0x7fe818a3201118442,0xffe80ca83053094421308442,0x7ffb0243108442,0x2480444,0xaaaa088444,0xc0a0444,0x7fe901a1223120448,0x7fc81a23203120448,0x1ff22243120448,0xaa8a0a145451405501150450] : List ℕ)[j]?.getD 0
private def w76 (j : ℕ) : ℕ := ([0x1ffa24256a55a856855a052a54a852854a016a45a816845a012a44a812844a0,0x1fc225012844a0,0x1fc223017145c417045c013144c413044c0,0x1fe223017145c417045c013144c413044c0,0x3e80c87c01b046c017045c013044c0,0x7fc30c034dcd3634d4d3434ccd3234c4d30349cd263494d24348cd223484d2014dc53614d453414cc53214c4530149c5261494524148c5221484520,0x3ff284416c45b016845a014c45301484520,0x1ffe04314a0520,0x3fc2a4016c05a014c0520,0x7fe901a0463680d201680520,0xaa8a0a0540,0xc088540,0x2403808c554,0x1ffa1423a94ea43a84ea03894e243884e201a946a41a846a018946241884620,0x55570058504820,0x2498904820,0xc108820,0x240a4104822,0x1248c12092420d88342098824,0x3fc24c060e983860c983020e883820c8830,0x3fe244824d093020d0830,0x7fc30c09300830,0x3c80b0840,0x2403808c840] : List ℕ)[j]?.getD 0
private def w77 (j : ℕ) : ℕ := ([0x90a0840,0x8884842,0x3ff2620255495421548542114844,0x3ff20689480848,0x3fe20689880848,0x7ff30242540850,0x3ffe803810c8a0,0x3fc28608d008a0,0xfe099008a0,0x3fe206899008a0,0x7fe30283710dc03310cc027109c023108c0,0x1ffcc090ec03700cc02f00ac027008c0,0x2498904920,0x1249c120920,0x3fe24286f05bc06d05b4067059c065059402f04bc02d04b4027049c02504940,0x3fe242865059402504940,0x3fc24302504940,0x3fc26206551950651194025509502510940,0x3f824a06d41b4065419402d40b402540940,0x3ffa806881a03275019403500940,0x3ffa4422ec0ba02cc0b2028c0a20,0x3ff24242908a40,0x7f830a03154c543144c503114c443104c40,0x3ffe2217751dd07711dc07551d507511d407351cd07311cc07151c507111c403750dd03710dc03550d503510d403350cd03310cc03150c503110c40] : List ℕ)[j]?.getD 0
private def w78 (j : ℕ) : ℕ := ([0xffe881a0327701d407301c403700d403300c40,0x5509141020,0xfc0b101020,0x1fff80c68504285021,0x1552144488902b408d022,0x7ffe8414099022,0x1ffec01a04642a1028,0x1ffe830ac4040e1030,0x3c80d1040,0xb081040,0x7ffa062b081042,0x1ffec01a4224955254491524441550544115044,0x2aa82898445551044,0x7ff2034a0c1044,0x3003808d2484321048,0x1ffcc03242441650584145050,0xaaa828aa2055414504541050,0x7fc30309281050,0x7ff28444ea93a84e893a04aa92a84a892a046a91a846891a042a90a842890a0,0x7fe285046a91a846891a042a90a842890a0,0x1ffc80d285042a10a0,0x7fc303090c10c0,0x7f82a4044951244485120,0x7ffe8414e913a04c9132046911a04491120] : List ℕ)[j]?.getD 0
private def w79 (j : ℕ) : ℕ := ([0xfe0257f01dc06f01b4067019405f015c04f013404701140,0x1560454e893a04c893204a892a04889220,0x15605158896204889220,0x7fc28c048d12304891220,0x15564414a81220,0x3f8095240,0xa085240,0x7ff284850c54305085420,0x1fffa105420,0x2aa828955051454505105440,0xaa0a8815545105440,0x1ffc81925206909a406109840,0x3e2058,0x3e2068,0x3f2064,0x1fa046,0x3fa046,0x3c20d0,0x3e20c8,0x7e2148,0xfc2340,0xfc2260,0xfc2320,0xfc2250] : List ℕ)[j]?.getD 0
private def w80 (j : ℕ) : ℕ := ([0x3fc2860,0x7fc3060,0x2aa8a08011,0x3e08b00011,0x3f821a09a00011,0x9210011,0x7f821a0e200011,0x3f821a09a00012,0x3f821a0a600012,0x7f821a0d200012,0x1fe0c300012,0xfc0a60101b405d013007c01b005c013,0x8304014,0x3e08680014,0x9204014,0xfc0a300014,0x1f80ca00014,0x7f821a0ca00014,0xc220014,0x7e09280015,0xfc0b200015,0x3f821a0b200015,0x1fc0e200015,0x7f821a0e200015] : List ℕ)[j]?.getD 0
private def w81 (j : ℕ) : ℕ := ([0x7809600817205801e005c016,0xfe8320016,0x8a10018,0x3f821a0a600018,0xfc0a300018,0x7c0930003f00f403b00e401d006c019,0x7fa184006c01a,0x2281007801a,0x1ff860401a,0x70001c,0xe0001c,0x1fc0c30001c,0x3c08b00030,0x7809600030,0xa204030,0x1f80c600030,0x7fe18241f507941d507140f503940d503101f407901d407100f403900d4031,0x7fe18241c503101c4031,0x20c100f8032,0x820c038,0x1fc0d200038,0xc204038,0x8608050,0xaa88a20050] : List ℕ)[j]?.getD 0
private def w82 (j : ℕ) : ℕ := ([0xa210050,0xaa822915141441550544051,0x1ff1c2801550544051,0x7fe08925488520548052,0x2220054,0xaaaa208054,0xf80a600055,0xc208958216015801e0058,0x7809a00070,0x1f80e200070,0x218101f0074,0x4440081,0x7e80c8081,0x8848081,0xc060081,0x1558144082,0x5549050082,0x5559044082,0xa140082,0x4440084,0x5509140084,0x9840084,0xa060084,0x1111c044084] : List ℕ)[j]?.getD 0
private def w83 (j : ℕ) : ℕ := ([0x2040085,0x1554c140088,0xc0c0088,0xc840088,0xe040088,0xffa01a894008a,0x3ffa01aa44008a,0x1ff2430714145031404500a3828c023808c,0x3ff2a1043b10cc42b108c03b00cc02b008c,0x55494400a0,0x155590500a0,0x55590440a0,0x7fe11222840a1,0x15564112a882a202a80a2,0xffa03289400a2,0x7fc80d225094400a4,0x1111c0440a8,0xc0480a8,0xfe80c80b0,0x3c80d00c0,0x1111c0440c0,0xa4400e0,0xa0500e0,0xc8400e0] : List ℕ)[j]?.getD 0
private def w84 (j : ℕ) : ℕ := ([0x8214110,0x2a88a20110,0x8a10110,0xc208110,0x2220111,0x7fa08c05cc172054c15204cc132044c112,0x7fa0a4444d112044c112,0x7fe0851c485120c48112,0x7fa0a42448112,0xaaaa2081540454114,0x2aa22880550114,0x7f20c4146c51a1464518046c11a0464118,0x7fa0c24cf533c4ce53384c7531c4c6531844f513c44e5138447511c44651180cf433c0ce43380c7431c0c6431804f413c04e4138047411c0464118,0xff228445c517044c513005c417004c4130,0x7f208c05c0130,0x2aaa80a8228150,0xaaaa208150,0xa204150,0x1e8058180,0x7e8148180,0x7f8148180,0xb040180,0xa048180,0xc0c0180] : List ℕ)[j]?.getD 0
private def w85 (j : ℕ) : ℕ := ([0x1ffe418461d185460d181061c185060c181,0xfe223027309c8263098807301c80630188,0xa0453a046803e00e801a0,0x60401c0,0x88441c0,0xa0c01c0,0xa8401c0,0x4200210,0x4210210,0x1e08680210,0xffe0a40c4c311084c211,0x3ff880e0c1087821a0858212,0x3ff880e0890c48212,0x1ffa4880c5c3150c502170854214,0xffa1824850214,0xffe203820c214,0x3fc861027808e0218,0xfe218809c0230,0x7f80c4280,0x558144280,0x7e8148280,0x84c0280,0xa440280,0x1555c050280] : List ℕ)[j]?.getD 0
private def w86 (j : ℕ) : ℕ := ([0x3e80c8281,0x1ffa01a9060282,0x55434100aa028b,0x1f804c2a0,0xa0502a0,0xc0602a0,0x38101f207880e202a8,0xc0486c11b003c00b842e0,0xff208c1c487100c48310,0xfe20c80c48310,0xff20a41d407100d40310,0x7f80c4380,0x788160380,0x8604410,0x3c08b00410,0xc280410,0x1ffe00d8a10411,0x1ffe806b08814d8532145851210d84321058412,0x7fe901a0c21070414,0xaa8228714195061415505141150414,0x7fc903218450654181064418,0x3ff28841cc063218c053010c8430,0x7fe901a18231f0c7831d0c7030f0c3830d0c3011f047811d047010f043810d0430,0x7fe901a18231d0c7030d0c3011d047010d0430] : List ℕ)[j]?.getD 0
private def w87 (j : ℕ) : ℕ := ([0x1ffe28111f047811d047011704581150450,0x4ff820c55011d04701150450,0x788160480,0x8460480,0xa140480,0xa050480,0x30183204481,0xfff80caa1016285821228482,0x1e20587a09c825a094823a08c821a08482,0xf20343a08c821a08482,0x3ffe2115208482,0x1ffa21253154c4521548413144c41214484,0x1ffc80d2a101214484,0x1ff203488c0484,0x3fe225052314881230488,0x1fe22305220488,0x1fe22505220488,0x7a01a1f807a01b806a017805a013804a0,0x3e80687c01b046c017045c013044c0,0x2aaa882155455114545141444510,0x2a88a205501444510,0x2aa8a085501444510,0xaaaa2085501444510,0x1e8068f803600580] : List ℕ)[j]?.getD 0
private def w88 (j : ℕ) : ℕ := ([0x7f88860580,0x7ff82257145c4161458407141850610,0xa0c07801a246881a04680,0x2aa8288810,0x8a10810,0x7e09280810,0x3e08b00811,0x1ffe806b08824c891220c8812,0xfffa00e08520c8812,0xffca0320c42c60a182460818,0x3ffa08621c0830,0x3ffa8068218d502540850,0x3f8064880,0x7e8148880,0x1548450880,0x8c40880,0x1fff80c70302a24a812224881,0x3ffe4039048881,0x3ffa2146208882,0xffca03221827149c4261498423148c42214884,0x7ff261062998a462198842218884,0x5556051c140888,0x1554d040aa022a88a822888a0,0x5561142a808a0] : List ℕ)[j]?.getD 0
private def w89 (j : ℕ) : ℕ := ([0x3fc2610631d8c663158c4630d8c263058c0231c8c623148c4230c8c223048c0,0x20a17541d1065419103540d102540910,0xff8a0620c86840a10,0x1e8068a80,0x3f8064a80,0x3c80d0a80,0x1554c140a80,0x1555c050a80,0xc060a80,0x558144aa0,0x1550c140aa8,0x1ff886432803044c10,0x7fe30a03044c10,0x7fff0813448d103048c10,0xfff900e0857541d107141c103540d103140c10,0x3fc243084c0c80,0x3c08b01010,0x9211010,0xaa0a281010,0xfe0a301010,0xaa822921548451114055011,0x7fff0038305012,0x7ffd7ff9205012,0xaaa0a25551514515141445511144151014] : List ℕ)[j]?.getD 0
private def w90 (j : ℕ) : ℕ := ([0x2a828a055555154151014,0x7ff300c9221014,0x7ff300c8311018,0x3e02c8041c507040c5030,0x1ff8c06248844c913040c9030,0x1fff5ffe48148c1030,0x3e8059080,0x1f804d080,0x1552450422d089420d081,0xf20346a058814a05081,0x7c8161082,0x8845084,0x5509141084,0xa049084,0x7fe2a1042a90a84229088,0x1ffcb0410cd432508d4231088,0x7ffe81142890a0,0x7fe30308c410a0,0x1ff8a0610c0,0x8219110,0x820d110,0x7fe28304e01180,0x7fff0038845180,0x1ffea049180] : List ℕ)[j]?.getD 0
private def w91 (j : ℕ) : ℕ := ([0x1ffec0324846861a104861210,0x15524146a0da826a05a804a0d2824a05280,0x1ffea051280,0xaa8a281550544551051454505045410,0x2a88a215505049410,0xaaa0a255415105141410,0x1ffe80ca9105b396cc5b296c85b196c45b096c05a3968c5a296885a196845a0968053394cc53294c853194c453094c0523948c522948852194845209480,0x1ffe80caa1053394cc53294c853194c453094c0523948c522948852194845209480,0x1ffe80ca8305301480,0x5521147a01c805a01480,0x1e08681810,0x1ffca0322146281880,0x7f090c20d0,0x7e2098,0x3fa0c2,0xffa0c2,0x7e2190,0x7f2188,0xfe2188,0xfc2290,0x3fc2890,0x3fe2890,0x7fc3090,0x3fc8610003] : List ℕ)[j]?.getD 0
private def w92 (j : ℕ) : ℕ := ([0x7ff280c8c10003,0x1ff8c420003,0x1fe241884a0005,0x3c08d00005,0x1540c500005,0x7f821a0c600005,0x7f09480007,0xf80b400007,0xff8a420007,0x1e08580009,0x7c08d00009,0x1f00cc00009,0x2064c480009,0x1f00e4000cb022c04b003c00b,0x7fc2910003c00b,0x7f090c2190603d80b403d00b202c00b,0x1e0858001d003c00d,0x7fc3120003c00d,0x1e0868101d403401f007400d,0x7f828608580011,0x7c08d00011,0x1540c500011,0x7f821a0c600011,0x900d09b40ed01b0c0003b00cc01b005c013] : List ℕ)[j]?.getD 0
private def w93 (j : ℕ) : ℕ := ([0x1e0258020dc833205c81300dc033005c013,0xf80b400015,0x1540c500015,0x1fe0c480015,0xfe08c80019,0x500021,0x8c40021,0x5549410021,0xa408021,0x7f0318000ac023,0x1fc08d0330000bc02d009c025,0x550314020a4029,0x3c08d0182940a4029,0x7f0294000d402d,0x214218d463110c423508c4031,0x410041,0x7809600041,0x1f00ac00041,0xf00b400041,0x1f80c600043,0x1f80e400055013c04d011c045,0xf80a6010474114055011c045,0x7e0318001fc07d01ec07901cc071017c05d016c059014c051,0x23020154051] : List ℕ)[j]?.getD 0
private def w94 (j : ℕ) : ℕ := ([0x301123648511c887020c883020364051,0x7fff10219a466111a446109a426101a4061,0x15549410081,0x924a410081,0x1554c410081,0x2902521508512544850254085,0x555250422ac8a9228c8a102ac0a9028c0a1,0xc044102,0xc084102,0x9204104,0x9804104,0xe004104,0xffe06154191061418106,0x7fe0911418106,0x49270092418106,0x26014418106,0x9024106,0x3003d004106,0x9044108,0xa044108,0xa104108,0x5ffe601452910a052810a,0x818410a,0x900c110] : List ℕ)[j]?.getD 0
private def w95 (j : ℕ) : ℕ := ([0x1249c804110,0x3ffe84114d8534145851404d81340458114,0x820d13c44d111c445015404f01340470114,0x204c8114120,0x9804120,0xa204120,0xc00e0c12c889220c88122,0x8145ec37b05e437905ac36b05a4369056c35b0564359052c34b052434904ec33b04e433904ac32b04a4329046c31b0464319042c30b042430904124,0x2409c804124,0x209124a0128,0x900c140,0xa014140,0x80a4150,0x8214150,0x902536045803e00d80160,0x880e0438034180,0x880c180,0x1249c024180,0xc00c180,0x3ff8ffaa120596164858616081960648182,0x22110708182,0x17ff900e08380c5ffc7ef9fbc0628188,0x30050ea038806a0188,0xb0041f00740190] : List ℕ)[j]?.getD 0
private def w96 (j : ℕ) : ℕ := ([0xa0443a20e801e006881a0,0x280380a41c0,0x88141c0,0x90241c0,0x98041c0,0x1fc8430201,0x1fe8508201,0x1f08640203,0x55525042aacaa92a2ca8928aca29282ca090aac2a90a2c28908ac229082c209,0x211229a4a4928a4a0908a4209,0x21420a24209,0x7821a00854211,0x214448c521108c4211,0x8488211,0x552114688da21488d221288ca21088c221,0x21421ae46a908c4221,0x210a0a84221,0xc40866119042610924241,0x86092494904241,0x3f808c300,0xff820c300,0x63fc8ff820c300,0xa00c300,0x1fff5ffe4054f093824d093020f083820d08302] : List ℕ)[j]?.getD 0
private def w97 (j : ℕ) : ℕ := ([0x20250f203880d20308,0x24227df5c57714db0963dd87760047fc1df075e1d6837e0de8308,0x1f80357404d007400f00340,0xc084b400f00340,0x90253400f00340,0x88164110f00340,0x1084380,0x7f810e00d8144380,0xa084380,0x7f20648680401,0x3fe8418401,0x3fe8448401,0x1fe8488401,0x3fe8608401,0x7e21885014405,0xfe2308701c405,0xfc2310103c40d102c409,0x7c2130302cc09102c409,0xfc2130302cc09102c409,0xf821a0107c41d104c411,0xa408421,0x211271a5c617125c4151a5461512544131a4c613124c4111a44611124441,0x23027125c4151254413124c411124441,0x23023274481] : List ℕ)[j]?.getD 0
private def w98 (j : ℕ) : ℕ := ([0x558114500,0x3003810c500,0xc084500,0xa0270097ff9fde7df9f5e16885821488502,0xc00f0058115ffe7fb9fbf7ebc502,0x8184502,0x28415c2970854295081c287081428508,0xa80555054515101450510,0x10113f80520,0x8224540,0x8a04540,0xa204540,0x1bfc4ff8214550,0x38011fc07d01ec079017c05e017405c016c05a01640580,0x3f80c55c056007c01700580,0xa0447c01700580,0x7e0191e00580,0x7fa1823804601,0x5521445804601,0x4104700,0x558114700,0xff8304700,0xa024700,0x2203810c780] : List ℕ)[j]?.getD 0
private def w99 (j : ℕ) : ℕ := ([0x1ffa40c84320348450801,0x1ffa4068608801,0x7fe8c10801,0xfe2308201c803,0x1f82520602d803202c803,0x7fc9062118600c803,0x7fc9420803,0x1fe2508601d805201c805,0xfc2310203c805,0xfc23102034809,0x7e08682580204c811,0x550314020748192054811,0x154251020bc82d20ac829209c825208c821,0x31022b04a412304841,0x5509440881,0xff8224900,0x2498824900,0x9014900,0x83049242430904,0x24037ff8908,0x204c8144920,0xd004920,0xc00e0253f00940,0x7e21886815a01281ca05280ca01] : List ℕ)[j]?.getD 0
private def w100 (j : ℕ) : ℕ := ([0x1f884a1e016804a01,0x3fe0a13c00b00,0xfe21483adceb33a5ce9338dce333014c01,0x1fe8488c01,0x820cf003540d403440d00,0x1ffa40c8611001,0x1fe8489001,0x3ffa80c8c11001,0x3ffa0c4a501001,0x3fc2910403d00d401d005,0xfe2308701d005,0x3e02980416d059412d049406d019402d009,0x7e09481009,0xf82320407d01d406d019405d015404d011,0xfe0a18232040750194055011,0x3f82320ac01011,0x1ffec01a504424d091420d013,0xf80ac01041,0x1552144422d089420d081,0xc00e1184a0d281430d0c1420d081,0x210a6205081,0x9409081,0x3fe0438065100,0x3f8095100] : List ℕ)[j]?.getD 0
private def w101 (j : ℕ) : ℕ := ([0x2203820d100,0x1fffc00e2056649982644990246491824449102,0x5ffe4097ff9fee7df9f6e46491824449102,0x1fff5ffe40946491824449102,0x80a55024449102,0x20855c8970254895024c893024489102,0xb005102,0x92620954515044451104,0x9105110,0x9205110,0x9262095481120,0xa80555047491d047091c045491504509140,0xc00e0895501140,0x924a411249490d241482d209480d201,0x7e2130480d201,0x558145f006e01b005e017004e01300,0xff810e0137c01b005c01300,0x3fe0917c01b005c01300,0x782160704dc11700dc01504d411500d401,0xffa10a7005401,0x3fe8509401,0x3fe0438065500,0x7f810d500,0xff8285500] : List ℕ)[j]?.getD 0
private def w102 (j : ℕ) : ℕ := ([0x2498905500,0xfc23106015801,0x1ff21487a4de917a0de136a4d801,0xf8035f007481d006c81b006481900,0x7f8185f807601d006e01b006601900,0xff0a441eff,0xfffa00e031,0x1556105,0x1575c016141,0x7f2184,0x7ff2184,0xffe109,0xfffa00e121,0x1ffe181,0x28063ff2308,0xffe221,0xffe301,0x1fff5ffe301,0x1fffa00e301,0x1556501,0x5556501,0xa016501,0x1fc2520,0x1ffa502] : List ℕ)[j]?.getD 0
private def w103 (j : ℕ) : ℕ := ([0x1ffec01a502,0x3fc2910,0x3fe2848,0x3ffa902,0x7ff3104,0x7fe3108,0x7ffb102,0x1fe221888a0007,0xaa88a20007,0x7f89420007,0x3022247490d207480d047410d007400d,0xa20400e,0x1111c40400e,0x2608065c193045c113025c093005c013,0xc220153014c013,0x94202620188015,0x34080c08015,0x912198264091824408015,0x7ffb088105c416005c016,0x84850160920016,0x24810920016,0x250240f5039407501900f40390074019,0x20c218e461910e44190864019,0x2242108401c] : List ℕ)[j]?.getD 0
private def w104 (j : ℕ) : ℕ := ([0x20a26104941210401c,0x2601410801c,0x2242420401c,0x3108328cc23228c823128c423028c023,0x3408028c023,0x204a14d452510d442504d412500d4025,0x2812462108818944250894025,0x9104b2e2c2092e2420026,0x260204f413904b412900f403900b4029,0x2205850402a,0x2211c04402a,0x57df40100f802e,0x444710108b822c089802e,0x492320806dc1310218031,0x30423830e08183060806c413102c4031,0x30423a20e081a2060804c4031,0x492700906c813202c8032,0x210c5bcd67353cd47351046f319cc4f311cc4410ac823202c8032,0xc4200f30304032,0x8504a3e20f880c08c8032,0x89081850604038,0x34020814038,0x81193814a051814204038,0x880c038] : List ℕ)[j]?.getD 0
private def w105 (j : ℕ) : ℕ := ([0x2608055c153051c143015c053011c043,0x2aa2a08055c153051c143015c053011c043,0x2128110c043,0xaa822944541144450154045,0x8035747551d24541148b822a083820a0747151c5020914045,0x21187b1de47731dc475b1d647531d482511d40229148450914045,0x230261f586d41f506d40e10282114045,0x2811573954e54205ce15385080318046,0x80668284d5d25741183570c442570844046,0x2aa2828555d457411855714444571044046,0x380101f807a01b806a017805a013804a,0x3402099425d093407c01b0065017404d,0x80c590e5b5d657535d45740189081b446510b442510344051,0xaaa20a45450510544051,0x28090158052,0x7fe901a12253754dc53654d8517545c516545843750dc43650d8417505c416505813744dc13644d8117445c116445803740dc03640d8017405c0164058,0x34080584061,0x8449ae96a212e94a20ae92a202e90a20061,0x900c1e805a00f803a0068,0x204a0fe226071b586d41a0f973a5cc6d3014b972a5c86d20143920a48068,0x230812cc4a3124c48302cc0a3024c083,0x300a1a9468512944850a942850294085,0x206246150850614085,0xa4040ce0238086] : List ℕ)[j]?.getD 0
private def w106 (j : ℕ) : ℕ := ([0x9060ac722182c70904086,0x20462aa4a8922a48890aa428902a4089,0x20434ab128c42b108c0ab028c02b008c,0x300a1744591134449107441910344091,0xc808d993264c080644091,0x90888dd227484c2030091,0x240c6acd8b34acd22242cd0222244091,0xa08520c0830092,0xa0192b94aa520802c40a1,0x2205452110812880a2,0xffc9420ae52b84ac52a94a852994a2523948e123148a5228488521948250b942a503940a5,0x444701121080a8,0x220524080a8,0x7a01a47050c107040c1,0x281253a50c113a442c10a00c1,0x8c094e9532542850200c1,0x24090bc82e20b482c203c80e203480c2,0x1fe806a11833088c213080c2,0x8c050da40600c2,0xd0082c804440c8,0x3408068c183048c103,0x2218140c103,0x22820434105,0x2025590960251093574d1d24222206420454105] : List ℕ)[j]?.getD 0
private def w107 (j : ℕ) : ℕ := ([0x830831d0860105,0x1e20681e1c6810a04106,0x78816198744189872204106,0x98051062220106,0x1ffa4884418106,0x28124ca530944a51090ca430904a4109,0x320215245090524109,0x2025652990a452910a252890a052810a,0x1560452c2890a0c2810a,0x2043147050c047010c,0x828435e0c78212053010c,0x8284d5e243055e1538452110810c,0x124a412280410c,0x2a88a20c421108111,0xaa22282108111,0xaa8288111,0x9028111,0xc028111,0xb00519e447900c0648112,0x80951da45690480648112,0x7aa9aaaa80919d42201550514115,0x202324709180470118,0x901599a64698c262098426008118,0x30062de4b3928603790ce42180584121] : List ℕ)[j]?.getD 0
private def w108 (j : ℕ) : ℕ := ([0xa03133348483330848121,0x28485c9d5275019327449d0060c84121,0x300c1484121,0x240624e48982060121,0x7fa1068130da3348cc010688122,0x558144b2a2ca092a24a032804a8128,0x2029591d25149049a824a0406094424106a0128,0x24186f0d3c34504bc32a083c30a08141,0x24810830142,0x282217745cd157454d12144050560148,0x7fa0865da57495805569552540105a0148,0x22030720148,0x20a160190060d20148,0x8849d4d75251483534d493014c010fe0148,0x228155a914815a84261088148,0x9019b696885969608536948851694084148,0x3ff2c080d983620d183420c983220c18166,0x89085a910a0181,0x8849d897020d893020181,0x2902a8205920648182,0x20294e091820e08182,0x7ff97fe9060182,0x2c020ff03ed0f743dc0f643cd0ef439d0954251091421506a0188,0x20520884188] : List ℕ)[j]?.getD 0
private def w109 (j : ℕ) : ℕ := ([0x1fe8119f89762578956254012e209880e20188,0x20917ef9db2768d3ed4ef13ad4684fbe3938e0e36c8da330083fc0fb43bc0eb424c08301a1,0x9481a1e68392484861208361c80616041a1,0x8245fed5fb51e53fb4e0a38207fc1fb460a18201e5,0x28284c1d303481d2030c1c303081c203,0x20296c19a064c192062c18a060c18206,0x84492a94a2524948a52090aa428908a4209,0x1555c014aaa2a28a2a282828a08a820a,0x848464e110820c,0x80661880944211,0x848861d1030211,0xa10479a1ae869a12a04880c48212,0x7fc90a1b576d59b536d1db17695da56694da47685d8020d543510d1431509542510914215,0xffea01a1486addab66acdaa768dd8222adcab62accaa728dc8220a542910a14215,0x8215b5a6c699426408b5a2c689422408218,0x85086b91aa448808c4221,0x205262210881884221,0x240c2204222,0xa40540c5020222,0x7775d5d910580c6020222,0x558114222,0x1d57355e4052ca89020aa0228,0x7a01a5d056414d052411d046410d04241,0x20161084248] : List ℕ)[j]?.getD 0
private def w110 (j : ℕ) : ℕ := ([0x20854088248,0x820c248,0x900c248,0x20294e193824a192820e183820a18282,0x80364112120282,0x25012a688120b20288,0x1558145aaa4aa90222a20288,0x2013910529a4048288,0x22127f75fd97435d096bc5ae36b45ac360047fc1fb87ea1f707d81f387ca14305080b882c2,0x9028301,0x821572a4ca90221c20308,0x3fe8308308,0x7c8130b822c08a822608382,0x8608c3d30748382060405,0x3f88c21c076008405,0xf88260506101c406,0xfe22188321c076004406,0x3f88520406,0xf883205071418505140c407,0x205250a540910a4409,0x220610a4409,0x22125525509512540915245091124409,0x28821824409,0x2091112840a] : List ℕ)[j]?.getD 0
private def w111 (j : ℕ) : ℕ := ([0x3801182840a,0x8620c37305c8262018411,0x492700910d84321058412,0x20291248412,0x8815c5a6120d5a31688481448412,0x1248c1204921218416,0x228151f1478517145850f1438507141811f0478117045810f04381070418,0x310232f4c9d307480512e049810e0418,0x20235661518526141816605181260418,0x88199086020421,0x8828421,0xa20552e54a91081098422,0x55df0058504eaa38a8a882820422,0xc00c428,0x208951894421188442,0x30283508c421508442,0x2128715d45740550053108442,0x82316434804442,0x8c04c6a2088448,0x200d8414eca3328a822208448,0x2302327481c2030481,0x1f20586008481,0x3c80b15c3560d1011308482,0x8c20c97321c8152014482] : List ℕ)[j]?.getD 0
private def w112 (j : ℕ) : ℕ := ([0xa1214934044482,0xa121587560d1011248486,0xffc90321483258c863208c163048c062258496,0xaaa20a3504d011504501,0xc208501,0x818501c4030502,0x7ffb0188320502,0x20258114508,0x3fe69081814601,0x7a01a1c04601,0x21095a4968258496021a486821848602,0x21185909602389ce2320948211908602,0x5561417aa9e2a5808eaa38a88a820a0602,0x5df575dc014eaa3a2888218a0608,0x208359216081920608,0x1ff24188460803,0x7fc9820803,0x80660584084806,0xfe221881a1c075004806,0x7881a18076019805600c807,0x302224649092064809,0x8118d093224c0926249092224809,0x308130b8c2a3038c0a20b882a203880a,0x203123388ca223888a213884a203880a] : List ℕ)[j]?.getD 0
private def w113 (j : ℕ) : ℕ := ([0x15561412aa8a8a28a8a0a22a888a20a880a,0x55564112aa8a8a28a8a0a22a888a20a880a,0x208520a880a,0x3021262890a222880a,0x240325b094c24b090c21b084c20b080c,0x940981d4030811,0x49270482448812,0x26084104812,0x202321708582070818,0x80361417861c1868618183860c182860818,0xff994218274018821,0x24092988a222188822,0x92620970898223088822,0x26084104822,0x8c218f3638d8b3628d0d143050914204822,0xc0a0c412304841,0x2602657585d40710182504841,0x24032920848,0x84a104122588922218882,0x20314108888,0x804c888,0x840c888,0x880c888,0xf202c630588143048c1] : List ℕ)[j]?.getD 0
private def w114 (j : ℕ) : ℕ := ([0x300a269498526049252414901,0xfc8261f036c0d2023404901,0x22096549942644990225489422448902,0x8831d83660d0813408902,0x3c80b1b034408a01,0x20893918e423818e022918a422818a02,0x21096819a022818a02,0x90310412c88b022888a02,0x8489a1d68350052860a08,0x21032b20a882920a08,0x804e1057a69e1a6a69a1a42490123820a08,0x3f88521c074018c01,0x3f88621c074018c01,0x1f204c3208c02,0x3f88c21c074014c02,0x22113238c8c3228c883038c0c3028c08,0xdfe8509e094804c08,0x8285ffc7f75fbe7ef1f9d77f9dfc7775dbe76f1d9d416905840690183e14d85,0x8845ffc7fb502a40a0fc5,0x7e2098401d003,0x2aa2828500d003,0xffca0622188321003,0x3ff28188861003,0xffc9821003] : List ℕ)[j]?.getD 0
private def w115 (j : ℕ) : ℕ := ([0x260241350494035009,0x29024035009,0x22064065009,0x20a245251094125009,0x240544a910a40a900a,0x208348b120c40b100c,0x22055661518526141846611184261018,0x280a44c512140c5021,0x220a7485c21648582154854214485021,0x24094a992a2489922242990a24099022,0x28094a992a2489922242990a24099022,0x92620942990a24099022,0x220341f107841b106840f103840b1028,0x220660e182840e1028,0x9029041,0xa00d24841e10684161048,0x210952994a2521948242990a24219082,0x2a0142690924229082,0x24094e493824a4928246491824249082,0x1ffcc0621184a8928248890a2,0x2aaa882455514545051154415101,0x28094419102,0x20834da13484ca130845a114844a1108,0x220345a114844a1108] : List ℕ)[j]?.getD 0
private def w116 (j : ℕ) : ℕ := ([0x2aa88295015045111,0x1ff9b021201,0x809524848692184829208,0x20836931a486831a084831208,0x21816821208,0x7e8129401,0x201955095025109402,0x22037161c487061c0851614485061408,0x8065802,0x20837021808,0x3fa052,0x7f2148,0x7fa10a,0xffa10a,0x7fa182,0x1ff2218,0xff220c,0x1ff220c,0xffa302,0x125a482,0x1ff2488,0x1fe2608,0x1ff2608,0x1ff240c] : List ℕ)[j]?.getD 0
private def w117 (j : ℕ) : ℕ := ([0x3ff240c,0x1ffa406,0x1ffa602,0x2aa2a08,0x2aaa882,0x2aaaa02,0x3fe2818,0x3ff2818,0x7ff2848,0x3fe2c08,0x5557101,0x7fe3018,0x7fe3028,0x7fe3088,0x7ff3108,0x7ff3408,0x7ff3808,0x7ff300c,0x7ffb402,0x3802,0x7fe30188c20007,0x7f890a0007,0x7f89120007,0x1ff8b020007] : List ℕ)[j]?.getD 0
private def w118 (j : ℕ) : ℕ := ([0x921011301a0013,0x240c2a4ca13224c8130a4c213024c013,0x81a0015,0xaa8228015,0x9420015,0x9028015,0xc0a0015,0x20c4006c019,0x280509e825a08e821a01e805a00e801a,0x808c01c,0x810c01c,0x848401c,0x224416ac4230620023,0x8130023,0x340421ac86920ac82901ac06900ac029,0x8816441281002a,0x2811421002a,0xa10502e40b003c00b802c,0x260100f002c,0x208c15c453111c443105c413101c4031,0x811963948e520810c4031,0xa4040f402d007c01d0034,0x8224034,0x8310e03300ca03200c038] : List ℕ)[j]?.getD 0
private def w119 (j : ℕ) : ℕ := ([0x8219b0168053014804038,0x28815010038,0xa104038,0xc810038,0x3fe8a1003a,0x24242b0ca43230c8430b0c243030c043,0x2428671d94764118c7611d804030c043,0x889154b512d408050c043,0xc014b672d94b472d14a65291ca45259c965251c867219484721144880d9c3650d1c345099424709141670594147019c065011c045,0xaa8a0a144541144450154045,0xc0a08450154045,0xa4210450154045,0x210949190460918046,0x80d0049,0x8290049,0x8c10049,0x9410049,0xa810049,0xc090049,0xffa21405a814a01a804a,0x2031093004c,0x924a0912d943650880944051,0x210302a0054,0x84852884820054] : List ℕ)[j]?.getD 0
private def w120 (j : ℕ) : ℕ := ([0x9220054,0x9024054,0x8214358096015801e0058,0xa00c25801e0058,0x2103197060401e0058,0x2106436508101e0058,0x210c13844610384061,0xc040860061,0x20865da53694c2076911843690c20061,0x210913904640390064,0x210c8190d8b262c908120c083,0x1e2058421d085021c085,0x2118421d085021c085,0x301807141850314085,0x49270090258086,0x7fa1484218086,0x3204072c1c9062c189032c0c9022c089,0x320412644890264089,0x204626a498922a488906a418902a4089,0x1555901428a02a808a,0x28141e2c701162c50102a808a,0x55811488a02a808a,0x221402a808a,0xfe8190e01180408a] : List ℕ)[j]?.getD 0
private def w121 (j : ℕ) : ℕ := ([0x2031033008c,0x220c03c40d102c4091,0x20858510a992820091,0xa1212244090091,0x210942d90b4425909402d80b40258094,0x3f20683258c94225889412584940258094,0x3fa04a0650094,0x900d8944e71094225039c0c20094,0x3fa04a62510942250094,0x3fc89100ba02e0098,0xe0101ab04280a1,0x7a0161a844a10a840a1,0x3f98461c0670114040a840a1,0xffea1205b416985a412d04a612901b606d01a606900b402980a4,0xa10461418100a8,0x804c0a8,0x55584140a8,0xa0140a8,0x155241460040aa,0x221447ad1cb43041eb072c12a04280c1,0x240c4b050c10b040c1,0x886162848a1208271c90103180c4,0x7f21184b912c443910c40b902c403900c4,0x3fc8890ccb23204cb100c0c8] : List ℕ)[j]?.getD 0
private def w122 (j : ℕ) : ℕ := ([0x3f20a4140c103,0x280c82609472110103,0x28181c1c705141c5050c1c305041c105,0x3e2068041c105,0x9028995251491524141550454105,0x20942c2cb09242c9090c2c309042c109,0x20a42564949246490905641490464109,0x28484210111,0x2a88a20111,0x80a51140550114,0x302419042430904118,0x9091a012804118,0x8214118,0x8a1056b14ac44a1028121,0xa820124,0x3014100c128,0x8a10128,0xd0209572554814050c141,0x248845442240544141,0x30243028c080d443410544141,0x3e8068141,0xaa8a0a01550514144,0xa0241540518144,0x921035b0d642130844148] : List ℕ)[j]?.getD 0
private def w123 (j : ℕ) : ℕ := ([0x22213010148,0x260426ec9b9266c99920e0818060c181,0x280c16845810684181,0x30090e10184,0x24054e211880e20188,0x888599c615181426708542050188,0x1fc8430203,0x7e2188181c605081c205,0x3e20987815a0558152053814a051814205,0x7881613874a1d0810c18206,0x90610412818206,0x24146c25a094c252092c24a090c24209,0x5561440aa828a08a820a,0x3fe831020a,0x30810c7831c0c3830c087821c083820c,0x20513838e0c2838a0c183860c083820c,0x2501087020c,0x2aa08a1d4471119446110d443110944211,0x7fe84282550950214,0xe020463110c423100c214,0x24929040864218,0x24050be02d80ae029809e025808e0218,0x3fc88320c40ce031808e0218,0x1ff210c9410a1b200c218] : List ℕ)[j]?.getD 0
private def w124 (j : ℕ) : ℕ := ([0x240c6a852a14884aa10a84221,0xc030e613884a211884221,0x84142a809a826808a8228,0xe0042a808b0228,0x810c2a808e0228,0x1560510aa0228,0x55530140aa0228,0xc090a410924241,0x210c6b05a414b052412b04a410b04241,0x8461ec569116c54910ec529106c51204244,0x208364909142410248,0x20134210248,0x8214248,0xc014248,0x24286f15ac56110bc52b148440e04281,0x3fe881a04a4a152840a14284,0x7554d559104b9e2e70b8c24509040a28288,0xa0453884a203880aa0288,0xc084288,0xa2107591d244480c44301,0x88170143c04b011c04301,0xc050f093020301,0x1ffa4882c14b040c14304,0x1548511088380cc03180c403] : List ℕ)[j]?.getD 0
private def w125 (j : ℕ) : ℕ := ([0x7881a15074410403,0x49230481418406,0xa024406,0x8a1044b1124409,0x8610409,0x290410ac42a102c40a,0x3ffa844502d40a102c40a,0x3005182840a,0x20613078c1c3038c0c107841c103840c,0x3021107040c,0x20913830c0c183040c,0x840c40c,0x230432ecc9b30ecc1b22a882a2028411,0x1ffa40c8621c757155c35705580111d045410d0414,0x2aaa80a15505141150414,0x1ffa0a43064c181064418,0x1ff22443268c983068c1812684981068418,0x280558e161850e141818e061810e0418,0x8284e1e3870a062810418,0xa030421,0xe020421,0xeec1bb228850dd43544450134044424,0x280c59054411904441,0x20985104441] : List ℕ)[j]?.getD 0
private def w126 (j : ℕ) : ℕ := ([0x32012028444,0x44470112220444,0x8a0590a602910a4028444,0x8428444,0x7ffb00619246481124448,0x1ffa20617205481320448,0x7fe901a1061920448,0x20611e307841a3068416305841230484,0x3ffa90853114841310484,0x8c05c8e723180a6020484,0x300533a0cc832a0c8813a04c812a0488,0x2884556d54b546d50b412900a1444501,0xaa822955555150441444501,0x3eacfa9a0a1717555551741510141c04501,0x300a15505441450504,0x2aa88a10413410504,0x28841c247081424508,0x832170544451011818604,0x1ffec0330481c10604,0x38041a646981a2468818646181824608,0x155814462a1828608,0x88320645e2d7895a2d68946050811828608,0x7e2128201c803,0x3024d010803] : List ℕ)[j]?.getD 0
private def w127 (j : ℕ) : ℕ := ([0xfe21283014805,0x1f88520805,0x34082058806,0x98209262098806,0x7f890a0806,0x5d25349c024806,0x20a4282ca09202c809,0x20c4202c809,0x2214c110809,0x8c1181b5045091404480a,0x20c12878a1c2838a0c207881c203880c,0x34012970a4c2870a0c217084c207080c,0x2083647190c607180c247090c207080c,0x8891c1b616d81b412900a3044811,0x94218354090811,0x244822548942054814,0xaaa20a61518142150814,0x808c818,0x98219a564951844410821,0x810c92420f083420b0824,0x20192490824,0xc420824,0x250869058412904841,0x808df4c7531b4c65311083910c442910844] : List ℕ)[j]?.getD 0
private def w128 (j : ℕ) : ℕ := ([0x8094848,0x9044848,0x1fa04c3204881,0x300680998994060881,0x80a4884,0x80c4888,0x1548450888,0x20259014888,0x248825449412444901,0x300c3404901,0x3e20c86410904,0x9820904,0x7ff24842d60b482c60b0825609482460908,0x260167b196c41910442620908,0x208c2c84b012884a01,0xfe821a01a6804a01,0x3ff24886c5db07685da07400cb142c10a04,0xffea01a08628a0a08,0x49232083284c813084c01,0x8819ce97325ca943210883084c01,0x1f204c3404c01,0x8c21c757195c3570950213150c443050c04,0xffe901a01630a0c08,0x20613220c08] : List ℕ)[j]?.getD 0
private def w129 (j : ℕ) : ℕ := ([0x20617c21e087421c083c20e083420c08,0x28144a0d20b480d083402d003,0x3fc883204c600d003,0x3e2098401d005,0xaa8a821005,0x222146191064219006,0x2a0446251094225009,0x155250462258094225009,0x2c0448a920a40a900a,0x209148b922c483920c40b902c403900c,0x2043507140c407100c,0x2181507140c407100c,0x2aa2828455515141550514055011,0x210c4145011,0x2aaaa08455515444510554151014,0xb0212244491024,0xa0512aa40a9028,0x9031041,0x21287115c44611584451154444115044,0x20895d1164455114444d112444511044,0x7ffb0068429044,0x924a0912484125048,0x8215c4a712184a612144a51212484129048,0x20254921048] : List ℕ)[j]?.getD 0
private def w130 (j : ℕ) : ℕ := ([0x2c014b21048,0x9025084,0x20254229088,0x1ffcc0322444229088,0x15604566218884621088,0xf202c55055014505101,0xf88261101,0x1ffec01a04a54155044415104,0x20196619984641990446191844419104,0xf88321104,0x8285104,0x22054521108,0xa0157085421108,0x3e20986c15b016815a014c153014815201,0x28064a05201,0xa031201,0x284148592144819204,0x8065204,0xa0513894e213094c212894a212494825208,0x1560454ea13884ca13084aa128848a1208,0x80956084921208,0x80a5404,0x210559216085121408,0x21097291c847091c0462918846091804] : List ℕ)[j]?.getD 0
private def w131 (j : ℕ) : ℕ := ([0x24056b21a886921a0863218886121808,0x15564416221808,0x7e20c8,0xffa206806a0c8,0x3f888620c8,0x3fa094,0x7e2188,0x1fe806a188,0xfe2308,0x1ff8a062308,0x1fe2418,0xffe806a448,0x1fe2488,0x1ff2604,0x2aaaa08,0x1ffe806a848,0x3ffa844,0x3ff2c04,0x5553014,0x7ffb014,0x5553404,0x5557401,0x7fe3808,0x7ff3804] : List ℕ)[j]?.getD 0
private def w132 (j : ℕ) : ℕ := ([0xff0a0c0007,0x1ff0b040007,0x55091410a1420400e,0x1ff0424000e,0x7f08a4000e,0xfc2290402c00f,0x8188015,0x8608015,0xd0042a2028801c,0x2441048801c,0x8c0801c,0x880c01c,0xc10801c,0xd00403a00d801e,0x224122e889a20e881a02e809a00e801e,0x20520894025,0x554251028b8a27289882e209c82608bc22e089c22600bc02e009c026,0x209160b982640b902620b882600b8026,0x154251000b8026,0x13f90fe631040a4c062018029,0x2601054002a,0x860402a,0x890402a,0x554905002a] : List ℕ)[j]?.getD 0
private def w133 (j : ℕ) : ℕ := ([0x8058ffca44002e,0x304210c4031,0xc208038,0x300305d013401d003c,0xb00403c,0xc10803c,0xc20403e,0x8c084900134045,0x908924541142450154045,0x210a7955a55684165549552101114045,0x88608e721180e70284046,0x28221240049,0x26024440049,0x8448049,0xc088049,0x29100bbc2eb0b3c2cb0a1428101a804a,0xd008265097424d01f0065017404d,0x902915141441510154051,0x2031660918226086591944459114425909441820164051,0x210913c84d203c80d201c8052,0x20830d703580970258057015801e005c,0x221201b40690194061,0x124a4120984061,0x82148180588062] : List ℕ)[j]?.getD 0
private def w134 (j : ℕ) : ℕ := ([0x30143404c010988062,0x24814018070,0x940988562050854204070,0x8418070,0xc014070,0x90182590960078,0x9804078,0x8c08c9d306089d2060085,0x221122b88a6223888602b80a60238086,0x124989048300618086,0x8185c9662598101218086,0x2016c05098b2408089,0x28305008089,0x881448a054008a,0x5581442aa0a2808a,0x5556405811579a54414100aa808a,0x22424655191425509106541910254091,0x30220f443910b4429107441910344091,0x204a0644091,0x220a2244091,0xa018091,0x9104092,0xe004092,0x5581442a202a80a2] : List ℕ)[j]?.getD 0
private def w135 (j : ℕ) : ℕ := ([0x220512880a2,0xa0601e7071c10603840c1,0x241868898e3608922240880c1,0x28031f406d017404d00f402d007400f0,0x240a4ec53054c051b546c510544040f0,0xfc8190103,0x3e2098041c106,0x2019882497624d887020c0106,0x3c20b0601890f2018109,0x90199796565939646587061418306040109,0x22507205881600410a,0x88157bc5ee579c5e653bc4ee539c4e6519d42408421ca470914b450d04b410d,0x8098111,0xc808111,0x284116485120648112,0x8184112,0x8a04112,0x820d11c44501540470114,0x808d31444503140550114,0x38021ed47b11cd47311a406100494121,0x90189f126c48900584121,0xc050dab368cd2b348cc0106a81a204a8122,0xa24076718946210d9c2250884142,0x3ffaa1055091421508142] : List ℕ)[j]?.getD 0
private def w136 (j : ℕ) : ℕ := ([0xaaa0a21014150,0x2a021084150,0x9024a222088150,0x22427655d917040d953644c100614181,0x242268412100624181,0xa0c178358053874e0d2010618182,0x28050688182,0x20311608182,0x806624146e903840c0182,0x3e20d0081c203,0x1542450482d203082c203,0x1f084c0203,0x15509440a2f283c82a2028205,0x21224814ad529548d02140205,0x1f88460206,0xaaba2085100924209,0x8448e0928246090924209,0x20320924209,0x17d85f28641e2b682562b4824e2b282462b1088209,0xa14305008a820a,0x214208742190854211,0x2c020c643150c442190854211,0x204a1c5471118546110c543110854211,0xffa10a1954654185461409542540854214] : List ℕ)[j]?.getD 0
private def w137 (j : ℕ) : ℕ := ([0x2182738d841338c84112884820870214,0x290119f867618f846a118842a1088214,0x28061ac46a118c46210ac42a108c4221,0x1548450222,0x1554d040222,0x85048862208230,0x20266d452494904b512440241,0x20916929a4249292422928a420928242,0x8094242,0x3fe881a08a49d1270495125009d02700950250,0x28214208250,0xa0164056e69b926440b9a2e489100a28282,0x55430500a88282,0x7ffa9025ad56b45ac5695509542150152b54094290,0x30142108301,0x20191e187821c187020e183820c18302,0x20915c297024c293021c287020c28302,0x20192c08302,0x20430cd03300c50310,0x280a5dc57514c407711d444611104310,0xfe2310101c403,0xfe2310500c403,0x3fc8850403,0x20c210744151034405] : List ℕ)[j]?.getD 0
private def w138 (j : ℕ) : ℕ := ([0x3050103c40e101c406,0x8884d563358c5625408501218406,0x7c2130183c60e182c60a103c40e102c40a,0x3c20b0640550b440440a,0x22421054411,0x28411248412,0x1556141127849c1258494107841c1058414,0x5fe8608e1d3864a011070418,0x881557a54e947a50e916244890624088418,0x8c4108a4028421,0x81193904c412904840421,0xa0252101098422,0x808f20110a8422,0x208910d0430,0x830563650d930648191064018430,0x20913918e423118c4219186421118442,0xc840ce3331ccc322848811118442,0x2094358cc6324848211908442,0x228140e10303108442,0x808cc5831405501160450,0x13fa086154047811c0450,0x15d557470503aaca2a288882a2088481,0x552114322c8091a08482,0x5521141a08482] : List ℕ)[j]?.getD 0
private def w139 (j : ℕ) : ℕ := ([0x8c048622088490,0x808c490,0x810c490,0x2aa0a27d45f117545d1168418101504501,0x203154295021428502,0x20251f087821d0870217085821508502,0xf20341608502,0x808d5105140550,0x7fa1125804601,0x7c2190583960a5819602183860a1818602,0x280558896021888602,0x28111888602,0x20311b086821908602,0x280a5c416101c40610,0x7f090c080f201c803,0x124a41220b48252034805,0x20912038806,0x22113098c062098806,0xfe22906018806,0x9208955254491121548512054811,0x26026545911614581125449112144811,0xc808811,0x20252968a522868a1221688522068812,0x8284812] : List ℕ)[j]?.getD 0
private def w140 (j : ℕ) : ℕ := ([0x20232570954247091421708542070814,0x82858564108814,0x1542450209c826208c822,0x3fe264022c0830,0x8064842,0x80c4842,0x15524146a098822a08882,0x1e20582a08882,0x204326c099022c0890,0xffea04a20a3640c902640890,0x1ff0c8408c2,0x80c7030261c985260c981241c905240c901,0x22122504901,0x1e20586c059012c04901,0x209125889422488902,0xaaa2823540d102540910,0x21122884a01,0x1fc84320347805a013804a01,0x5559044a822888a02,0x7ffb0822944a502844a10,0x3ffa04a2ac0a9028c0a10,0x20267b65e997965e19432508941250093840a10,0x1ff8c240a622908a22,0x20864440c01] : List ℕ)[j]?.getD 0
private def w141 (j : ℕ) : ℕ := ([0x20893048c02,0x1558114c02,0xffe8908c10,0x788161c8270098825208c82,0x3ff0ff4a841003,0x3fc24308342450403d00e401d006,0x3fe2830401d006,0x55605170a982a602942a40a900a,0x1fc2250914100a,0x818911140750194055011,0xaaa88291114055011,0xa80911142e50b1426509140e50314065011,0x8129a1160452114445011,0x88198114445011,0x24416459912605981244591124059012,0x20835551514515141445511144151014,0x8215022,0x8849041,0x20234541050,0x3c80d1082,0x810d090,0x881950954051114425101,0x124a4124d853414c8530145851414485101,0xf883219024419102] : List ℕ)[j]?.getD 0
private def w142 (j : ℕ) : ℕ := ([0x3e20d04419102,0x281145a9162452914244a91224429102,0x201954895024489102,0x7ffa8144489102,0x20194c09102,0xf802d110,0xa049261492524148a52214825201,0x7e2130480d202,0xfe2218500d402,0x3f088c1402,0xaa8229d107141c1055415105141410,0x3fe8429801,0x1fe8449801,0x7fc80d2430600d802,0x55590158826089802,0x1ff240c8251802,0xa01a1066045810,0xaaa20a65419106141810,0x7fe881a062,0xff2094,0x1fc80d2190,0x7fe842a282,0x1ffa206,0x1fe2610] : List ℕ)[j]?.getD 0
private def w143 (j : ℕ) : ℕ := ([0x1ff2418,0x3fe2a10,0x1ff8a143050,0x1ffc7fd3030,0x7ff3090,0x7fc3210,0x7ffb00a,0x7f09840007,0x7f0864000e,0x7f0984000e,0xff0a44000e,0x1ff0c24000e,0x7fc17f090c000f,0x1ff0a14000f,0x1550c14000f,0x2064226c893206c813026c093006c013,0x3104086c213006c013,0x831011300cc013,0x2224064c113024c013,0x8428015,0x204aa088015,0xeaaa808015,0xc808015,0x340201f4079017405900f40390074019] : List ℕ)[j]?.getD 0
private def w144 (j : ℕ) : ℕ := ([0x230253f54c443f50c413f44c403f40c400e4019,0x2304016801a,0xe01001a,0x910801c,0xa40801c,0x2290719dc27408cc673110c273010023,0x808e28200b4025,0x201a24948250494025,0x555905002a,0x554941002a,0x921002a,0xa05002a,0x201324b082c04b002c,0x2c024ef12bc46f119042f109008b002c,0xd01013b0428031,0xa21037b0dcc23105ec14a0508031,0x8230b732d089420dcc3420508031,0x228400e8032,0xa0151424108038,0x21424210038,0x9210038,0xa410038,0xa210038,0xb011210012c043] : List ℕ)[j]?.getD 0
private def w145 (j : ℕ) : ℕ := ([0xf202c610d043210c043,0xd0080650154045,0x230233748dd22604dd11140dd0260045,0x1abaa20955d517515d417501815144450514045,0x8068045,0x219041990460198046,0x250828c4a1120c48110318046,0x2025304004a,0x2282157054c117044c057014c017004c,0xa8090fc42c107c40c004c,0x804c04c,0x8610253094805a014c052,0x82904520948052,0x302431488521148052,0x24928241148052,0x8608054,0x8c08054,0x9088054,0x9408054,0xc028054,0x82180780164058,0x88181d805600d801e0058,0x8c090d841600d801e0058,0x218201e0058] : List ℕ)[j]?.getD 0
private def w146 (j : ℕ) : ℕ := ([0x9411a7a69c9a1049c921001a8062,0x20943988c62298886219884620988062,0xc24086f21b880d2030062,0x28185d9d667559d467500d367499d167419d0030d902640590064,0x8448064,0x8214070,0xa014070,0xc018070,0xf20344a0d0831a0c4830a0c083,0xa8111f3474d15043cd0704140083,0x205252150851214085,0x204a66d508526d493020c0085,0x221262150852214085,0x8148085,0x1e2058061c186021c086,0x203142390860238086,0x290412e84aa126848a026808a,0x1204244008a,0x891008a,0x2130023808c,0x2032623108c223008c,0x200d8145a02600808c,0x8094092,0x9014092] : List ℕ)[j]?.getD 0
private def w147 (j : ℕ) : ℕ := ([0xa810092,0xc030092,0xc090092,0x212203700d40270094,0x7f20641260098,0x55091402a202a80a2,0xa0504a202a80a2,0x3aba80a44400a4,0x7f20345d115444d1114422ec8ba22e48b822cc8b222c48b01d105440d1014402ec0ba02e40b802cc0b202c40b0,0x81180b0,0x2814430d0c20b0c2c2030c0c2,0x281808900c2,0x2085904422203300c4,0x880c4c403500c4,0x203257114c447110c417104c407100c4,0xa8104d113400f003440d0,0x38040f483d00b481f007481d003480d0,0x3f202c13484d003480d0,0x90183d00b401f007400d0,0x2026a0913d247491020b400d0,0xfc8230103,0x308224949050494105,0x3e20b034149051414105,0xf88340105] : List ℕ)[j]?.getD 0
private def w148 (j : ℕ) : ℕ := ([0x209404a810a,0x2850421010a,0x2442043410c,0x1fc834012d04b010c,0x205214b050c04b010c,0x88918824208111,0x228405cc172054c15204cc132044c112,0x208c5549512454911215485120548112,0x20a45549512454911215485120548112,0x2aa08a14541540454114,0x7f20c4046c11a0464118,0x55811512a448832a04a8122,0x22847060c181060122,0x221454891221488122,0x20192108124,0x20912108124,0x8308124,0x8848124,0xa044124,0x2a1055091421508142,0x5557410053414c0514144,0x124a4124d111440d10144,0x90898052014150,0x300c3888e022808150] : List ℕ)[j]?.getD 0
private def w149 (j : ℕ) : ℕ := ([0x20234210150,0xc030150,0x280c574959251c145050c14100e08182,0x221156091821608182,0xa0916104840182,0xc08899d26708192060184,0x30122610184,0x3fc8830190,0x909340420c0203,0x552144480c203,0xa02a0a20d143050914205,0x20623e54f153a54e153240c100c14205,0x7c2130481d206081c206,0x155845068a18a82aa08a820a,0x20916939a0e611180408a820a,0x218408a820a,0x25026971a1d6871810093424c083420c,0x124a4122834a0c083420c,0xe04020f083820c,0x2882087020c,0x860820c,0x7fc90c020c,0x28445a6d69342290821844211,0x8610211] : List ℕ)[j]?.getD 0
private def w150 (j : ℕ) : ℕ := ([0x8230212,0x290208d0214,0x8608214,0x9018218,0x9030222,0x554305008b0224,0x8308224,0xa048224,0x280c0fc03700bc02b009c0230,0x201aa028230,0x86108180988242,0x281459092421908242,0x8430ed33b48c913240ad32b488912240242,0x9031a7249c90302908242,0xc02889019146440914244,0x30123914e442914a4419146440914244,0x211259112441910244,0xc018250,0x280c5acd6b25a8d6a25a4d6925a0d6824acd2b24a8d2a24a4d2924a0d2821acc6b21a8c6a21a4c6921a0c6820acc2b20a8c2a20a4c2920a0c282,0x1555c050aa22a28a820aa82a20a28282,0x30181a08282,0x3c80d0282,0x24124b912c44a912840b902c40a90284,0x9089bd46b5194464118446010290] : List ℕ)[j]?.getD 0
private def w151 (j : ℕ) : ℕ := ([0x2c040c0c302,0x20940c88302,0x7c81313034c09203440c303,0x3ff28900cb03240c30304,0x1ffcc8134100cb03240c30304,0xc04874c1d1070c0d303440c30304,0x280a5c113144c107040c50304,0x552144582d603502d403182c603102c403,0x6ff13fc8c1143340c0403,0x28125135445503540511344451034405,0x7c2130183c60e181c606103c40e101c406,0x891111010ac42a102c40a,0x201ac140e8e3238a84221040a,0x555704412c449110c4411,0x55571043344c913144c1113444911144411,0x1eec6bb882884416445111244411,0x228470494123048412,0x8890412,0x304210d0414,0x21221070418,0x224410a8422,0x5521141a886221288422,0x1548450422,0x2250329c8821094424] : List ℕ)[j]?.getD 0
private def w152 (j : ℕ) : ℕ := ([0x8c08424,0xc410e523908c5231086421148442,0x8a40d462410442,0x30243108442,0xc4088b020c0444,0x840ca902840444,0x2aa0a24440444,0xaaa8a08444,0xa048444,0xe040444,0x155610513e04f013604d011e04701160450,0x821855011c0450,0xf802defd1540450,0x1f204c120c482,0x32101218482,0x2205814568e5a192041228482,0xc050482,0x89414a452109021290484,0x8c4082a2088484,0x883192264091224408490,0x8418490,0xa018490,0xa14170f5c397075c19202143450c1414504,0x8a1151154405501444510] : List ℕ)[j]?.getD 0
private def w153 (j : ℕ) : ℕ := ([0xa2117335cc953354c90221c447101444510,0x7f890610063ec4fb03e44f903c44f1036c4db03644d9034407b11ec079016c45b01640510,0x88195505440510,0xf202c1e0c7821c0c7021a0c682180c602,0x31043a6ce9a3a4ce922260890180c602,0x47f41fd84321143808602,0x30421a146841814604,0x3e20983814e041814604,0xa44164e59190421830604,0x3ff28185810604,0x20263a40e101a40610,0x2484244c903204c803,0x7f890c0803,0x3c20d0203c80e201c806,0xfc2130203c80e201c806,0x3e20d07419c0664198063418c062418806,0x7f88c40806,0x555941080a,0x214260f182c607180c20f082c207080c,0x30123930e0c3130c0c2930a0c213080c,0x2112603080c,0x30062cc4b1128c4a1124c491120c4811,0x24066c45a1164458112c44a112444811,0x26042444811] : List ℕ)[j]?.getD 0
private def w154 (j : ℕ) : ℕ := ([0x88918534108811,0x228421cc872214c85220cc832204c812,0x2424684da126048a132848812,0x15524142888822,0x31043088822,0x8891cef73b9ce77399c6f71b9c6771998ef63b98e7639986f61b9867619904232f4cbc32d4cb432b4cac3294ca430f4c3c30d4c3430b4c2c3094c2422f48bc22d48b422b48ac22948a420f483c20d483420b482c2094824,0x804da6468918646090a6428909242190824,0x20522490824,0x250263f18f461f104422e08b020e0830,0x8830842,0xc840842,0x7ff30183118c442118844,0x24306f19ac667198c646090822910844,0x8848844,0xc090850,0x30142308882,0x200d90158ba62690384060882,0x23107399cc6729946451114245010882,0x15564146208882,0x98419264090902,0x124a48264319042430904,0x24182490904,0xc808910,0x5521143a08e022a08a02] : List ℕ)[j]?.getD 0
private def w155 (j : ℕ) : ℕ := ([0x201a2c94b242894a242814a04,0xf082c1b064408a04,0x1ffc88530442c60b102860a10,0x3ff240c6a41a102a40a10,0xaaa0a23110c04,0x2aa8829d5471511504140c04,0x7ff720434c4d303444d1030c4c303044c10,0x220a7245c907045c103244c903044c10,0x20263a40e103240c10,0x788161d0270099025408d02,0x7fc9031003,0x7f890c20d06015005,0xff890c1005,0xfc22905019006,0x28144aa928a48290aa422900a,0x2224502900a,0x3c20d0543950c503940c443910c403900c,0x7c2190403900c,0xa211231484511140c5011,0x811911140c5011,0xb0112d2494921243490924149012,0x2884454d152444d1124149012,0x28444849012,0x22424071018] : List ℕ)[j]?.getD 0
private def w156 (j : ℕ) : ℕ := ([0x55611462a98a260a982242a90a240a9022,0x5509441024,0x2c0241c1030,0xa811042,0x2c024911044,0x15559045044,0x8095ff4b041044,0x2c044249082,0x80c9084,0x8509084,0xa029084,0x2a045241090,0xfc8232034740dd02640d902540d502440d102,0x204a54155044415104,0x8099110,0x810d110,0x9029110,0x81485fd17f05f817d45f417c45f017745dc17605d517505d117424506809202,0x20525c1130c4c11204,0x8429210,0x3e20d05015404,0x2aaaa025051404,0x1f88461404,0x55561055049410] : List ℕ)[j]?.getD 0
private def w157 (j : ℕ) : ℕ := ([0x8309804,0x21066045810,0x244264c191060c1810,0x3f208c,0x7f20c4,0x7f090c2190,0xfe2250,0xfc2310,0xff2284,0x7fe2890,0x3ff2884,0x7fe3210,0x7fe3810,0x340801c0007,0x3f88860007,0x1ff0c0c0007,0x218101c000e,0x28211e40690184000e,0x8620015,0xb020015,0x1248c120015,0x7fe91200b702d8097025803700d8017,0x7fa188415d056405c0570158017,0x214148e921a40e901a08e821a00e801e] : List ℕ)[j]?.getD 0
private def w158 (j : ℕ) : ℕ := ([0x828401e,0x8880550023,0xa8405af16b458806bc188009c025,0x2301015002a,0xa04402a,0x1554d04002a,0x28410cb832c08b822c04b812c00f802e,0x8430031,0xfe806a0c800cc032,0x8a04038,0xb040128011c043,0x2508434d0c3414d043034c0c3014c043,0x2aa28284451014110c043,0xa048049,0xc240049,0xe040049,0x2c01092804a,0x809465a184004a,0x3ffa01aa84004a,0x3ff2910013c04e013404c,0x3fa032093424c03340cc013404c,0x80947fc90c034d0d3024d093020d053404d,0xaa8a0a055111441550544051,0x848448c1220052] : List ℕ)[j]?.getD 0
private def w159 (j : ℕ) : ℕ := ([0x31080284054,0x8424054,0x20318a4106f41b500e4030061,0x8c0580e603080e2030070,0xa00c3fc0ef037c0c200f402d0074,0x308105a0078,0x9404078,0xa00c078,0xe0202d30940083,0x3028221c885021c085,0x210a5040085,0x29011b6869a18400ca02a808a,0x980419e055011402a808a,0x1555904428a02a808a,0x7fa130023808c,0xa840421033008c,0xff2310223008c,0x94218412104092,0xa00d40802d0094,0x1ff24484250094,0x3018038c0e1029c0a5028c0a1,0x221816844a106840a1,0x261041040a8,0x88140a8] : List ℕ)[j]?.getD 0
private def w160 (j : ℕ) : ℕ := ([0x900c0a8,0xc4206b31ac460103c00b2,0xc0a061007141c103140c1,0xa4042fc0be023003300c8,0xe0406ed1b344e813202ed0b3420503a00c8,0x2c0103e00c8,0x80953d84c403d80c400c8,0x21092ac08b00ac00f0,0x8c040f0,0x24284d5d317455d11741510140c0c103,0xaa8228111,0xc0a0111,0x2448664d1122204112,0xa8051ba46690a84220112,0x7fa0c84448112,0x20507e0118,0x280a4a412101484121,0x7f20944ca932844a91280ca832804a8128,0xff229045b116844b112805b016804b0128,0x209144b112804b0128,0x24050ee821206a0128,0x280507c01b005c0130,0x300a30041f005c0130,0x220c75c5d5170414100584141] : List ℕ)[j]?.getD 0
private def w161 (j : ℕ) : ℕ := ([0x20250f203480720148,0x20136d219484d211482d209480d20148,0x9204b582840148,0x9205a106040148,0x34012220150,0x9024150,0xa030150,0x20612050188,0x7e20685649590464919016485900648190,0x34010920190,0x20296e419904e411902e409900e40190,0x29085a4d4904a4d090081c203,0xa14140c4a3d00c0a0c203,0x1fc8620203,0x28900834209,0x5521144824209,0x209128a8a0a08a820a,0x156051182820a,0x821420a,0x21880944211,0x218858452111844211,0x862167358cd27348cd02119486120948212,0xffa1480a48212,0x28214d7931e497921e40283540950214] : List ℕ)[j]?.getD 0
private def w162 (j : ℕ) : ℕ := ([0xff21880950214,0x250128f0a382870a1808f02380870218,0x28050ce031808e0218,0x5549440221,0x90442a809a826808a8228,0x809604528c05881220230,0x3018091c245090c241,0xfa0325b056414b052411b046410b04241,0x210a3954a411b544941050241,0x210520c0248,0x1111c044248,0x30301a04281,0x90320343020281,0x7ffb0122a34a8c2a24a880a3428c0a24288,0x5559045a884a20a880aa8288,0x3fc8431a916004290,0x9060301,0xf083418052014308,0x7f89140308,0xffa08c4c453100d443500c44310,0x2250723dc0f6221808101c403,0x3018381ce05301cc05181c605101c405,0xfc2230101c405,0xfc2230103840a] : List ℕ)[j]?.getD 0
private def w163 (j : ℕ) : ℕ := ([0x30212250890142840a,0x28111a3868c183860c123848c103840c,0x2211103840c,0x24988245121248412,0x5558504414,0xffc8c20414,0x30033070c181070418,0x8c4104a4120421,0x301432a48c12204428,0x8a05c7870e195064418506040428,0x1ffa04a12c0430,0x2025c01488814c0430,0xff33fc6830511d445510d441111c445110c441,0x7f88a40d493520c4915245481124448,0x1fe229051314481130448,0x20311320448,0xffe8c40448,0xc00c55413504d01150450,0x2aaa80a1540450,0xf202c1304481,0x5560513aa0e8832a0c881aa068812a0488,0x1ffa21472a1c8852a148832a0c8812a0488,0x8844488,0x2498824490] : List ℕ)[j]?.getD 0
private def w164 (j : ℕ) : ℕ := ([0x2498904490,0x1249c024490,0x22217371ccc67718dc55414d051411d04340cdc20304d0,0x30181c847011484501,0x30181d047011504501,0x1e20585404501,0x8184d8a3620d0a342058a1428508,0x22127435d096bc5ae36b45ac360047fc1fb87ea1f707d81f387ca1430508,0x8214f1a3468a122048508,0x7fc903208c35c0d30344057014c0510,0xa02571054407101540510,0x20311830608,0x44470113820608,0x8244608,0x5509140809,0x1550d040809,0x1542450602d80a6025803402c80b,0x30303830c0c283080c,0x2aa88a0811,0x280c852120120d0814,0x1ffc9820814,0x920487820e0818,0x9014818,0x3fe250822d48b422c48b020d483420c4830] : List ℕ)[j]?.getD 0
private def w165 (j : ℕ) : ℕ := ([0xffe806a60824d893424c893020d883420c8830,0x208375e197864e110831c0c3021c0830,0x260866d59b162d58b1421508124c0830,0x4929049a4d613500c2904841,0x7fe32103124c482124848,0x209129a0a4821a0848,0x240a4084850,0x788160881,0x90a104122588942248890,0x210922c88b02248890,0x1ffea01a10a6a418902a40890,0x300c3704d813504d0127049812504901,0xf88260901,0x8860901,0x302125309482430908,0xf082c190f642d0032430908,0x3fe24302520908,0xc204908,0x20893440910,0xff89120910,0x9024910,0x1fe84a0a01,0x1550c140aaa2828a08,0x8604e4c3920e0c3820a4c2920a08] : List ℕ)[j]?.getD 0
private def w166 (j : ℕ) : ℕ := ([0x1560512a20a08,0x21092850a10,0x1fe07ea1187805c013804c01,0x218178692103028c08,0x7c21303820c08,0x22117020c08,0x7e21305815405481d205401d005,0x3fe2818401d005,0x7f890c24506015005,0xff890a1005,0x7c213058254094825009,0xff0a441009,0x3fc2850403900c,0x1ffec01a11260b180c40b100c,0xa0312134845111404d011,0xaa822941550451114055011,0x240a60551114055011,0x2818518542550850614095021,0x24184885021,0x7ff285040a9028,0x221141b1028,0x804d028,0x2498825030,0x7ff9ffaa121030] : List ℕ)[j]?.getD 0
private def w167 (j : ℕ) : ℕ := ([0x3c80b1041,0xaa8a0a1041,0x7fe30188a411484125048,0x49290492484125048,0x808d2484321048,0x1fa0646205081,0x281152a148842a1088,0xa00d088,0x9025090,0x241847051814505101,0x9025110,0xa105110,0x7e2128780de01680da01580d601480d201,0x28184905201,0x208558212484829208,0x20914921208,0x80c5208,0xf202c5105401,0x28115821408,0xa03155054c151051c145050c1410,0x5549051808,0x7f204c,0x1ffa214,0xffca032214] : List ℕ)[j]?.getD 0
private def w168 (j : ℕ) : ℕ := ([0x1ff0c0c2430,0x1fc2610,0x1ff85fe2428,0x7fe806a488,0xffea01aa08,0x3fc2850,0x3fc2c10,0x1ffc80d3030,0x7ff3210,0x7fc3810,0x7ffb00c,0x7ffb012,0x554305002a0007,0x1ff8c0a0007,0x80c400e,0x7fc30308a4000e,0x2a1005ac14b04ac10b01ac04b00ac00f,0x842580b402c80b1ac04b00ac00f002c000f,0x1ff05fc2430834000f,0x3108225c893205c813025c093005c013,0x20c8045c113005c013,0x8128015,0x860801c,0x840c01c] : List ℕ)[j]?.getD 0
private def w169 (j : ℕ) : ℕ := ([0xc80801c,0xa1406ab12ac488088c023,0x9420a3728cca142840023,0x8230f333c40e333840b332c40a332840023,0x9420a3728d8a10009c026,0x22900520026,0x284840983360c40026,0x944124948bd22e4820026,0x309029bca6b2908a2f28aca0200b4029,0x894092f241882f2018029,0x554944002a,0x1550d040aaf2ab8a2f28b8a0202b40ac00b402c,0x5509140a2f28b8a0200b402c,0x380200f002c,0x7ff1ff6e0406ac18984ae10b82ae0ab022602b802e,0x81185391420031,0x208c20c8032,0x228840c8032,0x922117744dd10340dd00301d0034,0xa018038,0xc108038,0x2aa2828410c043,0x84a02d60a40046,0x201931188461118046] : List ℕ)[j]?.getD 0
private def w170 (j : ℕ) : ℕ := ([0xa0505221088049,0x8250e223088a222088049,0x20a24440049,0x209109a824a01a804a,0xa84004a,0xe04024f080c04c,0x84290510154051,0x2aa08a0154051,0x21222220054,0x34022220054,0x8428054,0x34082dcca73288897321cc8220544055,0xa018058,0x20192b88a6223888620b882620388062,0x22185389462438906213884620388062,0x44470110bb82ec0ba82e809b826c09a826803b80ec03a80e801b806c01a8068,0x124a4120da026805a0068,0x25084208070,0x900db0864213084420070,0x9030070,0xb0401af06b8128021c086,0x38080844086,0x25084218086,0x260243250890324089] : List ℕ)[j]?.getD 0
private def w171 (j : ℕ) : ℕ := ([0x554305022bc8ae22b488f223488c02bc0ae02b40ac023c08e023408c,0x9120092,0x9820092,0xa120092,0x1248c820092,0xc420092,0x7fc98218b762d9897625980202d40b40254094,0x240606e41b8066419802e40b80264098,0x204606e019802e0098,0xc8401a202a80a2,0x1560515ea90a21ea870818200a2,0xa0317b25c416b258413b24c412b248400a2,0x224244400a8,0x2c084ad92b2481920203c00b0,0x3f204c3ac0cb02ac08b01ac04b00ac00b0,0x81280b0,0x221827088c207080c2,0xc0600c2,0x804c0c8,0x300c3348c0203c00d0,0xc240b4b292094b2120103,0x7c81a0103,0x88601860498106,0x88c058f162c4820434109] : List ℕ)[j]?.getD 0
private def w172 (j : ℕ) : ℕ := ([0x98081690524109,0x8308109,0xff2230063010c,0x2032143010c,0x830810c,0x30281018111,0x8188111,0x2228165859206581920458112,0x12ab42ae0a2647511d40249140550114,0x90a11140550114,0x1eaa6aaaa0246750880554115,0x8908118,0xa0454080c88122,0x2250720dc82520d482320cc821208128,0x1f88320130,0x30182f08b4227089420f083420708142,0xf202c0f083420708142,0x200b882595665498146040142,0x229055ad54b50894020524148,0x7e20b00d20148,0x300c0888150,0x8218150,0x9028150,0x80a4154] : List ℕ)[j]?.getD 0
private def w173 (j : ℕ) : ℕ := ([0x220c35ccc0325cc80307c0170,0xa120596164858616081960648182,0x788160182,0xa0487a80ea038806a0188,0x8189f987661c103660c100e20188,0x9025bb24e411902ec88220e40190,0x202626405d01640190,0x1f084c160f502520f4024206,0xc4084900924209,0x2112083420c,0x8508ab928e48a820a0211,0x210c584d612484d212184c612084c212,0x210908c8212,0x210a1954654185461409542540854214,0xa00d39c4c711884420214,0x380208f02380870218,0x20430ce031808e0218,0x5521146020222,0xa060222,0xc240a2b200c228,0x1554c050228,0xc030242,0x28064440248,0x4929048248] : List ℕ)[j]?.getD 0
private def w174 (j : ℕ) : ℕ := ([0x9018248,0xc048248,0x9408249,0x1e20685a1d6865a092874a192821a1c6861a0c6820a1c2860a0c282,0x24186e09a824e092820e08282,0x1548451c287020c283020282,0x8508abd2a74a9920442ac0a30288,0x3f884c0c020a30288,0x38080c48302,0x28181f087821d087020d08302,0x243061090420e20308,0x1ffcc0c0308,0x20460c44310,0x2aa22881418406,0x55211438a8e0a30a8c0a18a860a10a840a,0x1ffd3ff6a1012b048c10b040c,0x84a14565149416504849211584521058412,0x492704814584921058412,0xc0a055411544541054414,0x23021070418,0x8c40caa2208428,0x492704836d8cb6241880612c0430,0x8908dbc36e0d3c34e098c262090c2420430,0x2118311cc46310cc42111c446110c442] : List ℕ)[j]?.getD 0
private def w175 (j : ℕ) : ℕ := ([0x1ff22901128448,0x283059392021130448,0x22123120448,0x2a888a0c5131405501144450,0x882855013504d01150450,0x882855013c04d011c0450,0x1e20585a094821a186821218482,0x220c33c8cb221c08301608482,0xc060482,0x23082108490,0x22034120490,0x3f208c5c0d702540d502140c502,0x30188320502,0x3ff221434a0d0814a0508,0x202361208481640510,0x29105aa962a43a10a840a0602,0x28125b2168859216081b206881920608,0x2218a0a17165c491021850610,0x202c1940610,0x5fe2418201c806,0x22186519906611980625189062118806,0x8066510633d8cb623d88b42190822124809,0x8609c1d60754144050809,0x80c8809] : List ℕ)[j]?.getD 0
private def w176 (j : ℕ) : ℕ := ([0x155251020a880a,0x20626455911605581124549112054811,0x220c244c912204c812,0x94208f222c889221c885220c8812,0x82251023050814,0x21223264c983064c1822648982064818,0x820ca1820e0818,0x9808818,0x218869cda72698da6268cda32688da2261cd872618d86260cd832608d82229cca72298ca6228cca32288ca2221cc872218c86220cc832208c822,0x55570142aa8a2a28a08aa22a0828,0x211222a0828,0x8119ab96ae1a3968e120822c48b020c4830,0x492704830d0c3020d0830,0x88191103124c482124848,0x3ff28188a40848,0x210a2150850,0x3fe2428655d953615d853401d0032540850,0x9088850,0x1558144888,0x8848888,0x8c08888,0x250248a520940a50092250890,0x220a3640c902640890,0x210972c98b240990223240890] : List ℕ)[j]?.getD 0
private def w177 (j : ℕ) : ℕ := ([0x300c2c0cb02240c902,0x8245d2a64a962850a122840a0902,0x98219f265c90f042c107040c0902,0x205224a0908,0x22142620908,0x20867c21d086c219083c20d082c20908,0x24422a30a882830a08,0xc048a08,0x204a7841a103840a10,0x231072adcaa70adc2a408d0223220c08,0x4fcd1f38641e2a70a92224088c08,0x8908c10,0x7f89221006,0x7c20d0602d80a402d00a,0x3c20d0403900a,0x3fc2910403900a,0xff0a84100a,0x809911143450914145011,0x20c8445d116444d112405d016404d012,0x218850594124059012,0x2aa28284149012,0x20c248e5238486521840e50384065018,0x21424065018,0x24224071018] : List ℕ)[j]?.getD 0
private def w178 (j : ℕ) : ℕ := ([0x830903c40e1018,0x241843890a24189022,0x280a49c123148c107040c5030,0x280a54c553050c543044c513040c5030,0x8129030,0x281451894424189042,0x201953094424309042,0x820d3784da13584d2117845a114841e10684161048,0x9061ac26a098c262092c24309082,0x1f20584609082,0x5559045a886221088,0x242862498904a492904249090,0x28144ca93224c2930244a91224429102,0x28184889202,0x84496084921208,0x20134921208,0x1ff8a241208,0x1ffd7fe690848592144849210,0x850929048c1210,0x28485259492521948250594125019402,0x7f2098780de02700dc02680da02600d802,0x1ffca0320946025808,0x20526821808,0x7ff24486051810] : List ℕ)[j]?.getD 0
private def w179 (j : ℕ) : ℕ := ([0x3e00d6841810,0x3f202c,0x1fc80d20d0,0x7f890c20d0,0x7fc883208c,0x1fc80d2130,0x1fc2250,0x1ffc80d2890,0x4923208,0x5557050,0x1ffc7fd3810,0x7fe3408,0xf082c0007,0x818400e,0x828400e,0x7e0948000e,0xfe0a18000e,0x806520d4034d60258056008341e0058000f,0x3e0898040d102c00f,0x98211e046811604480015,0xaa8288015,0xfe0a180015,0x1fe0c280015,0x1e0868101b405d0160078017] : List ℕ)[j]?.getD 0
private def w180 (j : ℕ) : ℕ := ([0x7e0928001f006c019,0x2484258887b218817b058807b0188019,0xa08801c,0x1fe0a18001c,0xfe0988101a405801e,0x2244068c123028c023,0x8131623508d223408c423088c023,0x204cc050c2b3020023,0x4923048109c426009c026,0x20c800d8026,0x24480498026,0x8424026,0x891002a,0x288415c453111c443105c413101c4031,0x2a88a2144541144450154045,0x2c08451d146411d046051c146011c046,0xd080a4f2938a092820046,0x34040888049,0x924a090049,0xaa0a880049,0xc014c7a30c047a10c004a,0x80a4054,0xaa8228054,0x24242968a58216885809682580168058] : List ℕ)[j]?.getD 0
private def w181 (j : ℕ) : ℕ := ([0xa0842860a10058,0x8094058,0xa061af36bc58f363c55a44be50f9428075f1d7455f1574504096c259016c059,0x842867511842750850061,0x23044060061,0x2a081188062,0xe01016905a007801a4068,0x23042220070,0x8430070,0x8424070,0xc8808dd23348480254085,0x38081bd46b518c04f512d44300314085,0x203143190860318086,0x24602e3ca8f281838f0a3c2060624089,0x20640a24089,0x20342224089,0x20642224089,0x8485804026808a,0x28095ad14200b502940350094,0x1249c024db432d0c200650094,0x1554d010a08028c0a1,0x1554d0102aa0a880a2,0x340807d01e406900f403900a4,0xe0200a4] : List ℕ)[j]?.getD 0
private def w182 (j : ℕ) : ℕ := ([0x88500a8,0x89100a8,0xa1100a8,0x8424ab022c02b003c00b0,0x240622e480903c00b0,0x1f947e4988101a40280c4,0x80508280e0,0x90810180e0,0xf80340e0,0x3820145c515141c505045c115041c105,0x1e206826149050614105,0x90289f527949b526948f023808b02280105,0x2a888a0106,0xc05052b142c50904ac129042c109,0x24144b812600fa836a0b8010a,0x80c4d4e3210c44301010a,0x2822473118c063010c,0x34200e7439c0a242880550114,0x88858884220114,0x9181b1d646131d4460b1d246031d0814118,0x89111212220121,0x2a0846d50944050121,0x308804d81320498122,0xd0108492024122] : List ℕ)[j]?.getD 0
private def w183 (j : ℕ) : ℕ := ([0x38084924124,0x8320124,0xa120124,0xc028124,0x2c080ddc3750cdc335081c20505c0130,0x209815185440518144,0x2064d0801c40550144,0x2aa22280554144,0x22241564558152454805641580524148,0x209415285480528148,0xc22020505c81700588160,0x90a13c447111840f103840710184,0x1249c1208301610184,0x12202024184,0x1560452620188,0xd010188,0x220c06841a0,0xa01901807801a0,0x805a430081c206,0x30a011244090c18206,0x7881a0206,0x1e0858020f083820d082c207,0x7821a0085c2160854207,0x20a40924209] : List ℕ)[j]?.getD 0
private def w184 (j : ℕ) : ℕ := ([0x30240924209,0x24240b2c2ca0a2c28a092c24a082c20a,0x1f084c020f083820c,0x7c21a0483020c,0x20680854214,0xa08540809582540858214,0x30241964658186461809642580864218,0x8191619586121948606191860218,0x20464ea51884420221,0x1560452220222,0x24484210222,0xd020222,0xe020222,0x8520224,0x55570050aa0228,0x20860ca0228,0x8250228,0x84192302220230,0x210a48c0230,0x310832c0ca01280244,0x21841084248,0x80c588662108862210248,0x84c188562118056010248,0x924a410248] : List ℕ)[j]?.getD 0
private def w185 (j : ℕ) : ℕ := ([0xc090248,0x210c0b80260,0x8230260,0x30282e14b842a14a840e143840a14284,0x20626a358080a14284,0x84192e94b252c84a202a90a24288,0x24928241b206880b20288,0x84302a0,0xc0302a0,0x1e20680c18304,0x20986d99b646c99b2460898200d10304,0x24054fa93e84da936843810600c28308,0x20256d21b084d213082d20b080d20308,0x8219b3860c133840c0308,0x8225c746e39b8c60198041fe07b81de473911c04300e20309,0x9030ba02d80b200f803a00d80320,0x28050fc0320,0x1f084c16051814405,0x20347125c0951254093124c091124409,0x80c9c4d651184431349442110409,0x20c47ce5f2978e5e295024f393ca4e3938a4b302c80a302880409,0x8098409,0x8190409,0x222413684ca126848a112840a] : List ℕ)[j]?.getD 0
private def w186 (j : ℕ) : ℕ := ([0x3c20b03c3cf0e383ce0e2814a04142840a,0xa05152b50ad3214885121408440a,0x8c118a0608040a,0x1f0868040f103840c,0x3220153050c113040c,0x21097bd1eb479d1e345ad16344a812203150c141150414,0xf821601068418,0xc410cf933e0cb932e08e123808a12280418,0x23084210421,0x8620421,0x8430421,0xa210421,0x230410ac42a108c422,0x2498824ca62210422,0xe010422,0x2a0810d44341094424,0x210970914243090424,0x208510a8428,0x208618a0428,0x28055de173858e120815c053011c0430,0x208551e12484120430,0x21222220444,0x2aaa8224a20444,0x84a0444] : List ℕ)[j]?.getD 0
private def w187 (j : ℕ) : ℕ := ([0xaa888a0444,0xaa8a0a0444,0xa060444,0x9262092480484,0x28604420484,0x15dcc110eab3aa8ea93aa0a232888a212880488,0x1e20685410504,0x30a03d30a442810508,0x280556a12a04280508,0xaa2288345cd163454d073418d05305c917245891524509072418905205c517,0x3204348cd223484d20148c5221484520,0x7a0167c81d205c815203c80d201c80520,0x204a3480520,0x2aa0a27815e0458156043814e041814604,0x21281910604,0x7881a0604,0xc180f0c2410608,0xc090608,0x1558414620,0x222470258093024809,0x1f82460607981c603980c207881c203880c,0xf82260205c8162054814,0x30883058c142058814,0x222462618182260818] : List ℕ)[j]?.getD 0
private def w188 (j : ℕ) : ℕ := ([0xff89180818,0x805b01438a8e2230a8c2228a8a2220a8822,0x9820822,0xd020924209c8262094824,0x812892420d48342094824,0x202640650183b90ea43990e243390ca43190c242b90aa42990a2423908a42190824,0x224422e88b822a88a820e883820a8828,0x210622a0828,0xaa22283514d443114c4425149442114844,0x30222114844,0x202371118443110844,0x320425249482124848,0x2818826196665911064410860,0x262067358cd44250092310884,0x15484512224088888,0x55590512224088888,0x9810888,0x558114aa026a09a022a08a0,0x8059dfb77ccaa022a08a0,0x8130aa026808a0,0x9221b146c119146410b142c109242450904,0x26046465918642590824649182424908,0x206466219082620908,0x8185f0c6c312043420908] : List ℕ)[j]?.getD 0
private def w189 (j : ℕ) : ℕ := ([0x8230920,0x8830920,0xc014920,0x7e21182814a04,0x20296810a04,0x8190a08,0x1558415a286880aa828a0a20,0x204a7895a254014e202a80a20,0x240680594082a80a20,0x8428a20,0x20a13058c143018c04,0x808dddc7731cdc73311d8472115845210d843210584120c04,0x204a74d11b046811304480c04,0x1f88460c04,0x3f08981c083030c08,0x208530a0c20,0x8814c20,0x7e01a4180f99,0x7e2098401d006,0x2aa2828401d006,0xa08504a403900a,0x3f824a0407901c403900c,0x2860583960c503940c483920c403900c,0xfe0b08101d407100c] : List ℕ)[j]?.getD 0
private def w190 (j : ℕ) : ℕ := ([0x242446611184261018,0xa031022,0xb021024,0xb01103840a9028,0x220656a152852a142846a112842a1028,0x240c45c917044c913041c907040c9030,0x7fedffaa121030,0x2aa08a5111044,0x808d8445551044,0x242449210c94125048,0x7881a1084,0x84a1084,0x9821084,0x2aaa80a4511104,0x9061104,0x280c5585560548552045851604485120,0x22054681120,0x7e0196481120,0x1e20685a116044a152844815204,0x80d1208,0x8191208,0x7e0164a81220,0x204c4c81220,0x2aa28285551544545150451514445051404] : List ℕ)[j]?.getD 0
private def w191 (j : ℕ) : ℕ := ([0x206250714185031408,0x204c70c9c307089c2050c94305089420,0x202964519046051804,0x5561056a21a086221808,0x3e00b6c81a206481820,0x7e00b,0x7f89062188,0x1f82260,0xfe0a182320,0x1fe2508,0x3fc286086828a0,0x2aaa80a,0x7fc2c20,0x3fe2908,0x5557104,0x7fc30a0,0x7f83220,0x2aa28280540007,0x8320c200f00007,0x1fe0a3014385080007,0x2a82a20017404d007400f,0x3f02c4076c1da07480db03680d30348000f,0x1fc0e100015,0x3e0898001f006c017] : List ℕ)[j]?.getD 0
private def w192 (j : ℕ) : ℕ := ([0x7f838201b7c6de1b6c6d71b4c6c81b002df0b782db0b20017,0xf0234000f403b00e401f007401b,0xf822c0107441b106401f007401b,0xf022c0107441b106440d007c01d,0x7821600874219083401d,0x1f0264000f803700bc02e00b4027,0x3801150002a,0x155841402a,0x1fc0a50003c00d402d,0x284106b81ac04b812c02b80ac00f002e,0x3f02c4040d503400f0035,0x30030700038,0x1fc0e100038,0xe080049,0x230101f006e01b005e017004e,0x21030a80054,0xe08055115144510544055,0x301249b926a499906e41a90664188d81260458109e827609c818101f807a01d8072,0x920506809a0078,0x788160083,0x242267558d542149d525408d52140085,0x1550c140aaf2ab4aab22bc8280a1c2850a0c087,0x554245022840a1,0x8c0484621100a8] : List ℕ)[j]?.getD 0
private def w193 (j : ℕ) : ℕ := ([0x8845c44710154051100a8,0x220515000aa,0x88158d862e18b042e10b022e08b003c00b8,0x3120032c0c9030c0c1,0x9405b0f6c35b0b6c25b076c15b036c0590f643590b64259076415903640530f4c3530b4c253074c153034c0510f443510b4425107441510344040e0,0x90240e0,0xa0440e0,0x1111c0440e0,0xa4040f8,0x1757555f04426ec9b322a08a0044c103,0x224442c10a02424109,0x4440888111,0x81192a04280111,0x2a888a0111,0x810de9b786c124,0x1ffe818b4200d483420548142,0x82245541510144,0x3ff24246d2194a652184a4528b482528948212814a,0x2c010a80150,0x8284150,0x808c154,0x8884154,0xa421207480d007400cce831a08e821a05e815e056807e01e805e0168,0x492720126909a022901a4] : List ℕ)[j]?.getD 0
private def w194 (j : ℕ) : ℕ := ([0x280948801c0,0xa0451a8468116845801e0,0x3c20d00834209,0x5509140aad28b48a42090209,0x85092354090211,0x208571019405500222,0x8245a6661092664108224,0x1554c110a2a28a02a808a8228,0x15585042a808a8228,0x155590450464110a280aa0228,0x55564412aa0a2a28a022a,0x21212938a4a2918a42093824a0918242,0x281142910240928242,0x21033290ca02280248,0xc084248,0x3009154045411402a0,0xa015819602d809407500d15002a0,0x810dd5e55782a0,0x7fc31202b20ac023202c8,0xc2808440c4c3110c0c301,0xf202c5cd484212d0301,0x8980c073014417105440710143c0,0x3f80c43c0,0x1e08680403] : List ℕ)[j]?.getD 0
private def w195 (j : ℕ) : ℕ := ([0x1f08340409,0xf8232050654111064411,0xa140421,0x1248c120421,0x84170113490c241490424,0x284842450811490424,0x8245e6878a1c686900428,0x8425e7271c9a42610967251c92424108430,0x2aa0a25515541511544115145411114441,0x8488441,0xc0c0cc7330c8811118442,0x2aa82891114404444,0x30601604481,0x305032a492820a0481,0x15485114ab52a502a40a0481,0x1f804c7c01b806c01a8066017804e0,0x302215445411444501,0x62fd0bf80c9a9f6a6d0854204540,0x1fc8310e033804c03280c603,0x224440ed03940cd03140ad029408d0213f00f402f00740,0x7f091817b4202c803,0x3c20b0241c905201c805,0x7c20d02034809,0x3e08980809] : List ℕ)[j]?.getD 0
private def w196 (j : ℕ) : ℕ := ([0x1f824c0207c81d206c819205c815204c811,0x155545561412aa8aa228a8a2222a88a220a8822,0x15524142aa8822,0x900d86c619182c609092421b086420b0824,0x9262412490824,0x3ff280c8910830,0x88450a44090842,0x220575e1c7865e187844a10283140850,0x3120220c881,0x9109ab96ac5aa96a8522022648912224881,0x7e8130881,0x15559404aa028a08a8,0x24486ecdb3348c922240c90222604901,0x3f20c87c05b016404f012c04901,0x20854900920,0x558114920,0x12498824924,0x20c278b5e2550a14202814a01,0x558144e223880aa02888a20,0x55214478ade29788de2148252013088c20,0x49270093280c20,0x7821a0501d403401d003,0xf0834180b600d7b74efd3b7402d003,0x7881a19054415005] : List ℕ)[j]?.getD 0
private def w197 (j : ℕ) : ℕ := ([0x212241550514055011,0x7ff284440e1030,0x82852484521048,0x21054381060,0x1f2064420d081,0x20917fc2c407efdfbe7e7df3f76fd2a14a8128148850a1,0x20c164c192044c1120,0x88855405141150,0x57614158896204889220,0x7821a05045401,0x7fa0865d256015525401,0xfe8309401,0x1560515089420,0x1560455881420,0xf08341801,0x3e08581801,0x7fe21486089820,0x3f08941fbf,0xfe2128,0xfe2148,0x3f02940,0x3fc2940,0x5503440,0x7e09180007] : List ℕ)[j]?.getD 0
private def w198 (j : ℕ) : ℕ := ([0x2620070000e,0x1ff0a9004b010c000e,0x2a82a20150000e,0x3fc20d0a30000e,0x38200920015,0x22421480015,0x1e08680015,0x8508015,0xf822600078017,0x1f024c0205c816007c017,0xf82320105c017,0x3840188001c,0x8505c226089422408801c,0x830801c,0x28095b015c053007c01b005c000f402d007c01d,0x3c08d0003d00ec039007c01d,0x2520017404d007c01d,0xf022c0107440d007c01d,0x30210e583160a582160658116025801e,0xfe09281940250001e,0x3f02c4000ec03a00dc03600cc01f,0x7e0928001f,0x55034400afc23f087020c028c023,0x3f8ea4044fd12f40fd02f407100c048c023] : List ℕ)[j]?.getD 0
private def w199 (j : ℕ) : ℕ := ([0x1fc0c30314000fc03d00dc03500bc02d009c025,0x5543050029c0a5009c025,0xf02340209c825009c025,0x28504810029,0x8216c40021402a,0x5509141805201402a,0x1542450421002a,0x2504490002a,0x8a1002a,0x1540c50083620b882c00f002e,0x7f017c08d0344000f002e,0x8c1084a0128031,0x28050700038,0x3c08d00038,0xe010038,0x3024a090043,0x203111384460138046,0x20a111584460158046,0x10840888049,0x30a02c50b042810049,0x28224210049,0x221405a814a01a804a,0x9210128014c051,0x8a10c7930a087920a0051] : List ℕ)[j]?.getD 0
private def w200 (j : ℕ) : ℕ := ([0xb0111a844a10a840a0252014c052,0x2a82a201170458113005c,0xa81107103c40e101c4061,0x208c05c416101c4061,0x230411e847211a846201e807201a8062,0x8c10070,0x20623254c85225488512544850254085,0x20294a190860a18086,0xc0c08861500086,0x8c80842023408c,0x1248c1204b7129c41610180a1,0xc4106e919204e911200a1,0x810c0a4,0x380405400a8,0x5581440a8,0xc1080a8,0x28051ae06b012e04b00ae02b003c00b8,0x320421080b8,0x7f8712003140c1,0xd080bc527149040b242c103240c1,0x28284f552d543043d50c502d508500c1,0x223050100c2,0x212133108c413100c4,0x98800c4] : List ℕ)[j]?.getD 0
private def w201 (j : ℕ) : ℕ := ([0x20947811c04681160438101f0076c1da07641d8074c1d207441d006ec1b906cc1b1036c0d9034c0d1,0xa8100e0,0x90191d046c01d006c00f0,0x3e20c8741dd05641d905541d505441d105341cd05241c905141c505041c105,0xaa82899456100105,0x210380a4bc627188c00c18106,0x30420cf032c0c7030c04f012c047010c,0x2061067018c047010c,0x89091bc44f10b040c010c,0x20436cf1b346c71b1464f193464719144cf13344c7131444f113444711142cf0b342c70b1424f093424709140cf03340c7031404f01340470114,0x830913404d0114,0xa1045b614d84a21088114,0xc810d6924845691120121,0x320437c4de133405f117844d01300121,0x220c4484121,0x28840920122,0x8148124,0x9108124,0x9210b7824a03780940128,0x55574040d643510d2434105641510524141,0x88511634088141,0x2c040f283c20d2834207281c20528142,0x3220355cd563054c14155c55610544140528142,0xaa828954445105440550144] : List ℕ)[j]?.getD 0
private def w202 (j : ℕ) : ℕ := ([0x88149e82280148,0xc0a02070818150,0x28050a80150,0xaa82894051014150,0x9210150,0x213065899604589160183460c18146040780162,0xa14118546104280614184,0x1249c120db430c09b626d08300618184,0x22501610184,0x3e80c81c0,0x90301c0,0x90181c0,0x3e20d0081c205,0x21226b55ac563018400854205,0x30423e94ea532807a51a944a00c14205,0x2aa0a219545501140205,0x1f88521207081c206,0x7e21281818206,0x30600a50214,0x90309502140222,0x24c0607581c605581440710154050222,0xa3013264c912260c983240898224,0x24412cd0b2428d0a240cd032408d0224,0xa1102a808a8228] : List ℕ)[j]?.getD 0
private def w203 (j : ℕ) : ℕ := ([0x2c040fe0230,0x830863c1030230,0x24302b38a4e243080c0b08242,0x242849152440914244,0x20943488c223080249,0x8489fd77f1df9f7e5debf7add25149252413f5c251,0x30501a10284,0x300521082a0,0x1554c1102a8,0x30142dacb692d8cb6121248410c88320,0x3f881613202c80320,0xa90100c10843c0,0x8941c2f70b9c2d70b1806601042910a03c0,0x28145d013401d003c0,0x3e20b05014405,0xf82260301cc06101c406,0x284156f15ac54f152c4681120107040c,0x12482410421,0x8a118504140421,0x8118421,0xa21062210cc432108c422,0xc1085b816a053812e04a810e0428,0xa0160513eb0f2c2c1090412a0428,0xe0104b812c84b010e843810c8430] : List ℕ)[j]?.getD 0
private def w204 (j : ℕ) : ℕ := ([0x280c5d8d663558d46348890221504441,0x22145709542530944217085421308442,0x8a10c523108442,0x8484444,0x2a888a0444,0xc088444,0xc0905501144450,0x8414460,0x24989049201250484,0x812910412844a0,0x20627c11d045c115043c10d041c10504,0x20a4a28174655190421c10504,0xc300d3e34f0d2e34b083a20e082a20a0504,0x8149d246080504,0x8214f6835a0a482120520,0x1aafa0890854014540,0x8290540,0xa0c0540,0x20c858dd635589d625408d0211850604,0xa5016ac5a910a84280604,0x21062300620,0x88859ce671954047011402038806,0x2430633984e49210482218806,0x2062607180c207080c] : List ℕ)[j]?.getD 0
private def w205 (j : ℕ) : ℕ := ([0xf822603054c143014815,0x1ff881630c020f883c20e8838207881c,0x30442c84a212484821,0x20943484c212484821,0x300c2888822,0x889104132f8cbc32d8cb432b8cac3298ca430f8c3c30d8c3430b8c2c3098c2422f88bc22d88b422b88ac22988a420f883c20d883420b882c2098824,0x81449242098824,0x810c92420d0824,0x8504824,0x8890842,0x300c3780d603380c6027809602380860,0x34042b80a602380860,0x30053180860,0x89098bd62f18ad40e10282214884,0x25202a58a942a18a8422588942218884,0x5509140aa822a08a0,0xf082c0904,0x1e8058920,0x8310920,0x22063540d402540940,0x8509e245080a04,0x1f8034f203880b202a80a20,0x24246d21a486900b482920a40,0x30603c10e043410c04] : List ℕ)[j]?.getD 0
private def w206 (j : ℕ) : ℕ := ([0x20c13088c20,0x1558114c20,0xff888c10053120c40,0x22247541d403540d403140c40,0x7821604815005,0x3f08c8100e401d006,0x20615019006,0x3f02940407d01e407501c405d0164055014,0x55564416051014,0x55214468858214885021,0x8311022,0x28414e913244a9122446911244291024,0x288440e1028,0x8431041,0xaa0a281041,0x24928245109042,0x222145311444131044,0x909184961212484125048,0x80c5248413904c4129048,0x208c51854604185060,0x240c4381060,0x28064a810a0,0x1ff0c1825204b212c043210c0,0x212149210c8] : List ℕ)[j]?.getD 0
private def w207 (j : ℕ) : ℕ := ([0x286046151844415104,0xaa8a0a1104,0x8819120,0x8a1154045891604509140,0x55564056f41bc06d41b4067419c065419404f413c04d4134047411c04541140,0x15549051140,0x20624815204,0x3c80b1240,0x8251240,0x8489a414925241,0x20437651d847451d047251c847051c045651584545150452514845051404,0x20625411404,0x810d7a05a8162056815205281420,0x15604556815205281420,0x20857081420,0x8291c4171015405105440,0x1e8059e4071016405501440,0x24606631984643190462318846031804,0x20466481820,0x8219840,0x3fe2448,0x3204,0x7f0318000c400e,0x28301f006c0170000e] : List ℕ)[j]?.getD 0
private def w208 (j : ℕ) : ℕ := ([0x7e091821a07dc5f31604000e,0x3f828c0407500d007400f,0x80a55102a00550144000f,0xf0834000f,0x7f0348000a8015,0xfe092828a04028015,0x3f029804028015,0xfc0a30102a40a0015,0xf80a60001e006c017,0x7fdb0a0106c4171058413007c017,0x3e0868141f507941b5020017,0x3f824a0a28001c,0x7f821a0ca0001c,0x1fe0c30001c,0x7e0348000f403b00e402d007c01d,0x8a0403a00d801e,0x7e0928081a205801e,0xa21027b09e425000ac029,0x2a100700029,0x248460458101f0002a,0x1fc0ca00d503440c50254002a,0xfc0a601f55405002a,0x1f80d200b7d2ddcb752dbcb6e2db4b6c2d34b3d2cbcb2d01fc07d01dc07501bc06e01b406c013403d00bc02d,0xf80a601b776dbd03640b8b772dbc03c00d802e] : List ℕ)[j]?.getD 0
private def w209 (j : ℕ) : ℕ := ([0x7809601ef77bbc03c00d802e,0x280a41d507440d50340e0007501d0035,0xfc0a300038,0x1fc0e200038,0x3e02c8001e807601c805a00f803a,0x7809a01df777bc07401b003c,0x1f80d20003c,0x30a01c483120848049,0x82913124c412124840049,0x7f80c4c4a212844a0e0004a,0x22847a81e806a81a805a816804a81280055414f053814d053011f047410f043404d,0x8830db03640cb032409b026408b0224004d,0x38080e000710154051,0x242867458d162001510154051,0x242867458d162001550544051,0x8c218d7634d0d7434d08121588520158052,0x30090a80054,0x240a0e00054,0x2a88a20054,0x2aa8828054,0xaa8a0a0054,0x882898526108852210070,0x20862420070,0x8230070] : List ℕ)[j]?.getD 0
private def w210 (j : ℕ) : ℕ := ([0x8224070,0x1e0268077dddef779ddb741d106c40d0df701f0074,0x21283a5ce101a5c610021c083,0x220c15404f3134c4701140083,0x91202b508c0085,0xa0c14cd42144cd1120085,0x884998d46351082214085,0x2c0844450110298086,0x30303234c89223488912344890234089,0xc0c008a,0xc0c008c,0x3408024c091,0x21285255491425509112544910254091,0xe020091,0x8830092,0xa420092,0xd020092,0xe020092,0x260806581940258094,0x9024094,0x1248c120094,0xa4406a918200a1,0x85218b5605981422d481620500a1,0x5553050028c0a2] : List ℕ)[j]?.getD 0
private def w211 (j : ℕ) : ℕ := ([0x2aaaa0807c81e206c81a203c80e202c80a2,0x34082bc8ae22ac8aa223c88e222c88a20bc82e20ac82a203c80e202c80a2,0x230822c88a202c80a2,0x2aaaa0802c80a2,0x300c04440a2,0x260806dc1b6055411504500a2,0x260806d815404500a2,0x2aaaa0816c855014400a2,0x214872d94b64290cb630484b610480a4,0xc420cb430400a4,0x8c400a8,0xa4400a8,0xa8400a8,0xc8400a8,0x280c03c00b2,0x31080bc42e10b442c103c40e103440c1,0x88c09ce272890803180c2,0x381017ac5cb14244eb132c40903880c2,0x380804440c2,0x90311100b080c2,0x260807181c403180c4,0xd0201f404c00c4,0xc0485cc14200c4,0x38100ba02c803a00c8] : List ℕ)[j]?.getD 0
private def w212 (j : ℕ) : ℕ := ([0x88440c8,0x5561417829e087029c083828e083028c0803c40d1,0xa03011304480e0,0x984090d242480d20240e0,0x8829911644091124400e0,0x1f804c0e0,0x88300e0,0xa0300e0,0xc0600e0,0x210c13400f0,0x209105a814a04a810a,0xa05108104a810a,0x20c43c28d0a2c2890a1c2850a0c2810a,0xa04538e4a0838e0a0810c,0x8230111,0xa210111,0xc220111,0x30c03c68e082c68a08044c112,0xc2203150c501540454114,0x260846d51b442801540454114,0x24880550114,0x209424a892804a8128,0x30121204128,0x842700907c01b005c0130] : List ℕ)[j]?.getD 0
private def w213 (j : ℕ) : ℕ := ([0x288145f917c44f913c403900c05c0130,0xaa0a28115a4048148,0x821557a55e155a556143250c14125040148,0x10841820150,0x8a10c0b302480b2024150,0x8230150,0x2a88a20150,0x9220150,0xaaaa028150,0x220c0780170,0x1248c820d933644c10060c181,0x3030203880c1e045810e04181,0x284858414100688182,0x88445ea17284681120182,0x809a20a2044184,0x1248c8209b420c0184,0x8844188,0x300907c01d006c0190,0x240c4ecd3b246cd0120f803a10e801a1,0x28184e893a046891a00e883a007801a2,0xa05042910241c0,0x340828401c0,0x1e80681c0,0xa0301c0] : List ℕ)[j]?.getD 0
private def w214 (j : ℕ) : ℕ := ([0xc0601c0,0xa0307a00e801e0,0x340826d097420501e0,0x885100a26801e0,0x221826801e0,0xa8401e0,0x825130948243090924209,0xa2403090924209,0x1550c140aaf2aac88108b822a083820a,0x2890183020c,0x860923d48e50280854211,0x90a0211,0x31082bccaf22b4cad223808c0084c212,0x30a0197c65d11244090858214,0x20892950a140950214,0x8320214,0x20c11860218,0xe0406eb1ba46ab1aa448109a826808a8228,0x15509140aad2aa488108b0228,0xa4206b51ad048408c4230,0x2c084bd92f2421908209c0230,0x44470112208248,0x20864440248,0x8244248] : List ℕ)[j]?.getD 0
private def w215 (j : ℕ) : ℕ := ([0x2aa08a09542540944250,0x8428ed42b508841940250,0x8230250,0x28140aac2a90a8c2a10a2c2890a0c281,0x24182e0cb812a0ca810e0c3810a0c281,0x28505e2d7895a2d68950294080e04281,0x2aaa8280f0c3c20e0c3820b0c2c20a0c282,0x20296e59b9264519102e589142440282,0x15484512880aa0288,0x1558144aa82a20288,0x21302a20288,0x25082b40a900b40290,0x210a0b40290,0x291010282a0,0x84602a0,0x90602a0,0xa0442a0,0xf822607079ad36048c1e2b4c8121b346cc10302c1,0x3f0264040b902c40a90283344cd02f44bd02b44ad013444d00b442d0,0x1f8264057c15d053c14d04b4080f203880d20305f017404f013402d0,0x3dfcf7e9050aeb2ba8acb202c80a0f002e0,0x28184b812c00f002e0,0x21227075c196bc98101bbc6eb10344090f802e2,0xa0290840d40310] : List ℕ)[j]?.getD 0
private def w216 (j : ℕ) : ℕ := ([0x8129f9472114843e50c841210310,0x3f824602fac9eb8681f7f7cfdb7f6cfd77f5cfd37f4cfd0143dacf2b2dacb2b1dac72b0dac32b,0x30301120380,0x24282048380,0x304820c0380,0xb04102a40a0380,0x1fa032717c380,0x9060380,0x8485c1e7071bb26ec181260407ac16b040c0f803a0,0x3f80a43c0,0x90283c0,0xc0a03c0,0x2281444044e103840a,0xf822601054411,0x1249c1204921058412,0xf821a050694181068418,0x218411e045810e0418,0x8305d3c74e1c3c70e191464418146040428,0x318039f0e3c31f0c3c283080c11c0430,0xa0286d019405501340450,0x8c20cd533448501214481,0x300c1244481,0x210c7a454812840481,0x221816185821218482] : List ℕ)[j]?.getD 0
private def w217 (j : ℕ) : ℕ := ([0x300c1248482,0x214872d9cb252d94b240d10303208482,0x21487a59e925a5969248512103208482,0x8830482,0x281853914c4529148413904c41290484,0x1111c044ccc2120484,0x15605132a8ca83228c8812a84a81228488,0xa0c0488,0xa120490,0xa420490,0x1f82460403d00e402d00a3b40cd01b404d0,0x20a4142c50a1424508,0x842a2821520508,0x822455414585141448510,0x3c80b1ef777dddb7570158037dcdb71e005c0,0x7c21907825e0858256083824e081824608,0x20317b2964858208821920608,0x21883850e101850610,0x21094210610,0x20c460e56f25bc16b65ad10303b2cec93a3ce8d20247c01b086c01a18684,0x921087921e0859216083920e08192060780,0xc060e803600780,0x30902124809,0x3c20b02c24809] : List ℕ)[j]?.getD 0
private def w218 (j : ℕ) : ℕ := ([0x7f08940809,0x21847065408204c811,0x86098594120811,0x9420811,0x1f024c060fd83e607d81e40b100c204c812,0x7e0928181f607900a2054814,0x1f824a06d7581d4d250092d50814,0x20c22064818,0x20c170e1c1860e181830e0c1820e0818,0x5549440aa828a8a2822a88a820a8828,0x248120f083820b0828,0x308830c0830,0x218421e487821a486821648582124848,0x218861518502150850,0x1ff083431803940c502940850,0x240c48c10302604881,0x21183a0ce82320cc822a0ca82220c882,0x30303a18e843218c842218884,0x21286a118842a10884,0x8844888,0x1555c050888,0xc840888,0x300c3240890,0xc028890] : List ℕ)[j]?.getD 0
private def w219 (j : ℕ) : ℕ := ([0x8448ca83280aa022a08a0,0x21182a808a0,0x821911029a4a682924a4828a4a282824a08,0x22068148aa82a24a8828a4a282824a08,0x3c20d06820a08,0x8429e905200a10,0x90291504140a80,0x8460a80,0xc030a80,0x1f8034aa0,0x7f803604c3e00b80,0x2aa08a3540d103140c10,0x928100f403900b4028f80,0x3f024c0403d00d402d009,0x281250a54094925009,0x8309009,0x3f824a0a281009,0xaa822945150451114145011,0x2a88a218114445011,0x1f824a04065018,0x218140f10384071018,0xfc0a601018,0x3f821a0a601018,0x8609028] : List ℕ)[j]?.getD 0
private def w220 (j : ℕ) : ℕ := ([0x9205030,0x822555051c145045c115041c1050,0x2218620d881420d081,0x24304215081,0x788161082,0x788161084,0xb021084,0x8431090,0x8831110,0x9209110,0x244846991a446891a046191844609180,0xfe0317e01d806e019805e015804e01180,0x21904921208,0x20c47821a085821208,0x8309210,0x24186e01a804e01280,0x8225550544951051494505049410,0x8a05550544951051494505049410,0x1ff0c0c231052194845209480,0x1fe0238035480,0x8851480,0xfc2290702dc0a7025c08602d80a6025808,0xc02a2826025808,0x20916c21a086421808] : List ℕ)[j]?.getD 0
private def w221 (j : ℕ) : ℕ := ([0x7f09841808,0x1f024c060658186045810,0x20c86049810,0x1e206862198846209880,0x3f80a5880,0x7f80a5880,0x7f017e013,0xfe032,0x3f824c0,0x3f824a0,0x3e02c80,0x3f82c80,0x3fc2a10,0x15558147410,0x7e03480,0x7e03880,0xaa0a281540450000e,0xfc0a30000e,0xd20078001c000f,0x309015b456b118010d042c00f,0x80645400a8000f,0x80a555051414402a0000f,0x1ff0b1012a0428000f,0x1ff07f42980510000f] : List ℕ)[j]?.getD 0
private def w222 (j : ℕ) : ℕ := ([0x3f82860406d01a007801b,0x384002ec0ba026c09a00f803b00e801b,0x8307280050401c,0x1fe0d200262098001c,0xfc0a50001c,0x20c2c30001c,0x1fe0620474119043401d,0x1fc08d0330000e801e,0x3280150001e,0x9211b696d01a696900b692d00a692900029,0x8611a416900a41290002a,0x55564412a0002a,0x7f030c000fc03b00bc02b,0x1f0264000f802f00b802d,0x550314020b882c00f002e,0x550314000f002e,0x7f030c000f802e,0x8312a401210038,0x7c0930183a40e883a00f803a,0x1fe043551544545150452a005451114145011403a,0x1e0268077dc07401b003c,0x92058766109076410803c,0xfc0b10003c,0x90a1880011c043] : List ℕ)[j]?.getD 0
private def w223 (j : ℕ) : ℕ := ([0xca0087b216c8382060043,0x2418210c043,0xf80b2000550134045,0xb0203800154045,0x2608431d0820154045,0x2c080158046,0x228171b9c4e7020c6e3138c080198046,0x92052082118046,0x8244046,0x22847ac9eb07a89ea07a49e907a09e805ac96b05a896a05a496905a096803ac8eb03a88ea03a48e903a08e801ac86b01a886a01a486901a08049,0x1f80e200049,0x842a28215645080154051,0x1eaa6aaa8824d6525948201550544051,0x288445c915241c905205c815201c8052,0x1fe0292a00052,0x34080288054,0x8a0550a542050a1420054,0x9420aa02280054,0x8620054,0x3e029806d7db5b2d7cb4f01f005c,0x920407801b806c01a805e,0x288441e507141a506101e407101a4061,0x260843d50610250061,0x2290419906224249080198062] : List ℕ)[j]?.getD 0
private def w224 (j : ℕ) : ℕ := ([0x25080988062,0x2188e20036a0c20062,0x98211e347891814600062,0x240c0e00070,0xd2009092420070,0x8c21c857211c81720188562118816200070,0x9220070,0x28444aed2ab4a6d28b4861208028c083,0x2608079c1c705901540510083,0x340827d49d523d48d521c08500614085,0x21420234089,0x550314022b088c02b008c,0x2242063008c,0xb0210614180092,0x8520092,0x1540d100092,0x21093258c94225889412584940258094,0x89081bd06f012904a0094,0x85082ad08300a1,0x285054205080a840a1,0x8428ae129000a1,0x284802c80a2,0xa1042a404600a4,0x1550d100aad2ab0a0928200a4] : List ℕ)[j]?.getD 0
private def w225 (j : ℕ) : ℕ := ([0xff0a9004be12f04ba12e04b612d04b212c00be02f00ba02e00b602d00b2,0x84a00c1,0x84280c4,0x290853454d043450d013444d003c00d1,0x310813444d003c00d1,0x84280e0,0xa0240e0,0xc8200e0,0xe0200e0,0xc0300e0,0x30903da4f493900b692d24a4004a4109,0x2244620508104a810a,0xc10850c0a8010c,0x2098a2090410470118,0x289045b104404a4128,0x20c244a0128,0xd020a8005541510514141,0x20940d04141,0xaaa8a2154445105541510144,0x20910d303480530148,0x8214148,0xe20042a10a0150,0xc280e0b3828c0b3028a0b282880b2028150,0xaa8a820150] : List ℕ)[j]?.getD 0
private def w226 (j : ℕ) : ℕ := ([0xc220150,0x220c25c8970258896007c017205c0162,0x84a1ff07a01df777d9df577d1df377c9df177c1c806fddbf66fd5bf46fcdbf26fc5bf06a019f767d99f567d19f367c99f167c188005dc17605d417405cc17205c4170,0x2448268c9a1260c981068c1a1060c181,0x71fa05270214080e04181,0x7c8190181,0xc180c091024182,0x90619e6679118421888600e10184,0x1249c820184,0x224106a81a80628188,0x28601e2878816285880e283880628188,0x20620e20188,0xa0307f019805f317c85f117c0460064c1920644190,0x28091e405900e401f00740190,0x90283f00f542f509401a506901a1,0x30183f80ee33b84be32f84a4229005a1168058112841a1,0x3f82c400ea03a00ca01a8,0x21217139c4c4ef13ac46f100c3fc0df237c0de23780c4231003b00e801b0,0x90281c0,0xc0a01c0,0x155250440ad02a40a50282f109c40f101c4,0x2023a20824908b42290834209,0x24842108209,0xc240b492500209] : List ℕ)[j]?.getD 0
private def w227 (j : ℕ) : ℕ := ([0x289049bd26e49ad26a493d24e492d24a48bd22e48ad22a483d20e482d20a09bc26e09ac26a093c24e092c24a08bc22e08ac22a083c20e082c20a,0xa5010a0087421c0864218,0x82915404d6d35a4d6535845051400868218,0x28840de03680ce032809e026808e0228,0x20940da032809a0228,0x288109a0228,0x1555c110aaa2208228,0xa1116b852412b84240228,0x209155013684500228,0x20867da5f4979a5e494d052413da4f4939a4e4930a0c080d04241,0x20984904241,0x2188191c646190c642091c246090c242,0x2418290ca42090c242,0x218459ad64b490866b192c4291024242,0xa20527e49e903c40e102c40a0242,0x21281240244,0x2aa08a4910244,0xc208248,0x29080950250,0x24284d4125022148810d40250,0x94212d24208250,0xfc219009a0260,0x309034205091420260,0x8461ac16100281] : List ℕ)[j]?.getD 0
private def w228 (j : ℕ) : ℕ := ([0x210c1a08282,0x1555c110aaa20a0282,0x90a1bc44a152842f109400a14284,0x94208420a50284,0x9108a8d2024284,0x82160513a30c0a3020284,0x1548510a880aa0288,0x9108a880aa0288,0x20520aa0288,0xc0284440a44290,0xa50140e503100e40302a0,0x284150202a0,0x55585042a0,0x34802db8b6c2d38b4c21908440c28308,0x3c20d02c28b080c28308,0x82148420ce03280c60308,0x82453684180308,0x901a0623020380,0xa03107241890524108380,0x901a0625020380,0x28445020380,0x7f8118380,0x9120380,0xc060380] : List ℕ)[j]?.getD 0
private def w229 (j : ℕ) : ℕ := ([0xa0317a05d815a04e811a01e805a00f803a0,0xc0a07401b003c0,0xa0603c0,0xf822601034409,0xa1056ae5aa94ae52a92a44a810a4428040a,0x821440a,0x20c210b442c103440c,0x20c1103840c,0x208675a5c696104d6931a484114a0428,0x8431ec37b05cc37305880190c641110c441,0x210c33c4ce12a808b02280441,0x2aaa0a25554e492820441,0x21881148442,0x8214f4a3968e4a2860a081508442,0xaa22883108442,0x21182a00444,0x8285a1860612184060444,0xaa0a280444,0x28841128448,0x882855413504d01150450,0x2086154047811c0450,0x30a0396ce5a3964e58282ca0a2824a081540450,0xff0a601f7f7df546e51b100c3dccf711188460,0x230833d4cf13394ce122448811190460] : List ℕ)[j]?.getD 0
private def w230 (j : ℕ) : ℕ := ([0x308815c056011c0460,0x7f08a40c6c2030460,0x15485116ab52ad48b40a900a1a04481,0x49230481248482,0x28481a586941a1868412584941218484,0x210973d1cd45210cf433508702140484,0x5561413aa0e8832a0c881aa068812a0488,0x8128490,0x8910490,0x224236e4db832e4cb8246081812844a0,0x3f82a4012d04b012904a0,0x1fc22503290ca012904a0,0x280a1f005d017004d0,0x2a828a04028540,0xc240540,0x300a1550544,0x8284c5e316880e2028550,0x8a10550,0xa1107801ac86b01a886a01a485a2,0xc208f593d60e5925408501824608,0x3e8099ead7ab1dad72b56ad41b102c3e00e813a00d813204681,0x1e0258060b182840b10281b0c6c2,0x788160e803600780,0x1f82460206c819202c809] : List ℕ)[j]?.getD 0
private def w231 (j : ℕ) : ℕ := ([0x1552450222c889202c809,0x30c02824809,0x7c0930180f602d80a203c80e202c80a,0x20c2603080c,0x7f083424c0603080c,0x1f822c02064818,0x2218251c945250c941211c845210c841,0x90290842944a412144841,0x8290842,0x8620842,0x8610842,0x2a88a20842,0x21883154c543114c4421548542114844,0xaaa08a3114c442114844,0x4eaa20a77119c446411803110844,0x348029a4a682924a4821a48682124848,0x91091082a04881,0x49262413288c822288882,0xaaa88a1cc25555440265c882,0x55491418aa40a0882,0x21482214884,0x24482218884,0x1249c820884,0x8508888] : List ℕ)[j]?.getD 0
private def w232 (j : ℕ) : ℕ := ([0x5559104888,0x5552144d100888,0x1550c140888,0x1554c110888,0x85218a26280aa022888a0,0xf202c7fddef777ddcf72f00ac027008c0,0x84288c0,0x84248c0,0xc0288c0,0x3fc24a04024940,0x1560453e00d882e20b802c20988,0x782160282ca0a2824a08,0x3f80a5fc07b014802d00a40,0x7e01955011604500a80,0x7e8128a80,0x9120a80,0x1560452e80b80,0x1e20687601b806600f803600b80,0x21823064c183024c08,0x20c430a8c283028c08,0x209175a9d687529d4844a11083108c40,0xc220c40,0x1e08581e087021a085820e08,0xff083428c0402d009] : List ℕ)[j]?.getD 0
private def w233 (j : ℕ) : ℕ := ([0x8609609512540949252094125009,0x831100a,0xfc0b20100c,0x1e0868101a4065018,0x20c1407901c4069018,0x8621041,0xf80b201041,0x2188510d442410d042,0x492920994861212484521048,0xf80a601048,0xaa8229550514545045451504145050,0x8251060,0x7fc30308a41060,0x7fc29404a912a042910a0,0x7fc28504a912a042910a0,0x88310a0,0x21184b092c043090c0,0x210c4b010c0,0x24604425108,0x244246e11a8466118844e11284461108,0x82315504541140,0x2aa22885551140,0xfe0297e01d806e019805e015804e01180,0x7f80960514e01180] : List ℕ)[j]?.getD 0
private def w234 (j : ℕ) : ℕ := ([0x1f204c4e01180,0xa2412494825208,0x20c24861208,0x8231240,0x8225240,0x8429240,0x1f20644e093804a09280,0x1f204c4a09280,0x28c05ca170858a160854a150850a1408,0x218270a1c0850a1408,0x901a0527821c085821408,0xaa0a2815405109440,0x1fa04a5205480,0xf08341808,0x1f08641808,0x2aa8229840,0x24486601880,0x220c7201880,0x7e00d,0x5556051,0x1fe062,0x1e02680,0x3f82940,0x5553044] : List ℕ)[j]?.getD 0
private def w235 (j : ℕ) : ℕ := ([0x1ff08643280,0x7fc3840,0xf82260007c01b005c013,0x2aa2288015c053005c013,0x1fe0ca0087b21cc8682180013,0x204a0e00015,0x3c08d0003d00ec039007c01d006c019,0x2481418001c,0x1e0868001c,0x3c08b0001c,0x246040690160e0001e,0x3e02980410401e,0x7f08fc299008bf22ec88200f403900d4031,0x7f024c0c500cb13200031,0x7f028c000f803a00d8032,0x8214b4229083420908038,0xa21164259006421900038,0x24814900038,0x1e0268077bc07401b003c,0xc208a45211455514e053014605100914045,0x90c18c66200046,0x228440c0049,0x4929208049,0x90c0049] : List ℕ)[j]?.getD 0
private def w236 (j : ℕ) : ℕ := ([0x920807c01b406c017405c013404c,0x1fe031093004c,0x1fe031513104c113004c,0x86210510154051,0x2aaa2820154051,0x7e032800154051,0x30881148052,0x820c054,0x8224054,0x7e0328001e005d0170059,0xf80b20007801a805a,0x2c100bbc2e70a180ef039c08601a4061,0x8460ae3238c8820984061,0xb04038001a8062,0x920427e09e821c0860062,0x30183b98ce621886e61a104e61210062,0x7f8064de221887801788062,0x24817a718766050e9c21d88141e006ea1a20062,0xc0604e713944831204064,0x8640064,0x9210070,0x303019103c70b1c244060c083,0x8940083,0x11101180085] : List ℕ)[j]?.getD 0
private def w237 (j : ℕ) : ℕ := ([0x2a404440085,0xc060ce623988601218086,0x1249c120086,0x82269400a2c289022c089,0x554305022348890234089,0xa18069d16244890a742140624089,0x285002a808a,0x554905128a42282aa0a2808a,0x8c418ee633986261090ee4339062410808c,0xa0452ce49090ce410808c,0x284406cc1b1064c19102cc0b1024c091,0x9108091,0x8130092,0x12498904092,0x3060225c8962254894025c0960254094,0x304202d40b40254094,0x204312e049802e0098,0xa0495ed579554c55111ed479514c45105ed179454c15101ed079414c05100a1,0x2850c500cb130400a1,0x15509440aaa2a98aa222a88a622882a202980a2,0x90442e20aa82a203880a2,0xa1211100a900a4,0x444701111100a8,0x321003940e103140c1] : List ℕ)[j]?.getD 0
private def w238 (j : ℕ) : ℕ := ([0x321003980e203180c2,0x291003880c2,0x281103880c2,0xd0400c4,0x84600e0,0x8c400e0,0xa0480e0,0xc0480e0,0x2c800920111,0x30442220111,0x22604210111,0x81196805200111,0x20438114aa00468112,0x81185b916644a11204118,0x89095b444c05b41210130,0xa9005b41210130,0x2130d1009b926c48892204130,0x202591049ba26c888a2208130,0x30a03d4cf5125047531d446121840141,0x30901d2874215285420d283420528142,0x98410840528142,0x228435089421508142,0x98419ce671988c62109ce271888c2210142,0x3c80d19c352050812508142] : List ℕ)[j]?.getD 0
private def w239 (j : ℕ) : ℕ := ([0xa240142,0x223057355cc57255c852114800524148,0xaa0a280150,0xa8401e00584160,0xc20897525d08152050160,0x240681284140e04181,0x20c1d1009b120c0181,0xc1104311044182,0x20c299009b220c0182,0x281849005860618184,0x24300920184,0x89089bd26f099d267083520d08152050188,0x90c11cf47391cb472904741190434108188,0x1249c120596165059206581940648190,0x204516c85b0164859006c81b00648190,0x1248c120190,0xfe0b1003a80e801a8,0x88601c0,0x90601c0,0xc8401c0,0x81197b15ac53111ac44a00c44211,0x30c00c44211,0x9108211,0x822567659c927649c906018586120858212] : List ℕ)[j]?.getD 0
private def w240 (j : ℕ) : ℕ := ([0x81847961a585841210212,0x86208420854214,0x29405a7569c52210880854214,0x20c858512141850214,0x3e80c9dc17305a7469598401ed47971ad4697160448108d0216,0x20c40864218,0xfa0326a6d29b4204a1a150021a,0x8218d4131049412104230,0x90c12434904249090c241,0x30121b946c512904840924241,0x82512410924241,0x84c0ecb3b0ca4a29086cb1b0c4810928242,0x28900d08242,0x1d4a51062318846200242,0x21187b19ac64b190823910a441910244,0x31802044248,0xc204248,0x82874800984249,0x30902904249,0x15521442a8caa12a0ca810a8c2a10a0c281,0x912181660518126040281,0x2c104f893ca4f091400aa82a20a28282,0x8461ec24a08ec23100282,0x1550c140a8a2a202a80a28288] : List ℕ)[j]?.getD 0
private def w241 (j : ℕ) : ℕ := ([0x38401e6869a10483880aa0288,0x24602a64a982a44a900a642980a44290,0x24422ac4ab02a44a900ac42b00a44290,0x20431ac06900ac0290,0x111011102a0,0x15584502a0,0x55031402a202a8,0x15485102a8,0x840e0430cd03300c50310,0x840e0314d213400f00348,0x7e0132180380,0x28444048380,0xa0514424108380,0xa140380,0x1f8065fe06f818401e803a0,0xc060fe03d80de031003a0,0x5556051c500cb3324c8a22208411,0x284156f95ba56d95b252f94ba52d94b242910a014685121068412,0xaa22885551140105c4161054414,0x8290f593d60e593960a4014645181064418,0x20c230e4c3830c4c3010e443810c4430,0x55570142a00441,0xa440444,0x8290e593960a10112c44a1124448] : List ℕ)[j]?.getD 0
private def w242 (j : ℕ) : ℕ := ([0x30813920c481920448,0x20a11540450,0x22123780d603380c6017805601380460,0x7e0197f81de066017e057811801980460,0x28505e0568156054811e046811604481,0x224472cdc9352cd49344450113288c821288482,0x210c8131d926440d922440482,0x213053354cc49250494120484,0x8191e985a612103220488,0xe100490,0x1560453e88fa03a88ea03688da03288ca01e887a01a886a016885a012884a0,0x7f82a4016c05a012c04a0,0xa1051101a804a0,0x28121f006c017004c0,0x30141f006c017004c0,0x28185f016c057014c017004c0,0x8290510,0x88618812204540,0x22114220540,0x30601a546941a4469018546141844610,0x8214e5a39608481848610,0x20c23870e183850e1018706181850610,0x28605e557945e4579046051801850610,0x84496e85b810a84280640] : List ℕ)[j]?.getD 0
private def w243 (j : ℕ) : ℕ := ([0x558144e803600780,0x860987961c50602064811,0x7c09300811,0x30c0384ce12304cc12284ca12204c812,0x20c1607981a6059812207881a2058812,0xf822602058812,0x8310812,0x20c870518143050814,0x30c020f883c20e8838207881c2068818,0x7821602070818,0xc300830,0x22304210842,0x8640842,0x8c40842,0x20982114844,0x30902190844,0x92058564048844,0x9840844,0x20942520848,0x8608850,0x309029a8a682988a6021a88682188860,0x21123b80e603380c602b80a602380860,0x98418ec63a108c4220860,0x8244860] : List ℕ)[j]?.getD 0
private def w244 (j : ℕ) : ℕ := ([0x3210230c8c2220c882,0x1560452a28a822228882,0x8521c9572514102214884,0x23104180888,0x8940888,0x214822c88b02248890,0x21413248c902248890,0x304222c0890,0x24412a808b022a08a0,0x555241467a19e04500aa822a08a0,0x91090182a808a0,0x5561412a808a0,0x321023088c0,0x21182b90ae02b10ac023908e023108c0,0x21182b008c0,0x84488c0,0x8304910,0x20986d019402d00940,0x3f804dfc06f012803500940,0x244140690182e80b802680980,0x30068129d9466514144050980,0x20986900a40,0x788160a80,0x1548510a80] : List ℕ)[j]?.getD 0
private def w245 (j : ℕ) : ℕ := ([0x84c0a80,0x1558504aa8,0x1fe0433e00b80,0x8285c56714924649090464108c10,0x3c08b01c1270418125048c12,0x7f830a03d10f403910e403510d403110c40,0x1e20583208c80,0x7e0193f80fa03b80ec03a80e803780dc03680d803380cc03280c80,0x5521143a80e803280c80,0x3f8064c80,0x20c84445011,0x3f028c0407901a4059012,0xfe0a301012,0x5552510493524c4915244413504c4115044,0x3e029804151044,0x28905111044,0xa44124843350cc43250c8413504c4125048,0x82515495521449512124845251484125048,0xa4412484125048,0x20914921048,0x20a455414504541050,0x155241442ad0aa428d0a2422d08a420d082,0xa0c118c4625188423508c4225088,0x2a4056c159052c149046c119042c1090] : List ℕ)[j]?.getD 0
private def w246 (j : ℕ) : ℕ := ([0x20617641c90664189056414904641090,0x8309110,0x2841561158046511904611180,0xfe0197e01d806e019805e015804e01180,0x1f204c7e01d806e019805e015804e01180,0x22506601180,0x28444c453104845210,0x3e80c9240,0xaa8229240,0x8245240,0xa241240,0x5549051280,0xaa8a281550545151051514505051410,0x8291410,0x55521145181440,0x208c5501440,0x22507289ca07209c8052894a05209480,0x28505211480,0x1fe0525601480,0x20c464459106045810,0xaaa2826051810,0x20c47041810,0x1e02680611984561118426105840,0x20986905a406105840] : List ℕ)[j]?.getD 0
private def w247 (j : ℕ) : ℕ := ([0x15424506a29a886a09a8062298886209880,0x7f026406651990661198062518906211880,0x5561146a81a806281880,0xf82160,0x2aaa282,0x1f82640,0x7f03180,0x1fe0e0817f85ee17785ce15f856e157854e0007,0x3050108400e,0x2310e40000e,0x150000a8015,0x780360002e809a00e801e,0x1111c04422e089802e,0x15000248049,0x1c000888049,0x1ffec049fee0934245083404d,0x1248c821dfe77f44a312884a1120c0a3,0x1e00e8017be5ef56a80554147045c1160454107,0x320104b812a049810e,0x1249c02492624889062098126,0x2301700024906d81b206981a2065819204d8132,0x308108a820e,0xc220222,0x2498825d1070415103fdc2e7] : List ℕ)[j]?.getD 0
private def w248 (j : ℕ) : ℕ := ([0xc8044ae124843e10e843610c841e1068416,0x1249c0245821448492,0x24064084f9a3d28f0a3668d4a342874a,0x550314020bc82e20b482b209c80f203880d202c807,0x492320877f9dfd53b09132448911240c813,0xc014842,0xa025ef544d113044910343b0cec1,0x1f804d240,0x1fe023,0x7ff900e089,0x7fe109,0xfff2ffe205,0xffe281,0x3ffe422,0x1ffe601,0x3ffe821,0x3ffe881,0x9033104,0x7c03900,0x7f83420,0x1ffc7fd3210,0xe00,0x28005,0x30202] : List ℕ)[j]?.getD 0
private def w249 (j : ℕ) : ℕ := ([0x60042,0x8800c,0x108018,0x120005,0x140088,0x140108,0x180084,0x210018,0x210048,0x220021,0x280108,0x300024,0x300108,0x300408,0x420060,0x420084,0x420204,0x440204,0x500408,0x600024,0x810042,0x810108,0x820006,0x820081] : List ℕ)[j]?.getD 0
private def w250 (j : ℕ) : ℕ := ([0x820082,0x900804,0xa80108,0x1020082,0x1081008,0x1084088,0x1100084,0x1200202,0x2020011,0x2020204,0x2040202,0x2100104,0x2108700,0x2200022,0x4008208,0x4020101,0x4080408,0x4210820,0x4440048,0x804c408,0x804c808,0x804d008,0x808c808,0x8095008] : List ℕ)[j]?.getD 0
private def w251 (j : ℕ) : ℕ := ([0x80c5008,0x810c208,0x8118090,0x8128820,0x8184084,0x8185008,0x820c808,0x8218140,0x8218440,0x8224820,0x8260240,0x8284208,0x8304408,0x8308208,0x8308804,0x8308808,0x8309004,0x8310208,0x840c480,0x840c880,0x8418048,0x8418408,0x8419040,0x8419080] : List ℕ)[j]?.getD 0
private def w252 (j : ℕ) : ℕ := ([0x8428240,0x8428280,0x8430880,0x8448044,0x8448480,0x84600a0,0x8484088,0x8484208,0x8484880,0x8484a80,0x8488084,0x84880c0,0x8508480,0x8608014,0x8608024,0x8609008,0x8814090,0x88140c0,0x8814480,0x8818048,0x88180c0,0x8818140,0x8818408,0x8818500] : List ℕ)[j]?.getD 0
private def w253 (j : ℕ) : ℕ := ([0x8818540,0x8818808,0x8818900,0x8828880,0x8830810,0x8830900,0x8844082,0x884800c,0x8848084,0x8848140,0x8848440,0x8848500,0x8848804,0x8848808,0x8849100,0x8850500,0x8850540,0x8860044,0x8884084,0x8884108,0x889000a,0x88900c0,0x8891500,0x88c1500] : List ℕ)[j]?.getD 0
private def w254 (j : ℕ) : ℕ := ([0x8908408,0x8a04408,0x8a04808,0x8a10500,0x8a10808,0x8c08005,0x8c0800c,0x8c09004,0x8c10012,0x8c10810,0x900c088,0x900ca00,0x900d200,0x9018090,0x9018280,0x9018a00,0x9028240,0x9028300,0x9028804,0x9028880,0x9028900,0x9029100,0x9030300,0x9030880] : List ℕ)[j]?.getD 0
private def w255 (j : ℕ) : ℕ := ([0x9031100,0x9060a00,0x9088084,0x9088140,0x9088300,0x9090808,0x90a0204,0x90a0300,0x9108088,0x9108104,0x9108204,0x9108808,0x9121100,0x9180108,0x9211200,0x9220a00,0x9408005,0x9408044,0x9408810,0x9808104,0x9808808,0x9810042,0x9810108,0x98200a0] : List ℕ)[j]?.getD 0
private def w256 (j : ℕ) : ℕ := ([0xa015400,0xa018208,0xa018440,0xa019200,0xa019400,0xa019500,0xa024140,0xa025400,0xa028280,0xa030280,0xa048208,0xa048600,0xa048700,0xa050600,0xa060140,0xa060500,0xa061200,0xa088208,0xa088240,0xa0a0240,0xa0a0600,0xa0c0700,0xa104082,0xa104600] : List ℕ)[j]?.getD 0
private def w257 (j : ℕ) : ℕ := ([0xa105200,0xa110202,0xa141500,0xa204408,0xa205200,0xa208108,0xa208208,0xa210600,0xa404208,0xa404480,0xa405200,0xa4080c0,0xa408280,0xa408410,0xa408440,0xa409400,0xa420012,0xa420440,0xa808108,0xa809008,0xa810500,0xa840108,0xb008044,0xb0080c0] : List ℕ)[j]?.getD 0
private def w258 (j : ℕ) : ℕ := ([0xb008104,0xb008108,0xb011008,0xb011040,0xb020042,0xb020120,0xb040044,0xb080108,0xc014180,0xc014480,0xc018140,0xc018408,0xc018440,0xc018700,0xc0280c0,0xc028280,0xc028480,0xc028500,0xc028900,0xc028c00,0xc030440,0xc030e00,0xc04800c,0xc048204] : List ℕ)[j]?.getD 0
private def w259 (j : ℕ) : ℕ := ([0xc048240,0xc048480,0xc048700,0xc048808,0xc050420,0xc060804,0xc084108,0xc088044,0xc088088,0xc0880c0,0xc088204,0xc088404,0xc088490,0xc088808,0xc090018,0xc090088,0xc090090,0xc090202,0xc090280,0xc090a80,0xc090c00,0xc090e00,0xc0a0081,0xc0a0240] : List ℕ)[j]?.getD 0
private def w260 (j : ℕ) : ℕ := ([0xc108084,0xc108101,0xc108208,0xc108408,0xc110108,0xc110408,0xc180404,0xc180480,0xc180a80,0xc204a00,0xc208044,0xc208104,0xc208204,0xc208404,0xc220300,0xc220700,0xc240044,0xc408044,0xc408088,0xc4080c0,0xc408404,0xc408c00,0xc410050,0xc410210] : List ℕ)[j]?.getD 0
private def w261 (j : ℕ) : ℕ := ([0xc410408,0xc410810,0xc420204,0xc420810,0xc80800c,0xc810018,0xc810082,0xc810102,0xc810480,0xc820140,0xc840104,0xc880088,0xc880408,0xc880480,0xd008104,0xd008240,0xd008804,0xd010240,0xd020804,0xd080180,0xe008180,0xe008410,0xe010012,0xe010048] : List ℕ)[j]?.getD 0
private def w262 (j : ℕ) : ℕ := ([0xe010210,0xe010240,0xe020104,0xe040082,0xe040102,0xe080084,0xe080180,0xe080208,0xf802c410,0x1e8068060,0x1e8068140,0x1f8034220,0x1f8034420,0x1f8068140,0x3c80b00c0,0x3c80b0140,0x3c80b0240,0x3c80d0140,0x3c80d0900,0x3e8058280,0x3e80980c0,0x3e8098280,0x3e8098700,0x3e8098840] : List ℕ)[j]?.getD 0
private def w263 (j : ℕ) : ℕ := ([0x3e8098880,0x3e80b0700,0x3e80c9500,0x3e80d0e00,0x3f8068240,0x3f808c480,0x3f8099080,0x3f8099500,0x3f80a5040,0x3f80c8700,0x3f80c9040,0x558144102,0x558144e00,0x558145008,0x788160104,0x7c8130082,0x7c8190e00,0x7e8098380,0x7e8098880,0x7e80c8700,0x7e8118600,0x7e8119c00,0x7e8130900,0x7e8130e00] : List ℕ)[j]?.getD 0
private def w264 (j : ℕ) : ℕ := ([0x7e8149100,0x7e8188081,0x7e8188500,0x7e8190180,0x7f808ca00,0x7f8094480,0x7f8094a00,0x7f8095080,0x7f8095500,0x7f810c480,0x7f810d200,0x7f8118a80,0x7f8128500,0x7f8129080,0x7f8148700,0x7f8184180,0x7f8185200,0x7f8188e00,0xaa8228240,0xaa8228300,0xaa8228404,0xaa8228500,0xaa8288104,0xf082c0104] : List ℕ)[j]?.getD 0
private def w265 (j : ℕ) : ℕ := ([0xf082c0204,0xf082c0208,0xf082c0404,0xf082c0808,0xf08340108,0xf08340208,0xf88260104,0xf88320102,0xf88340104,0xfc8230300,0xfc8230301,0xfc8260700,0xfc8310902,0xfe8148700,0xfe8218e00,0xfe8231500,0xfe8250500,0xfe8250900,0xfe8290700,0xfe8310300,0xff8148e00,0xff820c600,0xff820c700,0xff820d800] : List ℕ)[j]?.getD 0
private def w266 (j : ℕ) : ℕ := ([0xff8214300,0xff8214700,0xff8214e00,0xff8218900,0xff8218e00,0xff8219400,0xff8231500,0xff8244300,0xff8245400,0x11102a0e00,0x1548450408,0x1548510808,0x1558414408,0x1558414a00,0x1558504600,0x1558510208,0x1e08580208,0x1e08580404,0x1e08581004,0x1e08680204,0x1e08680408,0x1f082c0404,0x1f08340204,0x1f084c0204] : List ℕ)[j]?.getD 0
private def w267 (j : ℕ) : ℕ := ([0x1f08580009,0x1f08640204,0x1f88260204,0x1f88320204,0x1f88460204,0x1f884a0402,0x1f884a0804,0x1f88640204,0x1fc8231e00,0x1fc8430a00,0x1fc8430e00,0x1fc8431c00,0x1fc8610402,0x1fc8610c02,0x1fe8188188,0x1fe8418c00,0x1fe8419200,0x1fe8428600,0x1fe8429200,0x1fe8430e00,0x1fe8608a00,0x1ff8304e00,0x1ff840c600,0x1ff840ce00] : List ℕ)[j]?.getD 0
private def w268 (j : ℕ) : ℕ := ([0x1ff8418600,0x1ff8424600,0x1ff8424a00,0x1ff8424e00,0x1ff8428600,0x1ff8604600,0x1ff8604a00,0x1ff8604e00,0x1ff8605400,0x1ff8608e00,0x2498824404,0x2498904c00,0x2a88a20404,0x2aa8828104,0x2aa8828540,0x2aa88a0104,0x2aa8a08410,0x3c08b00804,0x3c08b00808,0x3c08d00014,0x3c08d00404,0x3c08d00802,0x3c08d01004,0x3e0898000c] : List ℕ)[j]?.getD 0
private def w269 (j : ℕ) : ℕ := ([0x3e08980808,0x3e08981008,0x3e08b00408,0x3e08c80404,0x3f084c0408,0x3f088c000c,0x3f088c0808,0x3f08940402,0x3f08940808,0x3f08a4000c,0x3f08a40402,0x3f08a40408,0x3f08a41008,0x3f08c40006,0x3f08c4000c,0x3f08c41008,0x3f08c80408,0x3f88c20804,0x3fc8430402,0x3fc8a4010c,0x3fe8850c00,0x3fe8909400,0x3ff8424242,0x3ff850820c] : List ℕ)[j]?.getD 0
private def w270 (j : ℕ) : ℕ := ([0x3ff880cc00,0x3ff8815800,0x3ff8818c00,0x3ff8819400,0x3ff8848c00,0x3ff8a10023,0x3ff8c04c00,0x4929048240,0x4929048804,0x4929049100,0x4929208048,0x4929208060,0x4929208820,0x5509440208,0x5509440888,0x5549051008,0x5558504208,0x5559014208,0x5559015008,0x5559105008,0x5559411080,0x7809600048,0x7809600810,0x7809a00024] : List ℕ)[j]?.getD 0
private def w271 (j : ℕ) : ℕ := ([0x7809a00041,0x7809a00054,0x7809a00808,0x7c08b00804,0x7c08d00024,0x7c0930000c,0x7c09301008,0x7c09600820,0x7e08c80808,0x7e09280804,0x7e09481004,0x7e09880808,0x7f084c0680,0x7f08940808,0x7f08a40808,0x7f08c41004,0x7f09181804,0x7f0930000a,0x7f0990000a,0x7f88520610,0x7f89120006,0x7fc8910802,0x7fe8c20422,0x7ff900d800] : List ℕ)[j]?.getD 0
private def w272 (j : ℕ) : ℕ := ([0x924a090088,0x924a091080,0x924a410042,0x924a410088,0x924a410092,0x924a410210,0xaa0a880102,0xaa0a880104,0xaa0a880108,0xaa8a0a0102,0xaaa8829100,0xaaa8a08104,0xaaaa088404,0xaaaa208500,0xaaaa808044,0xf00340007c,0xf00ac00028,0xf00ac00048,0xf00ac00050,0xf00ac01004,0xf00b400022,0xf00b400082,0xf00b400090,0xf809601021] : List ℕ)[j]?.getD 0
private def w273 (j : ℕ) : ℕ := ([0xf809a00042,0xf80a600070,0xf80b200009,0xfc0a300024,0xfc0a600021,0xfc0b100014,0xfc0b201020,0xfe09481008,0xfe0988000a,0xfe0a50000c,0xfe0a501002,0xfe0a501008,0xfe0b10000c,0xfe1b081008,0xff0918000c,0xff09840005,0xff09841008,0xff0a14000c,0xff0a240009,0xff0a241004,0xff0a44000c,0xff0a441004,0xff890a1004,0xff89220006] : List ℕ)[j]?.getD 0
private def w274 (j : ℕ) : ℕ := ([0xff89221004,0xff89221005,0xff89421002,0xff89421004,0xff89820005,0xff89820006,0xff8a121002,0xff8a121004,0xff8a240005,0xff8a241004,0xffc90a0884,0xffc9210860,0xffca211002,0xffe8448a08,0xffe9090882,0xfffa050122,0xfffa050502,0x10123f00b00,0x1111c044208,0x1111c404808,0x1248c120500,0x1248c820110,0x1249c804082,0x1249c820120] : List ℕ)[j]?.getD 0
private def w275 (j : ℕ) : ℕ := ([0x1249c820124,0x1540c50000a,0x1540c500088,0x1540d100804,0x1550c140a02,0x1550d10000c,0x15549141104,0x15549410808,0x1554c140808,0x15559404088,0x15559404208,0x1555c050208,0x1555c410088,0x1555c410208,0x1c0007fc106,0x1e00d800024,0x1e00d800041,0x1e00e80000e,0x1e00e800041,0x1e00e800081,0x1e00e800085,0x1f00ac00042,0x1f00b400044,0x1f00d80000c] : List ℕ)[j]?.getD 0
private def w276 (j : ℕ) : ℕ := ([0x1f00e400090,0x1f00e800014,0x1f80ac00042,0x1f80b200042,0x1f80cc00044,0x1f80cc00070,0x1f80d80001c,0x1f80e200021,0x1f80e400048,0x1fc0c600030,0x1fc0d200021,0x1fc0e800028,0x1fe0b08000c,0x1fe0b10001c,0x1fe0c480012,0x1fe0d080014,0x1ff0a14000a,0x1ff0a84000c,0x1ff0b08000c,0x1ff0c240009,0x1ff0c24000c,0x1ff0c88000c,0x1ff0e08000c,0x1ff8a240006] : List ℕ)[j]?.getD 0
private def w277 (j : ℕ) : ℕ := ([0x1ff8a421090,0x1ff8c420006,0x1ff8c840006,0x1fffa105108,0x204a8a08804,0x20868829040,0x20988228240,0x21038095080,0x2184ca00028,0x22055400842,0x220615801e0,0x22608a20500,0x240380a4880,0x2403810c880,0x24038224300,0x24229048300,0x2602e800015,0x26082444901,0x2803820d200,0x28051c00092,0x28058414408,0x280680c9040,0x28068188700,0x28068489200] : List ℕ)[j]?.getD 0
private def w278 (j : ℕ) : ℕ := ([0x28181c000e0,0x283082c0208,0x2c02078001c,0x30038094a00,0x30063800038,0x300c0f002c0,0x30113c00b20,0x30189120804,0x30221e00680,0x30243e00980,0x3024a090408,0x3028a0a0140,0x30883800007,0x31203800049,0x340204900c1,0x7a0167801a00,0xfa01a3c00d00,0xfe00d80d0480,0xfe023802ce00,0xfe023802d040,0x1560451e00680,0x15604538000aa,0x1560514280700,0x1f20643808602] : List ℕ)[j]?.getD 0
private def w279 (j : ℕ) : ℕ := ([0x1fe01981a0280,0x1fe0253c00b00,0x1fe0438064300,0x1fe0438145a00,0x3f203482c1100,0x3fa01a8261100,0x3fa0468068101,0x3fa04a7c01300,0x3fa0622260098,0x3fa0863c00b00,0x3fa086806a0a2,0x3fa0c27c01a00,0x3fe00d8230600,0x3fe00d8230a00,0x3fe083808c600,0x3fe0838094600,0x3fe0838094e00,0x3fe098210c043,0x7f20c46808a02,0x7f210c8130202,0x7fa01a84a0600,0x7fe00d8230600,0x7fe00d8430600,0x7fe00d8610031] : List ℕ)[j]?.getD 0
private def w280 (j : ℕ) : ℕ := ([0x7fe01984600c1,0x7fe0198460e00,0x7fe061043810a,0x7fe0857801600,0x7fe1038094e00,0x7fe1097801a00,0xfc20d08b00404,0xfc20d08d00408,0xfc22906015804,0xfe20688c80404,0xff20348940802,0xff20942c80320,0xff22447009402,0xffa2428829800,0xffa284018c062,0xffc3fd8891c00,0xffc3fd8911c00,0xffe00d8430211,0xffe00d8910c00,0xffe1218415400,0xffe2038184c00,0x15560515410504,0x15560519141008,0x1e0268001e0058] : List ℕ)[j]?.getD 0
private def w281 (j : ℕ) : ℕ := ([0x1f023406090824,0x1f026402094824,0x1f82620003c00d,0x1fc21909600805,0x1fc21909a00808,0x1fc21a09601008,0x1fc2310202c80a,0x1fc243084c0808,0x1fc2430864000c,0x1fc24308640804,0x1fe22188260805,0x1fe22906014805,0x1fe24188620805,0x1ff220c8310802,0x1ff220c8311802,0x1ff22241224488,0x1ff228410e0428,0x1ff240c8430802,0x1ff240c8611002,0x1ffc5ff8485800,0x1ffe00d9090281,0x1ffe0318940501,0x1ffe2811520508,0x1ffe4038285800] : List ℕ)[j]?.getD 0
private def w282 (j : ℕ) : ℕ := ([0x2aaa8a0482820a,0x3e0268001a8062,0x3e026804148052,0x3e02b004149042,0x3e02c8040a5021,0x3f02340ac01008,0x3f80f40ac00016,0x3f821a0a600014,0x3f82320ac01010,0x3f828608c8000c,0x3f828608c81018,0x3f828c08b01008,0x3fc21a0a601008,0x3fc24302e00980,0x3fc243084c000a,0x3fc28308641008,0x3fc2830a881008,0x3fe20c8a301004,0x3fe20c8a501004,0x3fe20c8b101004,0x3fe24188620c10,0x3fe25202248890,0x3fe28188c21004,0x3fe2818a820006] : List ℕ)[j]?.getD 0
private def w283 (j : ℕ) : ℕ := ([0x3fe28308a40005,0x3fe2848401d006,0x3fe2908401d006,0x3ff25082150814,0x3ff26086210884,0x3ffa032b040122,0x3ffa1425820608,0x3ffa48420c8822,0x3ffa8068250122,0x3ffe08c3500940,0x3ffe0c10838206,0x3ffe4222214881,0x3ffe8068448a04,0x3ffe8600624089,0x47fd0ff8214e00,0x47fd1fe8428e00,0x4ffd1ff8604c00,0x55521447041410,0x55530148510208,0x5556051d040208,0x55570058414082,0x7c03a000350094,0x7e031809600042,0x7f02340e40002a] : List ℕ)[j]?.getD 0
private def w284 (j : ℕ) : ℕ := ([0x7f02640d800022,0x7f02680e800021,0x7f030c09300022,0x7f030c09900007,0x7f031809600024,0x7f821a0d200009,0x7f821a0d20000c,0x7f82320b400018,0x7f830609880018,0x7f830c0990000a,0x7fc20d0c30000c,0x7fc2190c60000a,0x7fc2190c60000c,0x7fc2190e200006,0x7fc21a0d20000a,0x7fc283088c000c,0x7fc3090c14000c,0x7fe20c8c300006,0x7fe2188d200005,0x7fe2c204321088,0x7fe301884a1210,0x7fe30308940006,0x7ff17fc9210003,0x7ff17fc9810003] : List ℕ)[j]?.getD 0
private def w285 (j : ℕ) : ℕ := ([0x7ff2034a241104,0x7ff2034b040003,0x7ff2a404431108,0x7ff300c8c11018,0x7ffa4842488902,0x7ffa8068509808,0x7ffa812a089090,0x7ffb006d010302,0x7ffccff8304c04,0x7ffd7ff9205028,0x7ffe8414a21208,0x7fff0421c10304,0x82510d338001f8,0x8415e006901a00,0x8424e00038000f,0x880e0438034480,0x98081550514045,0xa0147801a20680,0xa0152484120092,0xa01a0868229200,0xc018f803a00680,0xc030e0003c00d2,0xc048d042490904,0xc048e000524129] : List ℕ)[j]?.getD 0
private def w286 (j : ℕ) : ℕ := ([0xc048f803600980,0xc0620985501140,0xc1107801a08680,0xc110f803a00680,0xc8109032408070,0x3e80d0f002e00b00,0x3f8099b003c00b00,0x788160e801e00680,0x7f8098e801e00680,0xaa8228f002c04b00,0xfe821a034422808a,0xff820e023223008c,0xff8305f006c01a00,0x1f086410d83800007,0x1fc8291e006805a00,0x1fe8608e011804e00,0x1ff80361847801600,0x1ff840e00d8191200,0x3f08941c07400cc04,0x3f08c8140e5031408,0x3f888620c80b00006,0x3f888620d008a8228,0x3fe806a250442810a,0x3ff80661282a04281] : List ℕ)[j]?.getD 0
private def w287 (j : ℕ) : ℕ := ([0x3ff80661284904241,0x3ff80662184604181,0x3ff820e0310710184,0x7809a0003c00b802c,0x7f090c21a01150450,0x7f890621886018806,0x7f890621886019802,0x7fe806a2185408502,0x7fe806a6084508142,0x7fe901a1225060418,0x7ff17fe0431620508,0xf809a0007c0164058,0xffc84a18142054814,0xfff80364246204881,0xfff8066c08024c091,0xfffa00e1816140850,0x1e0068000ff02e808a,0x1f00cc0007e017004c,0x1f00cc000aa029808e,0x1f00cc000aa02980a2,0x1f80cc0001e005c016,0x1f80cc0003c00d4034,0x1f80e20007601c8062,0x1fc08d0330000f002c] : List ℕ)[j]?.getD 0
private def w288 (j : ℕ) : ℕ := ([0x1ff881a21a0b201220,0x1ff8c0620689480005,0x1ffc81930603210484,0x1ffcc03248440a5028,0x1ffe5ffa418410d042,0x1ffe806b0189221060,0x1ffe80ca8504c09102,0x1fff5ffe4096109042,0x1fff6ffe3016141810,0x1fff7ff680c8831840,0x210947dd09438001fe,0x2403810e00d8114880,0x240a4f5120407c01d0,0x30033e00e803600c80,0x7a0167481d003c00d20,0x7e0193e00bc02e00b00,0xfa0261f007401b00640,0xfa0327c01d403500d00,0xfe0297c017805c01300,0x1fe00d8130e801e00680,0x1fe00d8131f005c01600,0x1fe04a3e00d802e00980,0x3fa05268056014804e00,0x3fa09851190461118046] : List ℕ)[j]?.getD 0
private def w289 (j : ℕ) : ℕ := ([0x3fe04302f00ac027008c,0x3fe0431a504940a50094,0x3fe08680c9f005c01300,0x7fa06256211881620188,0x7fa0a2147050c047010c,0x7fe00d814418c043810c,0xf822c070198065019006,0xff208c3940a501940250,0xffa0c454891221488122,0xffa1224b212880b20288,0xffa18208f023408b0224,0xffa20c06c81a204c8122,0xffe142603500d203400d,0xffe18111984640198064,0xffe206821a01a8229c00,0x1ffa18218946241094424,0x1ffa4220f103840710184,0x1ffe22172214883220488,0x3c02b0041710544131044,0x3e02c8041550544055014,0x3f0264040ad02a408d022,0x3fe24182f00b402700940,0x3fe28301a286881228488,0x3fe289015845601184460] : List ℕ)[j]?.getD 0
private def w290 (j : ℕ) : ℕ := ([0x3ffa4422870a142070814,0x3ffa80c150c542110c442,0x3ffe82242550910254091,0x3ffe90219506141150414,0x7c0330003e00d802e0098,0x7fc30900d843600c84320,0x7fc31803884e203084c20,0x7ff2a10462112a44a1108,0x7ff308819c066018c0620,0x7ffb00631c0c603140c40,0x8185e006c21a886a01a00,0x8848924241041b104c412,0xc014f002e20b802c20b00,0xc018ea03a007801a80680,0xc024f803a80e801a80680,0xf8035d207400f003480d00,0x1f805996045809600780160,0x3e80987801b046c01a04680,0x3f80c9b806c00f002e00b00,0x788160f002e08b802c08b00,0x7e8118e812a046810a04e00,0x1fc8290e033804a032804e00,0x1ff803610c1b044c10b040c1,0x3f08941c0f701d404202c803] : List ℕ)[j]?.getD 0
private def w291 (j : ℕ) : ℕ := ([0x3fe05fa0624c3110c0c3010c,0x3fe818919546511840650184,0x3fe881a06252610981260098,0x3ff802e308029c0a3021c083,0x7c0990083d20f083520d0824,0x7f881a2460601d806600d802,0x7fc906218819c066011c0460,0x7fe806a4184d092420d08242,0x7ff80665080ac429108c4211,0x7ff806a21824989220498122,0x7ff900e0c270154053014405,0x7ff900e1221a446111244411,0x7ff900e41107181860518106,0xf00ac00057015801f005c016,0xf809a01017405801f005c016,0xff0a241522548052a14a0520,0xff8a06230822c48b022848a0,0xffc81928604a143840a14284,0xffca03206464299082428908,0xfff842a88214e05281460508,0xfffa00e04326909842290884,0xfffa00e22125289482428908,0x1e00d800097025801e005c016,0x1e00d8000ae02b003c00b802c] : List ℕ)[j]?.getD 0
private def w292 (j : ℕ) : ℕ := ([0x1e00e80003700d801e005c016,0x1e00e8001b206880b202a80a2,0x1fc08d0390000f803a00d8032,0x1fc0b10003f00dc036005c016,0x1ffea40a82247111c04611180,0x1fff7fe70881d406500d40250,0x1fff7ff680c55815205181420,0x1fffc00e10358516104851210,0x1fffc01a14250e141840e1018,0x2203810c7801ac06a01a40680,0x22058415e4071016403900e00,0x2403808de3d787d404286c1c0,0x24226a11a044e113044a11204,0x3006821954045851604505140,0x320207e01d805e01580360058,0x320407e01d805e01580360058,0x7a0167f81e405f817a05901600,0x3f208c80d1f005c097005809600,0xf8226070596c35008ad520502c1,0x1e0258021b886621388460138046,0x1ffe00d903218411e045810e0418,0x3c02d006f6db5b02e809a00e801e,0x5ffd7fe8449e005a816805881600,0x7e0390001f807a01b806c01a8068] : List ℕ)[j]?.getD 0
private def w293 (j : ℕ) : ℕ := ([0x7ffdffdc2424c06815a044815204,0x842501f407500f4034e00078001d,0x8489e005b056c059056405805600,0x3e80c9f006c05b005c057004c05300,0x3f80956c057014c01f006c017004c0,0x7e8119f806e01b005e017004e01300,0x7e8149f806e01b005e017004e01300,0x7f8189f807601d006e01b006601900,0x1fc8251e037809c037008e03300cc02,0x3fe850823d08f022d08b021c083420c,0xf80a60103740d503340c50274095021,0xf80ac0106e413904a40b902a403900a,0xfff8824d543540d403150c503110c40,0xfff9030ba12a84a810e843810a84281,0x1540c50003f00dc03600bc02e009c026,0x1554d0102aa0a8c2a20a2c28a0a0c282,0x28411eb878e1cb870e1888602063010c,0x28821cb07241c307040cb03240c30304,0xfa01a3f00f403b00e402f00b402b00a40,0x1560517c01b806c017805c013804c00e00,0x1fa034492d24a412d04a092c24a012c04a,0x3e20587815e0458156043814e041814604,0x3f20342b24ac823248c80b242c803240c8,0x3fa034492d24a412d04a092c24a012c04a] : List ℕ)[j]?.getD 0
private def w294 (j : ℕ) : ℕ := ([0x3fa08c31c8c5221c885211c845201c8052,0x3fa0c810dc43610d443400dc03600d4034,0x3fe0626235889423508922348890234089,0x3fe08c518d423418d023118c423018c023,0x7c21307831e046831a0458316044831204,0x7fa12253154c443150c413144c403140c4,0x7fe023627188c427108c227088c027008c,0x7fe0910db034c0cb030c05b014c04b010c,0x7fe0a12c70b0c247090c0c7030c047010c,0xfc20d03c90f202c90b201c907200c90320,0xffa184492d24a490d242092c24a090c242,0xffe0832cb0b242c30b040cb03240c30304,0xffe1091ac869218c86120ac829208c8212,0xffe2067605981560518136049811604181,0xffe24206e41b806a41a806641980624188,0x1556144324cc91304cc11124c491104c411,0x1fe218818cc63218c4630188c6221884620,0x1ffe2121534549143450905341490434109,0x1ffe40a2b84ac123848c10b842c103840c1,0x1ffe4424aa522942a50290aa422902a4029,0x1ffe4424cb132844b11280cb032804b0128,0x2aaa8825551544545150445511444451104,0x3c02d0042e90b842a90a840e903840a9028,0x3f828c04ce13304ca13200ce03300ca0320] : List ℕ)[j]?.getD 0
private def w295 (j : ℕ) : ℕ := ([0x3ff280c1dc07601cc072015c056014c0520,0x3ffa4246d21b086921a082d20b082920a08,0x3ffe2147505c4165058413504c412504841,0x3ffe44266a192862a182826a092822a0828,0x3ffe8124595161449512105941610494121,0x7e02c8001f807a01d807201b806a0198062,0x7f82c204a592944a492904a192844a09280,0x7fc321026a49a826849a006a41a806841a0,0x7fe31082a4ca922a44a90224c8922244890,0x7ff220c7701d407301c403700d403300c40,0x7ff288440ed03a40e503840ad02a40a5028,0x7ff288450cd43250c5430508d4225085420,0x7ff32203438d0c3428d08143850c1428508,0x7ffa8145589542518944245891424189042,0x7ffe9025925648582560851254485025408,0x7fff0283914e442914a4419146440914244,0x7fff0901994664189462411944641094424,0x7fff1022a64a912864a1122648912064811,0x80a5e006e11b806c11b006a11a806811a00,0x8224e463908e063808a462908a062808e00,0x3fe841a0627c21b085c213083c20b081c20308,0x3ff803621457054c147050c117044c107040c1,0x3ff880e0614e313884a312880e303880a30288,0xffc80d28300e3838c0e18384063818c0618184] : List ℕ)[j]?.getD 0
private def w296 (j : ℕ) : ℕ := ([0xffea01a308324cc92304cc12224c892204c812,0xfff806650823948e122948a121948612094821,0x1fff7ff700c1f046c117044c10f042c107040c1,0x1fff80670180d8c3610c8c321098c261088c221,0x1fff806ac084c4d3124c0d302444d112440d102,0x1fffc00e0836591960649192045911604491120,0x7e2098781de0657555d450154042f48ad228081d0,0x7fe121127849c12684980a7829c027809c0268098,0x8245e0e78193dc4f5120c4810dd23348c0207c01d0,0xc060fa03b80ec03a80e801f807a01b806c01a80680,0x7e8189f807a05e806e05b806c05b006a05a806805a00,0xfe09481d4a7521d427429d027400d4a3520d423428d023400015,0xfe0237f01f407701d807501d006f01b806d01b0067019806501900,0xa111cad72b1c3570b5c2c70958b56295835609483c20d482c2090202,0x3e08981f3f7cf9c166cb5b2c65b596c601073b1ce857b15e841205a4168,0x1fc262063558d463458d043550d443450d023548d423448d003540d403440d0,0x3ff8036218551d545511d445451d145411d045151c545111c445051c145011c045,0x1ffecc011f047891e047411c2470117145c1161458115345451504509141450080c,0x3090473d1ce47351cc46bd1ae46b518f463918d38001f507d01de07741dc07681d9076019a06600fc,0x210947dd1ee46dd1ae45dd16e44dd12e43bd0af41bd02f38001f706dc1ae05dc16e04dc12e03bc06f00fc02f,0x1fe21286a65a986a25a884a652984a252882a64a982a24a8815985641588560149852414885200a642980a24288,0x1ffa40a5a25688522548825d8972255895221d887221588521a24688122448805d8172055815201d80720158052,0x3f828c01cbc72e1cb472c1cac72a1ca47281c9c7261c947241c8c7221c847200cbc32e0cb432c0cac32a0ca43280c9c3260c943240c8c3220c84320,0x7fc328035ccd7235c4d70358cd623584d6031ccc7231c4c70318cc623184c6015cc57215c4570158c562158456011cc47211c4470118c4621184460] : List ℕ)[j]?.getD 0
private def w297 (j : ℕ) : ℕ := ([0x8489dec7791de076b1da476819ec67919e066b19a466815ac56915a046b11a44680fe037b0de43780dac3690da02fb0be42f809ec27909e026b09a426805ac16905a006b01a40680011,0x85110103e3cf8e3e34f8c3e1cf863e14f843c3cf0e3c34f0c3c1cf063c14f04363cd8e361cd86343cd0e3434d0c3418d042e3cb8e2e34b8c2e1cb862e14b842c3cb0e2c34b0c2c1cb062c14b04263c98e261c986243c90e243490c241c9062414904,0x80c97e35f897a35e896e35b896a35a895e357895a356894e353894a352893e34f893a34e892e34b892a34a891e347891a346890e343890a342888041f8c7e21e8c7a21b8c6e21a8c6a2178c5e2168c5a2138c4e2128c4a20f8c3e20e8c3a20b8c2e20a8c2a2078c1e2068c1a2038c0e2028c0a2,0xc0158fb63e58f363c58db63658d363458bb62e58b362c589b6265893624587b61e587361c585b6165853614583b60e583360c581b606581360450fb43e50f343c50db43650d343450bb42e50b342c509b4265093424507b41e507341c505b4165053414503b40e503340c501b40650134044600,0x1fff806702843050c03cf8f3c3ce8f383cb8f2c3ca8f2838f8e3c38e8e3838b8e2c38a8e282cf8b3c2ce8b382cb8b2c2ca8b2828f8a3c28e8a3828b8a2c28a8a281cf873c1ce87381cb872c1ca872818f863c18e863818b862c18a86280cf833c0ce83380cb832c0ca832808f823c08e823808b822c08a8228] : List ℕ)[j]?.getD 0
private def level0 (b j : ℕ) : ℕ := if b<8 then (if b<4 then (if b<2 then (if b<1 then (w0 j) else (w1 j)) else (if b<3 then (w2 j) else (w3 j))) else (if b<6 then (if b<5 then (w4 j) else (w5 j)) else (if b<7 then (w6 j) else (w7 j)))) else (if b<12 then (if b<10 then (if b<9 then (w8 j) else (w9 j)) else (if b<11 then (w10 j) else (w11 j))) else (if b<14 then (if b<13 then (w12 j) else (w13 j)) else (if b<15 then (w14 j) else (w15 j))))
private def level1 (b j : ℕ) : ℕ := if b<24 then (if b<20 then (if b<18 then (if b<17 then (w16 j) else (w17 j)) else (if b<19 then (w18 j) else (w19 j))) else (if b<22 then (if b<21 then (w20 j) else (w21 j)) else (if b<23 then (w22 j) else (w23 j)))) else (if b<28 then (if b<26 then (if b<25 then (w24 j) else (w25 j)) else (if b<27 then (w26 j) else (w27 j))) else (if b<30 then (if b<29 then (w28 j) else (w29 j)) else (if b<31 then (w30 j) else (w31 j))))
private def level2 (b j : ℕ) : ℕ := if b<40 then (if b<36 then (if b<34 then (if b<33 then (w32 j) else (w33 j)) else (if b<35 then (w34 j) else (w35 j))) else (if b<38 then (if b<37 then (w36 j) else (w37 j)) else (if b<39 then (w38 j) else (w39 j)))) else (if b<44 then (if b<42 then (if b<41 then (w40 j) else (w41 j)) else (if b<43 then (w42 j) else (w43 j))) else (if b<46 then (if b<45 then (w44 j) else (w45 j)) else (if b<47 then (w46 j) else (w47 j))))
private def level3 (b j : ℕ) : ℕ := if b<56 then (if b<52 then (if b<50 then (if b<49 then (w48 j) else (w49 j)) else (if b<51 then (w50 j) else (w51 j))) else (if b<54 then (if b<53 then (w52 j) else (w53 j)) else (if b<55 then (w54 j) else (w55 j)))) else (if b<60 then (if b<58 then (if b<57 then (w56 j) else (w57 j)) else (if b<59 then (w58 j) else (w59 j))) else (if b<62 then (if b<61 then (w60 j) else (w61 j)) else (if b<63 then (w62 j) else (w63 j))))
private def level4 (b j : ℕ) : ℕ := if b<72 then (if b<68 then (if b<66 then (if b<65 then (w64 j) else (w65 j)) else (if b<67 then (w66 j) else (w67 j))) else (if b<70 then (if b<69 then (w68 j) else (w69 j)) else (if b<71 then (w70 j) else (w71 j)))) else (if b<76 then (if b<74 then (if b<73 then (w72 j) else (w73 j)) else (if b<75 then (w74 j) else (w75 j))) else (if b<78 then (if b<77 then (w76 j) else (w77 j)) else (if b<79 then (w78 j) else (w79 j))))
private def level5 (b j : ℕ) : ℕ := if b<88 then (if b<84 then (if b<82 then (if b<81 then (w80 j) else (w81 j)) else (if b<83 then (w82 j) else (w83 j))) else (if b<86 then (if b<85 then (w84 j) else (w85 j)) else (if b<87 then (w86 j) else (w87 j)))) else (if b<92 then (if b<90 then (if b<89 then (w88 j) else (w89 j)) else (if b<91 then (w90 j) else (w91 j))) else (if b<94 then (if b<93 then (w92 j) else (w93 j)) else (if b<95 then (w94 j) else (w95 j))))
private def level6 (b j : ℕ) : ℕ := if b<104 then (if b<100 then (if b<98 then (if b<97 then (w96 j) else (w97 j)) else (if b<99 then (w98 j) else (w99 j))) else (if b<102 then (if b<101 then (w100 j) else (w101 j)) else (if b<103 then (w102 j) else (w103 j)))) else (if b<108 then (if b<106 then (if b<105 then (w104 j) else (w105 j)) else (if b<107 then (w106 j) else (w107 j))) else (if b<110 then (if b<109 then (w108 j) else (w109 j)) else (if b<111 then (w110 j) else (w111 j))))
private def level7 (b j : ℕ) : ℕ := if b<120 then (if b<116 then (if b<114 then (if b<113 then (w112 j) else (w113 j)) else (if b<115 then (w114 j) else (w115 j))) else (if b<118 then (if b<117 then (w116 j) else (w117 j)) else (if b<119 then (w118 j) else (w119 j)))) else (if b<124 then (if b<122 then (if b<121 then (w120 j) else (w121 j)) else (if b<123 then (w122 j) else (w123 j))) else (if b<126 then (if b<125 then (w124 j) else (w125 j)) else (if b<127 then (w126 j) else (w127 j))))
private def level8 (b j : ℕ) : ℕ := if b<136 then (if b<132 then (if b<130 then (if b<129 then (w128 j) else (w129 j)) else (if b<131 then (w130 j) else (w131 j))) else (if b<134 then (if b<133 then (w132 j) else (w133 j)) else (if b<135 then (w134 j) else (w135 j)))) else (if b<140 then (if b<138 then (if b<137 then (w136 j) else (w137 j)) else (if b<139 then (w138 j) else (w139 j))) else (if b<142 then (if b<141 then (w140 j) else (w141 j)) else (if b<143 then (w142 j) else (w143 j))))
private def level9 (b j : ℕ) : ℕ := if b<152 then (if b<148 then (if b<146 then (if b<145 then (w144 j) else (w145 j)) else (if b<147 then (w146 j) else (w147 j))) else (if b<150 then (if b<149 then (w148 j) else (w149 j)) else (if b<151 then (w150 j) else (w151 j)))) else (if b<156 then (if b<154 then (if b<153 then (w152 j) else (w153 j)) else (if b<155 then (w154 j) else (w155 j))) else (if b<158 then (if b<157 then (w156 j) else (w157 j)) else (if b<159 then (w158 j) else (w159 j))))
private def level10 (b j : ℕ) : ℕ := if b<168 then (if b<164 then (if b<162 then (if b<161 then (w160 j) else (w161 j)) else (if b<163 then (w162 j) else (w163 j))) else (if b<166 then (if b<165 then (w164 j) else (w165 j)) else (if b<167 then (w166 j) else (w167 j)))) else (if b<172 then (if b<170 then (if b<169 then (w168 j) else (w169 j)) else (if b<171 then (w170 j) else (w171 j))) else (if b<174 then (if b<173 then (w172 j) else (w173 j)) else (if b<175 then (w174 j) else (w175 j))))
private def level11 (b j : ℕ) : ℕ := if b<184 then (if b<180 then (if b<178 then (if b<177 then (w176 j) else (w177 j)) else (if b<179 then (w178 j) else (w179 j))) else (if b<182 then (if b<181 then (w180 j) else (w181 j)) else (if b<183 then (w182 j) else (w183 j)))) else (if b<188 then (if b<186 then (if b<185 then (w184 j) else (w185 j)) else (if b<187 then (w186 j) else (w187 j))) else (if b<190 then (if b<189 then (w188 j) else (w189 j)) else (if b<191 then (w190 j) else (w191 j))))
private def level12 (b j : ℕ) : ℕ := if b<200 then (if b<196 then (if b<194 then (if b<193 then (w192 j) else (w193 j)) else (if b<195 then (w194 j) else (w195 j))) else (if b<198 then (if b<197 then (w196 j) else (w197 j)) else (if b<199 then (w198 j) else (w199 j)))) else (if b<204 then (if b<202 then (if b<201 then (w200 j) else (w201 j)) else (if b<203 then (w202 j) else (w203 j))) else (if b<206 then (if b<205 then (w204 j) else (w205 j)) else (if b<207 then (w206 j) else (w207 j))))
private def level13 (b j : ℕ) : ℕ := if b<216 then (if b<212 then (if b<210 then (if b<209 then (w208 j) else (w209 j)) else (if b<211 then (w210 j) else (w211 j))) else (if b<214 then (if b<213 then (w212 j) else (w213 j)) else (if b<215 then (w214 j) else (w215 j)))) else (if b<220 then (if b<218 then (if b<217 then (w216 j) else (w217 j)) else (if b<219 then (w218 j) else (w219 j))) else (if b<222 then (if b<221 then (w220 j) else (w221 j)) else (if b<223 then (w222 j) else (w223 j))))
private def level14 (b j : ℕ) : ℕ := if b<232 then (if b<228 then (if b<226 then (if b<225 then (w224 j) else (w225 j)) else (if b<227 then (w226 j) else (w227 j))) else (if b<230 then (if b<229 then (w228 j) else (w229 j)) else (if b<231 then (w230 j) else (w231 j)))) else (if b<236 then (if b<234 then (if b<233 then (w232 j) else (w233 j)) else (if b<235 then (w234 j) else (w235 j))) else (if b<238 then (if b<237 then (w236 j) else (w237 j)) else (if b<239 then (w238 j) else (w239 j))))
private def level15 (b j : ℕ) : ℕ := if b<248 then (if b<244 then (if b<242 then (if b<241 then (w240 j) else (w241 j)) else (if b<243 then (w242 j) else (w243 j))) else (if b<246 then (if b<245 then (w244 j) else (w245 j)) else (if b<247 then (w246 j) else (w247 j)))) else (if b<252 then (if b<250 then (if b<249 then (w248 j) else (w249 j)) else (if b<251 then (w250 j) else (w251 j))) else (if b<254 then (if b<253 then (w252 j) else (w253 j)) else (if b<255 then (w254 j) else (w255 j))))
private def level16 (b j : ℕ) : ℕ := if b<264 then (if b<260 then (if b<258 then (if b<257 then (w256 j) else (w257 j)) else (if b<259 then (w258 j) else (w259 j))) else (if b<262 then (if b<261 then (w260 j) else (w261 j)) else (if b<263 then (w262 j) else (w263 j)))) else (if b<268 then (if b<266 then (if b<265 then (w264 j) else (w265 j)) else (if b<267 then (w266 j) else (w267 j))) else (if b<270 then (if b<269 then (w268 j) else (w269 j)) else (if b<271 then (w270 j) else (w271 j))))
private def level17 (b j : ℕ) : ℕ := if b<280 then (if b<276 then (if b<274 then (if b<273 then (w272 j) else (w273 j)) else (if b<275 then (w274 j) else (w275 j))) else (if b<278 then (if b<277 then (w276 j) else (w277 j)) else (if b<279 then (w278 j) else (w279 j)))) else (if b<284 then (if b<282 then (if b<281 then (w280 j) else (w281 j)) else (if b<283 then (w282 j) else (w283 j))) else (if b<286 then (if b<285 then (w284 j) else (w285 j)) else (if b<287 then (w286 j) else (w287 j))))
private def level18 (b j : ℕ) : ℕ := if b<293 then (if b<290 then (if b<289 then (w288 j) else (w289 j)) else (if b<291 then (w290 j) else (if b<292 then (w291 j) else (w292 j)))) else (if b<295 then (if b<294 then (w293 j) else (w294 j)) else (if b<296 then (w295 j) else (if b<297 then (w296 j) else (w297 j))))
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def bank (i : ℕ) : ℕ :=
  let b:=i/24
  let j:=i%24
  if b<144 then (if b<64 then (if b<32 then (if b<16 then (level0 b j) else (level1 b j)) else (if b<48 then (level2 b j) else (level3 b j))) else (if b<96 then (if b<80 then (level4 b j) else (level5 b j)) else (if b<112 then (level6 b j) else (if b<128 then (level7 b j) else (level8 b j))))) else (if b<224 then (if b<176 then (if b<160 then (level9 b j) else (level10 b j)) else (if b<192 then (level11 b j) else (if b<208 then (level12 b j) else (level13 b j)))) else (if b<256 then (if b<240 then (level14 b j) else (level15 b j)) else (if b<272 then (level16 b j) else (if b<288 then (level17 b j) else (level18 b j)))))

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def field (s k width : ℕ) : ℕ × ℕ :=
  let q := if s%2=0 then 0 else if s%4<3 then 1 else if s%8<7 then 2
    else if s%16<15 then 3 else if s%32<31 then 4 else if s%64<63 then 5
    else if s%128<127 then 6 else 7
  if q=7 then ((s >>> 7) % 2^width,s >>> (7+width))
  else (q*2^k+(s >>> (q+1))%2^k,s >>> (q+1+k))

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def read (k b l c : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0,_,_ => []
  | n+1,s,base =>
    let g:=field s k b
    let w:=field g.2 l c
    let id:=base+g.1
    ((bank id) * 16777216 + w.1 + 1) :: read k b l c n w.2 (id+1)

end YangSharedTree


namespace YangPackets


/- Each block contains at most 64 rows. Its low forty bits give the starting
index, the length, and the four widths for the row-index gaps and weights. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
def block (v : ℕ) : List ℕ :=
  YangSharedTree.read ((v >>> 22)%16) ((v >>> 26)%32) ((v >>> 31)%16) ((v >>> 35)%32)
    (((v >>> 16)%64)+1) (v >>> 40) (v%65536)

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
def read (blocks : List ℕ) := blocks.flatMap block
end YangPackets


namespace Cases


private def c3 := YangPackets.read [0x1b6d450fab6786b64a2a61330bff96cce6180c1f0000,0x93867f9a6fcbb54a19bb9b7c35d2ec2ee5010101f003b,0x876d8837d9cdccc21959346ec214018081f008b,0x414182c74ab82bc2674ffd3355e90a180c1f00bf,0x54298e5ea72ea1f69ff83cd9accc8c10147a3d5d2f0783a1f2682001560100189cdf00fe,0x20b34a1c04fbffd66ad689c78f036f3bbd29fdb4dc1ecd6a006566a0ac7056018211f027b,0x9ac1854a3b300a01b9c7abfbd544001df7ffe56e8db95497fd7e21d4051391da86018211f05f0,0xb399df1fc669a4b1c27470704f1801631661eda272425b050aa8521b17a0101d1f0949,0x10e7143edd1249fa702c2d3226c4c23b562b35b50d307f010189f0c66,0x1bb152c7f7c202a9cc3317c96837cb09d0cd8f0069e6d1b0290f5a7d432d0420b270e8010295f0d56,0x11731bc02d68600081d461617]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound3 : YangPairTransfer.MaskBound 3 :=
  YangPairKernel.bound 3 8 c3 (by decide +kernel)

private def c5 := YangPackets.read [0x849024040aa08108a0820987fecd5d1a3d41ff7cfe1737ff99ffdb2fd5a7b2869e819189f0007,0x444c6802f9a0c5db8331143b338aceee01d2556814018905f015a,0x48f648dda002aadfad419b3bc7f65be4ace18101f01b1,0x25bf9a7fd731730128faf9a8c4c4346b46ca201b0c3a18981f01f6,0x29bcfc69261fbfb810d56e3bdc82c1618c663b014059621807b269318cdde701a5123e10b00000018a15f0275,0x24c40c1e20ed49f8465aa39a50a5724be88fea3ff5adbff531f89d5ff81c6c12e01020df08bf,0xe422b7fd1bf6a24c34474e031b96862ecf00cc7c6acf875894cfb086b213880313c28018255f0bbb,0x9bb7ef97b75c114213681840c6300d142241082600801025921154]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound5 : YangPairTransfer.MaskBound 5 :=
  YangPairKernel.bound 5 8 c5 (by decide +kernel)

private def c6 := YangPackets.read [0xab3d484ae3efd244225ba385e352028b831dbca0c5762d8842916d276c2e50968351800990622fdc344d38fbc7980503a98df0001,0x16ea6020f11fad12080191c73fdd03620de6410b00d71033d9f7d8efb57dc92df2fac823284d0347527c85f82183a949f011a,0x10b9122092ebc44756b2ec2110edbe5b2121fefd234685a89d13b9b3885960581f049aa5effcad10e7f74483e4e203aa0df021e,0x40693dd05413ad9f01fbd302bb5fd5a0997615f6b24aef304449ffcae88576d85d7355a5a316eb0b0f54b53ac95c2803ca0ba28a03aa11f0434,0x198c56b93555af19d2028b4501912206700cf5938836d27db83d5c9740e5274723759a9933d311fe0e9fa7cca4c308b80403a251f0806,0x34a9612ccd4008144cb4a682c0606e1de4075da0ac8b0065ae1dbe07f96fba1901885e02102ac8e5438d8098b4805c5003a9d1f0bc6,0x1b493e8c86263b7a491f81d3354f7ede9e369767cb3095073f35c183e33b2b650c49927c57843a105f0dca,0x188d7fb31cdc9473fb2525375c7790817295a06844faca4a98fe53c8ee62eec398e10a12be05108571503a249f0e56,0x1281dc6be3a098a070263de15350c2ecddb458f0e79bdcb222f4a81b0f88ce6de67b8c2945da24434843c1a387f3c003a1d1f1024,0x1aedd8a9b91892389643a83bcaddf7980a5cb7bf6790bef920f3e21e062751201da13eb28c60fb114afdbb5b7060627d36c2e340003a215f1337,0x4a2a040019fc]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound6 : YangPairTransfer.MaskBound 6 :=
  YangPairKernel.bound 6 128 c6 (by decide +kernel)

private def c9 := YangPackets.read [0x9014c12194b46039e36f1b4d86f3c8331aa17f5d63705e74c61df3789f39cab84294105050211cdf000c,0x169ed67e5f9bbc7139f7dc8c394e4257b6979835d5b63f4f301a5e198c2ab3e1c2564db02098df0182,0x2cd71e246ebb040c806c590b9059125e0301cfea324f3f7a4cf8beebeea09e3b9ccb55a480209d1f037c,0x40220857d36d6eda80902021064e7191dc18834125e2b7047ffe38eb4db40809d912bc9ff13c72ea021211f0649,0x28e26257ba32f2f7371cc9abcaf21e7d2402557701197b2adc945ae818949f09b9,0x3a116c858c0ba5267a3e402ae9636dca03c02755275251e835dc67944201898df0a98,0x1085ffb407fb0f43859fe143f9fac884e54b3b6e28fcbca04b5029f822ae0e1f02008794a020a4df0bc3,0x153f9f7cf7bc7015207c9cac1f910b431f75584c80ad5a4dc15063d013dc83310209cdf0eec,0x5c7490a10b9a01bb10b34349a0d40d15a4353b300d957c37e727ece2f01696ed6f4664a3238018a15f1090,0x395fde53fcfa980794100070200e01c02a5573e96a0d5ce4e9a0020a553160b]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound9 : YangPairTransfer.MaskBound 9 :=
  YangPairKernel.bound 9 16 c9 (by decide +kernel)

private def c10 := YangPackets.read [0x8826a28d819996213c8affbe227a1d63b171fffbcf8965501fbc135f97ddcc9b5ffdf7ff79a599586efb8e00c0b56683a989f0003,0x6181803a890b359a6aa20720e2014170d87d95cf521e837e700b32ec2bc2d8dcc0b7bb19b398843c625004b0105170056e003a9d1f0129,0x3c99b97ff80fbbbe227fbc58208324991955617e43a52b49766a044bacf32b20545b466302cd824b3342b8331c00b03aa0df039d,0x9c2993f2f679e207976584d7b2d4abb78c3fa1fae713c18ee83671233e59387f30b14056fdf8344c44ac3a83376cafb3471658603a1d1f05c2,0x3206aa0b8a022addc56d9deb569c8650514acac7305924c4863b72eaaf750d7244374909e06a52c437ab03218df098b,0x12fbd9bd0b497ff17a2b89314a28ed5ea7dff9c3b31cfac64a2b542fad11588e415e6887529248d3c14fd6c28c803220df0aa0,0xe0802974b1309144b6c4e0a7a538b07b3f2598dda62043c2a2d8ce5fdd65950b179abaa1fa0ef717c8021a70f051bfeb60e03a1d1f0ccf,0x35741376a54580145d38b7964145e4f23bbe83428dd2305a9d367d054ffd0c75d7a7e2bddc32145f100e,0x970839f9bbb2a2b76f3a610d28f9bfdc5ecf8affab97f871578fe6c4a0ae3d92da3eac49d70d48b002c038f15ab9ab73d8403a20df109d,0x8531e28e17fd1faa3ecb1db0d996538ea297c704fbecd492705b9a4b2a610ab868ce0c04a9c740e069afda1d72c996203a24df1492,0xbb446585f991abc2d9d3b569aa5542a4cb10403a9d0b176e]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound10 : YangPairTransfer.MaskBound 10 :=
  YangPairKernel.bound 10 128 c10 (by decide +kernel)

private def c12 := YangPackets.read [0x3ee1fdfd030242592fde193916027bb2603ca7eea5513af0fdf83316204e67c062c9fc8006efe5c5e2a8bb8bec439888b5fdcdd3c2664040431d1f0000,0x646488aa2ea0ddb90791df5680347909afea4e69c048b0eb0ed581244b6127fe89f4a1f95a5ee00802e52c0324fdc46befde03a4280400431d1f01e9,0xd8d772ed401810bb21d0a854d21bc700719fbd9d77f14c99a820a0100a8d16810bee10af2162018250b4ed9af4211a0086b784022361e5064043215f04bc,0x3608c44aac4a4182809114de89811fdd1bcec2d1aa7848b1919c140a28ac86fa203109e04037b28ef67db081d13df001717fddd3952a0431d1f08a2,0xadd0a98e692f00dde882b3401abb0f795a2dae876bf62c01e548fc4fa86a52ec5e612c87bbca7796a65d6a624042949f0b4f,0x3f077b8b0c995f33910b2e76eca2608980e96d4b931b7d5e98bbf77394dc45c6c3f99e195ef831d1a2ca8f675279c5a0528d56003324042a11f0c0c,0x5b83590904088e8202542be11838e0d42349d073ea978c4a39314529ced102bb3f8f7ddd2196ab1a63b13ae8bfd2b7990429cdf0feb,0xf30feb7fbf855ffcc5fc55572dc497d89dd356dbe019ce97a8826e3881e6b19f6d2324ae4daf3366559630547a1f903a9c9f1161,0x49e411d7ad77b10b8501a3b08a210c388329035eb06cf0905b8800d15243be171a948261f0061f3f9b40a30a084e7e9938af52644a0d90042a15f1300,0x2e35030f8f63976298fcc1df08dec044c1ca56ba72f042662d37cdd62cc5880100432151175f]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound12 : YangPairTransfer.MaskBound 12 :=
  YangPairKernel.bound 12 256 c12 (by decide +kernel)

private def c17 := YangPackets.read [0x5018c40205003df9e8e124c40f21c3cce2cf9445b633748d25d0488f2ae04001898df0018,0x1522225914a656be30206c3afd84b650ef40fe57fe4b7f2189c1f0182,0xc5464fac9ed242d4bc3d658f8ebedcfbcad6180c1f026f,0x247967c83b055a59c0efdc084fb1768aac36545fc188c1f02ad,0x7ffc1efe6fb867f8821955b8425cc4089a49c50d92de42107839018a45f02f4,0x2e765cb79f740610bfd1613c58cae06f7f8154b135812c6fffdac30ea940cba5a2018251f04b5,0xc3a46864078421a57c74139ea3e866095aaf765553e020009932ae1783bd77deb8f90018215f090e,0x2251902a5f4d0e312b4b9fa0a326c53fd83a6100600291ca3c90c1c5c965f0f300e550cf28010299f0d5c]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound17 : YangPairTransfer.MaskBound 17 :=
  YangPairKernel.bound 17 8 c17 (by decide +kernel)

private def c18 := YangPackets.read [0x6e73fe59fab260e73009ec7cc65e0bc241e389a1578df7ee881ff4b5dae8126a42512ea67a14001108a38c1a0a0aa65f703aa0df0008,0x24a7eed776d9cf24d8ec65e3bad79a1c0f25d100a4f3652c287596426816344e1c4671145425157476a1d700343d03a94df0237,0x322842e85457798806d2f6aa17f55fdd9e6eab13f6087b83d0426407d6cae14648c5713a082139bd18075e7dc0e03a98df0359,0x61be1f9841cccb8afeadba2ed804eb14a875c0872b64b9daea47af810680f66b603c0e4313901ad4b0941956d1d8bc03a211f047b,0x653a03c9fe11fd23c8cafa1ae6adc46892da0b47485d1e3bbab43ca4fd196564c7211dc8d3021219092b913283a949f07ae,0x60864ca856906e98a4639415331900447b6bdc447c5fffe8728a4a35dbbb8ca833c1664ea18d201f0b458a2787eea34942d0bc03a215f08cf,0x1963a242795f0234f1a427f7b96f668d6367df0d95898062d0b82e551cc30335582b491cee3846703a109f0cd7,0x29383eae83de2200850f52607167f88935fa61974ebe1a05e41e69a75b3a5413c22d195a93ae98704eb0832149f0d7d,0x8cc677a9e15ada83d2172e7a3025602a0996f8d020290426c5e0ccbd5772f1678fd4f34ecc00ead647224aa1ea803a1d1f0e87,0x2166a86450a0c78f470f93564f4b11fdb2db1015dd20cbd1eb7fb69940874ff476580024294dd6811f50d0e6f546d42063cc6032251f1071,0xaf1fffff89fdb16ed5806a67ba5598039a9481624]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound18 : YangPairTransfer.MaskBound 18 :=
  YangPairKernel.bound 18 128 c18 (by decide +kernel)

private def c20 := YangPackets.read [0x50df74ff7e625f4e3db4d005306e5679fdd3ef9ba2eb7ee4134c1673f39a8809d88df08a25b138d9f653f1ba6de318bffb84903a98df0019,0x1f70102475a18b36dd572d903644ed908fb501619aecd9eb0b33dd25c99c4c69f92016d9621083641906ceb2eac03a98df0232,0xae1dc5c6c0808fbdadb3a158860a565d22183a167c11d1623f026118cb0cd65e402eee2285adb77c993f4e2c8d0d025f1003a9d1f036a,0x65e49220561ca74682042381c23404c9380f01164fdc54a6b22824d1e5fcec7fa125389796117844bff25f24462b083b507003a9d1f0591,0x512606bf02c9f01cb67a30094c71c4315413e183100ea52687682331efe340fc1b5525ca24ce95934384654250484db44b0320a0190c03aa55f0844,0x18ed00c8cac29152f23a41b62860305d9b63ba46ab083dbf66d3fa805bf58e17aca8561e98a1fd298c3fe083a989f0d73,0xc4473ceabb7f64343975fd120476e88043c1bd54b257f3fb36c881efa390618ca9ecdd3d68656411e9cc16c65c9503a18df0e5f,0x899c5b4e671616c6e3e4213dd98cf415f7921c3f2474e8f816639507a24ce8e2930b1581d38b2142477eafa4b715dbf4c5ed52a886c03a215f105f,0x6a479bbaff9568235513c1e2605c31223663b1563889a550611c92fb4f0d48da01161821f5803aa5551716]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound20 : YangPairTransfer.MaskBound 20 :=
  YangPairKernel.bound 20 128 c20 (by decide +kernel)

private def c24 := YangPackets.read [0xfbebee4585fdc4355fbc2e01d24182e0619bc58bd49e81e340e9351968ae41fbd1610147a304dbbb6c17ca82f9beb5c7955fef24203a9d1f000a,0x10cfbb4e049b0b4a1512500e8449e402f27f6a1801a55f0afacefe164b27ee9e4f94c6165fbe785c649ebdc68f2010f24f303a9cdf02aa,0x1c05cb098ccc2223a5f0eb9bcfbb97fb3bec5fc0dcee7df3fba6ceffec6bf654e87e2aaabf760921c5824e9596c4c3dc7392d53e303aa0df0498,0x4fce352df5fb74c7972c19bd5eaff67033432bf6dbe9bf5e3f0113668b76077fda38fdbde8a9c42f247572ddc1388ea6306b98003a211f07f4,0x4889755c23811f424f4b904341a88a8e1fee6efb43b001342ae771b5502a05ab8b87bce77e2741de7262fca8fa2935f9a03a1d1f0c42,0x671f117f07bdbddf8e9afe735c520439aa50187ee62ceb0d2e3586f68e74fded9d861411a1bb67eba97b6683a189f0f12,0x35da85c388ffaf3b2b75bf52bbfa3c7d9bc750056d8a191d2508100d8361825cd4f0d0a8c5592bd0d0f770f7775be8903a24df1005,0x1ddbc19dfd1e7bdd9cc258850adc7e0c57c5936c75249712c6080ef8cdd598693ece069f147e002c1995b93b5561a03a20df13c0,0x1dd24928b15d1c92b65342582ab622d79357a688fbb453562e7d0a5a003aa58f1623]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound24 : YangPairTransfer.MaskBound 24 :=
  YangPairKernel.bound 24 128 c24 (by decide +kernel)

private def c33 := YangPackets.read [0x51ae40683a19540c8fca8092f6c59cb63f0948ef5840b6e881e6c0dcdcf426d0492080dd663902998df0013,0x75e7df3240286405e80733eed300307588c90ad377b0205ee6a6f544ec30c5a922d76fb970602994df01a7,0x40332364118f074aa5cd50c33d97447b886444be2d8a50b94bda8790bec5302f302368b43af402998df0312,0x2714703029120c9c2f9465b868ade8a571c44559ea874cb2c49d0a39559ba4594fd1f2525e702998df0459,0x9c76f1d3407b50a1007f281d45407c0db0d7dedf579e8e46013f0c09840362fffd0430602918df05b9,0x2c88940e02781728d1d000801a1790fc1a00b00bd73e88a2db3fffc5e389862d0d10665ecb00c13d80291d1f070c,0x2c00602c50a894e0daa00097dd8ae69887565bc02c7cc9d1a95c946ca9447c798768c8392134180291d1f094c,0x1113e1c93086d7313f9f0ca6ef2fa37c94b7d0b8a7818d2a730a160d87ff51046fdab1ee614d948947f9d670029255f0bdf,0xd21498280e15f9808068a31b4b0048cb03a519ed2439729f89ff155a7be8fd8ef2eb53e50291cdf1140,0x270fc5b46e3dfcbbf5f6e7c28ae6fe858a211c53d3b74f78a08cac82004b917cdf6746c16c538ece680029211e127c]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound33 : YangPairTransfer.MaskBound 33 :=
  YangPairKernel.bound 33 32 c33 (by decide +kernel)

private def c34 := YangPackets.read [0x5fbc7f37ff3bf30c4121844f66cb2667b7db2f59a15a4469db58511f7628da090189cdf0017,0xeef35167a466b0c3e10fac87168e66afedfa18181f0306,0xdd28dc15729ed9a37e93208981d3b6e6180c1f0361,0x51491164c5e6a08e7829988b344b64911a2188c1f03a1,0x15ef2f1af6ea4c921652600ddade66656180c1f03d9,0x243fe9f8a1c9f498bf93ccb1d67f94d8be5350052e882beb83c4488304510189c9f0410,0xdca57196614c3ba478dd5d170b2ff002bb35b1b04047e20c5805002106225ba2f54018255f05b9,0xb1c540c8eafef9ec040014155f90120009ffc444c054682601b58c1c2358d3765216c018215f0ba4,0x6bd22876db3d31ebac4ab6203f24a8a4c818c54e1564c9ea023406d32f243118010215d10d7]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound34 : YangPairTransfer.MaskBound 34 :=
  YangPairKernel.bound 34 8 c34 (by decide +kernel)

private def c36 := YangPackets.read [0x330ac1a8f01ccd372499c108e2bb37ee5860671895d0c0b8c4b4d40502edbe7040066404bdecfc23f83cff57e7ffbd79503a98df0001,0x182c0a8a7f45e19c50412b8a3aaff6cbfcd87fdc08a7ffbc2f53f1841bf29c5432499064fc43bcb1612af408e0d83a1c9f01c8,0x22d3503cc222c2dc85b0835334ae83c130799bcc3c6f0eb91130b2beb2aacb6a2905e91e3b62a8216bbcec8491ff703a98df0361,0xe12502cf5872836029b2794fc0b395c702203b2d87e0003392d6f0ce4e02218358a393605a4b1d6106682a689806e93a09a03a9d1f0489,0x19eb496ea97fffd8fb7bf6669b369a2e33dc94746fa60e02b719f002065f9866f5d03a11566a61e18d774e7ce71cb03a18df06c0,0x7a16c10bf04b23e0614d5d837f5e6cb95cfb399c95401e157612875812b5480e918158f882201259f78a6424591efe62b571a14adc03a255f08b1,0x6eca226733cc6fa20018a27101eb344d0a02abb7823e0b3fd59d9e7ff90dcdb505e67c830495186b82a4eeeb447e123803a211f0df8,0x4b9f3d0619b2cb2b40bf28e86a0cf142ac01543d8b3d21036740dc0bdf30494c472be51d65ccf9003a109f1143,0x29891700dc85a3415876d66bee505058f87d7c42750ea99b35c6f40045539348d8bef8aa6fffd242a132260e03a18df11df,0x25d37109286cbc76be6578d30ca7731c142026f734931e8fce731da7d348a0de31efca338881f719c66f8ecb411b700b7b000c3231d8182803a259f1355]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound36 : YangPairTransfer.MaskBound 36 :=
  YangPairKernel.bound 36 128 c36 (by decide +kernel)

private def c40 := YangPackets.read [0xd2058185c073116d6ecf6e5c0ffb83045fdc48580e6d50e551f16f20b6c98176d21b771abfef80b47fe2a46b5230fb762cb7efaf203a9d1f0020,0x3c80c9b419b7f9923609b1d22c0a942ba40a8fa7663acc44426a054639fb975186a648ddbefdda1c40d70280182d03a98df0348,0x792898dfe707f117a2081c652a7e7171ba54bc4a95cf980af46cb0ab41c8309f78d8b110883a2a9142dbfef1e1212d00403aa0df0447,0x224c04fd53a58d12e48136bffcdf8de61981815ae04806ee002aa8ca9b2290c9480194ea112250114482a0aad8dd3603a9cdf0690,0x2bbffd880b3576f59d8c83ece1caefdaef47f4a1079b0393dbe48276ed53235f21b902057c95e483d78a379aa3791d000dd9e5d803a211f083a,0x774a05a8ef913dae9e4c630b118115bdb975e4e073cff779e097e8c318555dff0d0ad7612cab0b701ff91e6d0981fecdf8bbbfd103a20df0cfb,0x241d8a9fea77d48814ffd929fe0f13f8949fe6571b56ffb4e400cb4cdcfe9d9d9e03fdc50ad192051084d4694db2b0725c8b83603aa09f114e,0x1a3a6c8f816dc420080b609e984adb2608111b20dd034a04b81503361ca314fbac86ac067e403d823d081604e6492042f6ed06c48803aa15f151c,0x7115c4a71b4e60a7bccb44603854ab3783345399b52842573de102a5f87c0ff3ff9e56a3262c9d54062f497d1d804603a1d1e193d]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound40 : YangPairTransfer.MaskBound 40 :=
  YangPairKernel.bound 40 128 c40 (by decide +kernel)

private def c48 := YangPackets.read [0x2482068dc3d0639840ccb02130ef0f7642a084467374630268f79cfd0906460bcfeecf25ff868ae76866029a11f0017,0x2041bf0fcdb917e7f5c6b63e9a8023c2b98c82271ed240aba265f584d3c2dfffeaa01b31202918df02d5,0x128c59364b9bf47b9f8a454cbba1b9b6939c5c245b6cc290c1f0434,0x504db9746b9c3b99a16b5328005804849eff2a1a48429081f0461,0x2a0e105d50b1feaaba6301b8d41e765a88c49ae06604294d11429901f048d,0xd125444c1100a9f46d9aabdb7a052c462c2615cd229081f04c3,0xe4e0df135b4746d02b3b785726c2b2d4656476776d06821081f04ed,0x76be3de582f4028abb45db285c6cc11a1ca81e09c394904290c1f0520,0x2bbde1452ba441e0c040f43aadfb04583fc6c8051c6cbb5411e525693015bf61c5288fe315c02029211f055c,0xe15e472d081d60e5fe8ff4bc2d24853a6b74770ae8432607df88011d4dffcc79fdd8442665d4bbd7ad4020a55f0864,0x2881db68367e406b8a7c0efd0bbaeab02ef4080023d99988073481e41c874262f950ea1d06143585c020a15f0dd9,0x12a5e60f38e6898bf2a51a1b2c7b7f4146398800a10fe8e9718fa2b40312803f08e40c47073302030029215d11af]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound48 : YangPairTransfer.MaskBound 48 :=
  YangPairKernel.bound 48 32 c48 (by decide +kernel)

private def c65 := YangPackets.read [0x6902fc51829a633ad1c5801402d25bd876cf7b558219a03215f24dec9139061b8a1232694640211d1f0016,0x203c562bc070182880511c1701e03c160ad8e3fef1e783982fe763772a941837c771ac5013c3258020a11f0278,0x2b3b82826ea0615eda4261618ad59437e208c6208c1f0575,0x14d1c873d47036f498add4ee3d7478e12f7bee06c3d38208c1f05ad,0x5742ca33648ab23a4e249811a48c88ed9c64821081f05ee,0x177f40022e425b0d5bb0a8d617d9c50f6566dc46208c1f0619,0x1b581f8ba1fa8e37538d8c130050851045437822616908101a5182855a162821149f064b,0x575972c69b6afc6b2d1bb3a1c01e8aa90568030418857406b94b9f183461ca33110301231604018a15f0707,0x52c15ca895029292456b88353065e33f58cd5bfdbadacac4bfb599e46cadd07fe422cbfaf680be0020a55f0c37,0x666c13d0e97162c9ca29ea405232daa44840e8de9f8a9d4d47b4921e31a3935838b34020a15c12b4]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound65 : YangPairTransfer.MaskBound 65 :=
  YangPairKernel.bound 65 16 c65 (by decide +kernel)

private def c66 := YangPackets.read [0x717a1cf1dc4e7de7e8d1fdec5fd2cb367470f2260e45071f66c50f6525493f2dffff4fca468dc6f8e5f38660595d4305a7b31cb40429cdf0039,0x22cd8aa3f8c3f68fc0dc7494a497c3c8a22653ee9e436c3a81d0821547976da84c3ac228705fd98518a33e227db295f1d604298df02cb,0x3fffe454a5c929d0f98cc997b1c4bce8407e44579391643ea45861c28f462f1570f7ffeefedecf44cebc497fec0cc03f2035c30429cdf0404,0x1c1a4d3c9bb210a8f869df816c92700e441da8dc537c31fc4d4068bdc276db3297c93c6ce80a1b43fe83ae071d043145f05f6,0x1873a870375b881ab3dbb1fb9be7d1946c1c728c22e9fd1fe74ef848c1ac6896d4c1fb464f4466e303c79ef1efebf0c042949f0689,0x7977ccbbe5c20097c899a3ded344a7808b33acbb0be76c75856819f328108c25a600a3642014669a130bba815dc0f35ae216fa0e738fc042a15f078a,0x34f2279cea350a28680d7af2120386f5318612ea44b79166e0f05f4aa0a7c9297780c60a03a02bc5504e3088afee0aa751018042a11f0bd3,0x1366db884dadcfbc5a6c82803a1f990e551801e13b872e0c55836d002fc021a903641d9e44db7115d8aaa4a0680fb8e4830a1069389040429d5f0e44,0x111bcb9361def33822f52e9502a958c2a1054da21e4aba83d95afff593093fe5152744abe1218d9f05f5ae94d9f5440da164f50edd8298412043211f1291,0x1a442d57a699d38a5f7d26ee3cdb581dbbd9c61c123a0c86fe54a285980ec1cbd19df8ed113c30a666a4b814b22894c46880bb18042a11f160a,0xa2e900c4e4ecab7ebc1014e0f41640d2c7073eed41e348ab2ff173859ae53d3e08100429d5318df]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound66 : YangPairTransfer.MaskBound 66 :=
  YangPairKernel.bound 66 256 c66 (by decide +kernel)

private def c68 := YangPackets.read [0xd1ab8331a204090384831fb908e6730b4530b96cffdd9b512c2b07ec41c3fcdb050e2b3bd9f723571f0baffc6c60820ce4ad13400431cdf0023,0x44c1800b1caa69105289a5aff180feb0e0dc740734795ebcc2330db045c541048e188dc87abb055925750a14e4dbe819b277b0f0a6f3ec043211f0215,0x5604d0da1238dc8410c0a7685064839183b5ccf17068c5ad0bace0108164cd50287cc208c2ab93403e76840bcb09f322004318df0579,0x1628d6b27b189df6566821f8b67f736270743d94c535940c1cab42274a3198e68996d123103662b46e217c3780329583a821b4a640520431d1f068e,0xd9e4985d05a8148ac0851b80cc7283d0b14428a54a6341024dc384cb2b795336abe121d4c7ee757ed29033f086b10291658a2b2994d80431d1f08de,0x53036110e2a1043cb134e706b579a6e0adc21ab307fff4b339460958ccb19f70b192a17cc05bf6dff39a5859d3c7f111974faea3446e4042a15f0be9,0x42c5e2f119de97ce7117453b0783b69945cd8e61a080af44c2a83f2d7e0034022c5eafe52213d61210686a1cf6bf519ad80ac060431cdf1197,0x8bb20f25ac911ccc7b325e071c33ebe707c8a83a44c6e49c1fdfb1aa6157e791327f05fcae453d36a99f87c4db286df544a230544229b6042a11f135d,0x1280c077199fcabfd7f6a2c0f1bdcd762feba7b681be6c204bcbfc126a387a862781713c92634afb7ed04052568a4c50233039be4464fd40429d1f171e,0x19f94b5d9a74c974d24d7613e0a4708944a86c283d067510152ad7dff2d04e95ac3703a98d61ab1]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound68 : YangPairTransfer.MaskBound 68 :=
  YangPairKernel.bound 68 256 c68 (by decide +kernel)

private def c72 := YangPackets.read [0x17b694212e3f6dc2aa061b8c8203dad286c2c61a169f3de8c9a13551e70f020a19fa1a0fe2d4e1b773cf138c82249f5e1fbb1d22151ad24060431d1f000d,0xc742637f7a72c1fbe3ab4a11d8813622556c03e48801b80281981aa02900ac00a34a650b98cf9ac0837e4aba50288b113e53cbf88542e0431d1f0377,0xaa7f6fbbacea8226dc5005f3d7f48c663d09249e02051944cc891d597400aa47ec9015c439d94ed580f686a9c8a95dfc98bd04318df0611,0x28b1e45007eeec72af2cea7e4c8d9a8af6fdb501e3730bc287f920424288d839b4fbacf58e8a4cf13de8b42b91cc931baa944f6253264e0429d1f079c,0x38ddfe129b703c7285ecc673f71a1c78a43fa1c1f8de4dfd8e183525c39c0777e08face4476029d362cae43fd53f75384030623f3e79c6042a51f0b33,0xeab89139201403800d8d952900fae93c6aacadf306498d862f6289e6ea7c7bc8e27e81aaab61ea58883bf79ded1382e9112de6737829cce8042a15f0f9c,0xae0c1557716d94e443f12bd5bfb34d8fe1c07881aba6b28c57ddb87a6efbe8b0531dba01ef671b6c7accac1e6e842949f14d4,0x5d76057b3ef625dd00a40fb61a036f1f333b40f312aef4d040d3b3972094a2c0984f1d8648009670614463c022046c06f5a05e010e0431d1f15cb,0x68e3e132e16aee7bb536ed34af54177656853bfd88918a8104b39184349079182e1f0be157b21b75ef5330bfc67fa17e84fa04e40431cdf1829,0x967e62c1d608b74d4ef4033e8a6086d4673136002a726c7108b5108cd26cb5be4d765ceacd1f452c18f5b39b8a1104298df1a8e,0x679e36318318c431bd0]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound72 : YangPairTransfer.MaskBound 72 :=
  YangPairKernel.bound 72 256 c72 (by decide +kernel)

private def c96 := YangPackets.read [0x1a92a240b54c1a946a33755e99601c432251fa987b8aa5304290056838f7017617ea7511520f691a4ffe67fb4c01e6e032211f0020,0x781cd86591c96013a21e7e95c5ca09eb29a04b4efbd59a3a04000063a9b411e5311501cf74e008014603218df038c,0xc56a6a41673d6975150d1259cc52189807d6661c9729dbd6eb3c7e1d5bc0425c8121fd4e2f82857b03198df04b3,0xdaac73b06a8917342903449464341d4854ba8682de28b2133ff4fff031941f064b,0x15dccdb3912e614d72d5b12c5a5f03d8951a1d5b0037ea5609b3568231881f0695,0x61819daac844815ff72862293b824c41798592c738f33a028a6c2bc404320c1f06c4,0x439cc62bb79b83455d9387791fb2f4314ced56130bd4aabb015960b6b231881f06f7,0x13662c8404d654c6ea546492cb7332b464d827bb72c2580c9f33031881f072c,0xdf3bf92dff4f8fff147f486ff491ff6d805ff8dd3582a393595345eab26288e1470756c239431a01f0754,0x132884a411bfb428a7212108568ae0004334d6b731defc6382b8890e455928ce104feeedc868b10a58a3255c5e30313ea20031a19f0a24,0x2f2f0d53095649bfa33a8faa274686c693273949332037b50892b89a5b96401b8b360b463628c1436904029a51f120d,0x2fcb54c9ddedcd1d274015397380291d49156b]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound96 : YangPairTransfer.MaskBound 96 :=
  YangPairKernel.bound 96 64 c96 (by decide +kernel)

private def c129 := YangPackets.read [0xb7c6fef5780ea6bf5bfaa45514bcf9d3f809bf606aa02bf73a293db2ffd7b42ca218e029a4935089d20387b120d07918429c9f003b,0x2e45e07b3955fd30e0969258cba9c147f41521b43bbe2ee074603b29b6b576f2289b7e72bf52c5de24ce7600eb2584e843189f0188,0xabca9d3e25fffd2ca8220986fe885ce97d010499884046a1416a283e20404c23978d3e4eccc97d4e4c1883967d587b478015fae492a844043211f028b,0x6d444ed661942b40e68af612776aa202316630c55dacbaf9cf24e36cb37f9d4510a2a2ec0dc6ba6bc14fcd83a949f0596,0x15ecc121d1abd51eb11ca39e3013e5a1f7c90c8100f17b37ad4251206bf65cdbe0e42af5fc0f62ebceca286d7c00bfffc02b0429cdf065c,0x20607f5d831a51d606c55147ffb5124f0161d3e3fe31d04028c13ea27a92bd22c755cc477111eae49394076873042949f0851,0x1e8e33d0c3ff7f36098c4bf3243f837d5caff97b78c5c68641a0fca94ae3dbbec75051109a58c847c8508d38116202117c69c8af0429cdf091e,0x16009e9d54e0af8315d39dd411f3dfef7e6879d4281ea75f129e485d6c7650426edb7a9e32780969027e12c8c65347804298df0b3e,0x523ecea38bf8a3e8de90b6e9f194b30dc4a569407ca89c5904c8b78d880196504b268d175a8ce058b44a21d8ed690029a7c1d6fc2625c042a15f0d65,0x1ef013aa1428f681ad7cac40e334d1018520a00d4e400080217aa5376c8eefa9bf2e62bde2f79690ec883a831bbb8024f87adb20429d1f121e,0x525e01758236a4baf367b318c4222fa2cf3540c1f55f6295069885ebb651d12fdaeb3eebeae8c68252938d5866d9166fbdd06c420429d1f14e3,0x11f5f91b482cdc6445ef5e92b4eb5185f3c0aec858bfd989406f16850e31e103f00dc042a5521750]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound129 : YangPairTransfer.MaskBound 129 :=
  YangPairKernel.bound 129 256 c129 (by decide +kernel)

private def c130 := YangPackets.read [0x377101aede2fd55b7ef01b0820e0ca95070327ac979a562c6b5b8e1af49118a79e298f121d59c071b089443e16083ff767904318df0004,0x2814e056c060570480102913130058d54340d0cb76ac05052a0c8008af398b664fb15ff0432309a0ada3e10349c233ddcce532fc53886043211f0140,0xe60ff6e8120903d764924f5fde72d82f043603815615c316bc939fd06b094cabb7fc4009138e9920100e7e5d100e84306ed2311a0906e04043211f03c8,0x2e1b2a3b37955d8f4236f31ac6d148903fac32345888f84a820b6e139273ae3eedec810b21f31c30841b4188dc3fb843149f0782,0x16775ff667fc6e630bfc5487cfd8af5bfbf8b200c0f8d286cedf0703374414305c2e0082b5f0426b7ae8ced0a2ae93e016e0429c9f083f,0x47c55ea5b0db07d846c21fcab879dac23c6fb54dcfcc353e03f16c538fbdbbf17034620d8acec2fc0fe71a1da65add80b02ef15692800429d1f09d4,0x84535dfa32e944a705dfc1707e6aa58b06fe814634a4bb2efa8ba1fde2012753db8ec94799878c181b1308648b862e6b3577fe47fb2e042a11f0d70,0x95329bc0e757c0d51075704363fcb13232cde742d26e00ca7c146a01c3039dc3b40c8e2538a5706372aa199ede878a3757e1b05bc4a3f5a0429d1f114a,0x17e1194323873d01a58f4d531fbd07dd0b003131adb7937c05ad9d19cc97d92299a0dac97843685830a3d6f5f20fe1af7a0232a4800431d1f151a,0x415c57cf076e332f0073699d6266c29d596e6fb407c9142aacc5cae36ce7c8448252d134c9ba34043215517f0]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound130 : YangPairTransfer.MaskBound 130 :=
  YangPairKernel.bound 130 256 c130 (by decide +kernel)

private def c132 := YangPackets.read [0x2c64142854fdc46a0bc15cb5b444a488cc2156d97097a471869031c51410a0a48419ea2758bace0a2eec0fca75ed0bbc45cd7c3beb60431d1f0004,0x5ea25baccc770f6d2b6c54e595a39a40b5af80849779a9a0b25520489e2a331f0beb16cb26cd9092180818170d323b3bbff7bcf6c84c043211f0234,0x1d30938f175619da72c944c4e71ba8120d878c0683295c04ddca4a3bbc9afec13cd79de8ca03585fec2856748cc3460db71fb425904320df058b,0x2d2fc9695c550315019f828e3bd419f92812f8dad730c12464b1e4b1109dc02c140716fc9525efee2d3b423d5c1c2a83a843149f0806,0xa1a4fad74fe0b23b22f47f226b316acbb18031e1f184c49012d9886cea4fe46bffa5ebe5ea420a0db504130a4eee5cc939e450245e042a11f0902,0x1b112fb9169960d070beecaf7825113f8cc72abd6cc2f59a492cb0929436230e01ce729bfda8f715a47f53e1fd4e1ff7bb8ad9df0429cdf0c39,0x3ba16e2c0bfa21524a10c6869a7fb3d558836f8cebc7ddd847dcc879b01ea761cbde4bc6fbf6fdbfbdeb12be8487fa3b9188d653042a0df0ea7,0x187080cd9c8ca2b4dd97799c44b4643902a96b35136e7348e51a21b701af27e1c4d9940776120a10649170a5a3220d8d93850bc000429d1f125d,0x5013cd867279a89cacb8961ef728315410b1ebe50c392d3516fd72b43f7893ec7d75e6c8402a1d722342f882a6b32a839f6d5d2380431d1f1532,0x279e77bcc53f3de1efc07162804b98709086de7bc9eee27f1573f595077e22f88527abd68596a3a2310b85dc71ba4582a3d516a561a0431d1f1858,0xb274646fb7403a14c31b87]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound132 : YangPairTransfer.MaskBound 132 :=
  YangPairKernel.bound 132 256 c132 (by decide +kernel)

private def c136 := YangPackets.read [0x3372659fde86985a6adc665bfa99ff7d7ee6c61b454b494a26ae2a57f8950a9a57a2c23b0ed08c7676f881e641216ff2c18b7d66898f320431d1f000d,0x20092fdf713f60ec2f3638e1d26e7e23377d8729f90b2755622a80b3c072df7dfa58345d9b4867906e2872b03cabd34897834c541548fdc5c20431d1f038d,0x300c00b112c062f0b0eaaea4a8eda3a04e751bda14b46248b13880967cb6415d0fd4d94bfde462f303248a2d71a043149f0798,0x1d5c73a8a797b2cd4926a42b24e28d624aaf5d451c6f2b7c155ee326cbed6ab6caec2c015b4e744738b123ee60fa038aec5390384990b2760431d1f084c,0xd56872caba12095a4c848100c3daf5c00656866eedb0b1a1584b30d2d2e5a9d399f2a078a246dfb92d8a992022b0100dbee39cc90900429d5f0b65,0x2ee4c9bb00d6742b889471b558abf92b35df31181e662ccc41dfbf1120ec8a80bfff13f14751bba2f80017d776a7da0dbe6e3be84508ce0429d1f0f5b,0x18e611d64f3c09fcb5ceff920b97fc975bb73e26ed6d46cdd2353bcac7f2b0c0ae5bbf69c46c1bc900b96260b3c42985f1384,0x45c22bcbe9697499cb62633b9d867ee39a74ea7fadb26b21a18ee5ed4645daab49c8d5ec875b3a54ed776042989f144c,0x8ab7f5238d21a631e5b64ea435c8ae9ef587638001f2de63067a79fcb76b055794c38798c8864fc8059ba1e40429c9f154d,0x1e122f4760f80abd0155e059f81f98fde4f55ee0cb0abdc97d6f5da1e31aad43673f03bf018cc5f86c455e5f73da0cf16837cef97f3f90cd20429d1f1690,0x42ce4b3c0fedbe7b2b93967ef2db10553492e003a9d0b1a8c]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound136 : YangPairTransfer.MaskBound 136 :=
  YangPairKernel.bound 136 256 c136 (by decide +kernel)

private def c144 := YangPackets.read [0x34595593228085ffef4a5199fbc216c8bdc11c1e2075e45228826c0a7c1dfdcd5a6423b0a7c6892263d6cff4e2ee029a51f0008,0x4d14104e0814169dfc7bdff10ac2fe2aab207b1989eff10197ac24bd285e22778fcfc32a2f4165900d02920df048e,0xe501d243d29c080578687110a988b65c8c0aa4ea46ba2288298c1f078d,0x2ab5f8f32e805b2546291e21c2c57c0a816390c4a306cd01362298c1f07be,0x18a3142a53645724b73a6a4852910312d4a2e554d4f892ca1da298c1f07f2,0x40422da0165e5cba3527b1d0aaf05e1a374363204b61dc4be290c1f0825,0x5b9b7250617b5f466c8350771728cac2ddb8851ae0c0cba29081f0858,0x23a2d1c6a45ba53781e504e3cd1a4c00893c2fad244898597fd190b32f37f8485e05bdc2eee0070300ee64708002128029a55f088e,0x1b78a08139e0bb6df55711008c0b0f28d6861f140829084b854320269405625df76dfc7d06ae437587d4029215f10f6,0x8920308ac974763f16f14fd263f4c79c218140168989a5702118d41610]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound144 : YangPairTransfer.MaskBound 144 :=
  YangPairKernel.bound 144 32 c144 (by decide +kernel)

private def c160 := YangPackets.read [0x903d74c018a60193fb20826010840d1cc35f1d486854135b17ea74c7404b9f73d8197e50fceab01351de5e7f8ea08a8a49e5586d103e1c0431d1f0014,0xb07d22fc8f57701440926afab374647f6069b539f4dfba4d99cae59400d8f34105288a3264479fdf1cefde48520e18043149f0385,0x4e94ef3129d049a9728fb9b83a93ebbeda0b5528899e69e82ed952c487cbde2605023235ce4860a823d824606d118278628fcc058860431d1f043c,0x48a1e95b2444605e25f0036a225d7486ab9800584a845e93a0babaa58af1bbbb9fbd457d38ba07003d01812087036e6ff190431cdf0680,0x931e615188c2f754b79aacd61713f99356b5987854a63e9e1011cf4af0d7ee02dc2f4e63ba08ef0fa8ca156ae20042949f07ca,0x31fc800802b59e032d4220137571cef61a04682a6f1610400bac29ed7dc0731b99963c9c682fc0c3e3bd3dfc2e28adb95ca454d828375d24ca6b00042a59f089f,0x26cdfbcaf124d09754a49358c7d4fa723368e859ef1803a7ac8a155d3a20ebfdd13650db5541f50a9a76a1529b835b7cb0e383f1d05380429d5f11b8,0x3d11e920aff78fa801f02e9cc0928042ffb85416a19035aed5a53328e63aa0101c54581fb48a27fdc2f3528d9741d252ca39a73f3d04320df173e,0x490b4b84e91254fa9ebaf5bcea294d9f7cb4e026e58bc04207ce588c340ed683340e40dbfb5bed6b5360fe9a05c0a6e7703a98df199e,0x35d2d152b6aa46f88ab71f3c4c1c919800a9a8f33eff133e282c762bf0d2daac7a2cd4af84294991b28]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound160 : YangPairTransfer.MaskBound 160 :=
  YangPairKernel.bound 160 256 c160 (by decide +kernel)

private def c257 := YangPackets.read [0x1435284c039aa9fe61a8470550ccee129f30841d7f451832f37800284267e88b29571c600211cdf0002,0x403f389e07a2fe2641bf47eac2514803482aad04479067b8b39ac024d261406e985eb644a0209d1f01bf,0x60a4325d7bccc3503a5a1e30302143bcbc3e70616011d0c40600e7ee73f3fc810209cdf04a2,0x19387581492c7c7e38a97cd932c308c7f9abfd1efe387f3e03fdcaffd9f94dfe1d7f20e1fd79c20a05f0628,0x549d82134ded9d461158d854df86a730bc0d1ec620881f08c1,0x1af5b91636ad825d2d689660e987e3d0bdae3e03e208c1f08f8,0x56aa9131c563b20c0fa4f663c7ae23454e21aac20881f0938,0x19967cefad92bf28d126180ae73d6f3c61252a4cb1115454210c1f0965,0x1059534c1c96c087a898abc7e42feff0f454c18a97f291642ab97e76656d2a4bb889d1294be702c00020a15f09ac,0x1f620a2e662288db3a06c51d1e2de484d75bc04adb7cad3be8020a591102c]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound257 : YangPairTransfer.MaskBound 257 :=
  YangPairKernel.bound 257 16 c257 (by decide +kernel)

private def c258 := YangPackets.read [0xa5b9c7c39e9b520086206b785ea0ee4a0f361c8af8b3516e03d0d4840cf58d12d6cb000f5bbf1cd2274f60d03a18df0026,0xc49e01681124b356e6a80b62400b41a082c0748a1140440220501f5b67ddda59139a9fbea64f980c1b7bccc0d55650a38e7d403a9d1f0149,0x1cc3ba24e2e5ea1fbddc10922ba8e011ba2358c7b8ede3562aeae2dc85a3fefac004c3eeca1c07ff209f26ba26e4521581049203a211f03e0,0x6602cbb41987b2227be6b017dbe4cd9707de0c914a5b179b3783f6f81492cdb6fc011c3773f1e686edfebf390a2f8603a18df0724,0x2131e76e330856e727949fb951e9b0fefcf44e614bf96bdf3b3e83298f705df80a69bcc53b7a29e12c7d83a149f08cb,0x240f7b60aaf1521ed76a07662a777a343fd0ab6d416025a0eeb549cb92d901d21947c566a064c3600482c68a92936a7ee03a211f09b1,0xc3bf07369f67b7fc1d1db5c7835123e5410b088ce67d3c18cbc2feccfb17be91395f81ca6269b4a37003cd09aabae1517a03a211f0cbf,0x46547bb6669412257f43e0586cd5dad8ba166f6b55534a237d4fd96ff63cc5f8b3790bdd08d58130c8a046c099a3c60c03a1d1f1023,0x1afc9eac502fe8ee1487e064d4c469540d2f12793f333cc9d94586a2e0499e16d02e5334ddc0da0cdbbcca9cd86f6d2226ae03a1d1f1355,0x31d635d8bd3efd4c696205e2e092f070f07ee944b0622714756b35589fa2b5dccf5ecf23061bda70b1605549039ae7703a98df17c6,0xcb3e0b04cecd2e9517041bbb7eeb8889e6091d8b63644470140af436b9a1a75cd9e0346032191719c1]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound258 : YangPairTransfer.MaskBound 258 :=
  YangPairKernel.bound 258 128 c258 (by decide +kernel)

private def c260 := YangPackets.read [0xb1620755bc199c5187741ae9b10b00e2da254993240646ffbb5ea60d903f70f2a158097c69250082eff5dc7fd777a5d7f436f8c0431cdf0002,0xafb5d8b81a75bb7eeead415dc0139807bff7743d158acc072ae42ff7307fe2a81309b481445dc79e52196d82288570acaa5381efa72042a11f01ec,0x1f607d95e0213a548ad1050bf018319826a5937678120a31501bc06d020db8f15236c793388046d6044e0745cf7f7de9dca32ca88a1ca0043211f04ab,0x20c98c400c3573e42834bfb9646b94190b8641949f4d70e822d8ce340aa0500580501018dd7fd30bfffffafc36069d32a910f0429cdf07e2,0x54cb306ea9bfef68a63111e9a810cbbf9da7ff28093c5147fa0affe12b5ab84b3b08231d269f348180b24d91a25ce71c212023a5908b04320df0944,0x28938111ca68cbf253aed5d18b8e88da30caa34cc46eaa3cf36ce250acbe509caae048fabb99d7dcb8004a68c8c4bc0811a0680429d1f0bdc,0x14f8a0e1fce395041c1ee94328f7fc7f14ae3a32741ba56c38c3eddd7ffe33d6001440970aaf1d2a454594e472285d114a2928b32270042a11f0e29,0x1598b6e046ba2b0112049012240c1e8222f878c880791ae262e0766a97bfcaa940458d1da52a5918d682cc030d862456c389b2081c50a2e6d44043215f11c5,0xb40fd4b52db0bfa92ad94baf128b557eeefb70fe90390e12ca19deb1b559104518821b3027288a90ed42b78095abf35fd6afd0f3e1550c0431d1f1659,0x1b33f5f3e985a8190091d2b53aa23756ab04d1d95a83e51eac1fc12fce8f59f6ed1720f96042991519b3]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound260 : YangPairTransfer.MaskBound 260 :=
  YangPairKernel.bound 260 256 c260 (by decide +kernel)

private def c264 := YangPackets.read [0x16bebd04bffa5e9da186d516095e18563d9612c814ca4e61632108e8318326d49215dae844807b01091c74ff4b0931f23ee0aed4181b30c043211f0009,0x32339ec463971b7371e77afacc90a312c223fe6aab7b0d57031d527b694b6fd956b2b4db40daa0a0919dcc90140a572082d18f13445f7a043211f035b,0x101106aa19e555fdd32dfff3a0643b81fed02421b28a0302c361dfd4affa0a398928ff040b67fd0718054c85fbd3f314c5fa9338431c9f06d9,0x6a93f8071fe50c61336b096e2063da0e21f6d074017cbd5bfb0c9a96d724975a13997ac809c59190991bec946d2e89fd66110431c9f08b1,0x6d17e57658c19c41e32a45a0019904785166db165fb16cf80ecf97c2924a787340443d43093799ec9042b4b1507b9f1cc0a74520429d1f0a2a,0xeb902814e3afe738eb83b403c4a6b7a0522526f298e6753660e3d01d257c3a0b374d9f71a7d200a52e65e6ce589eeaa5a22d596042991f0d4f,0x28f1da2f075d9a35798ad0ad5364d7575d7d752ed9190ad793658f0f51c9898f2f80c9dd94b59172cace68f61714151ddd1450f2042991f0f92,0xe5185b50a720889d5a6c3b205807b021a6d25998077d209f8b750c0cb43306546d3a2d91b6aa21093bdffadb783f77a5f7155bde0429d1f1217,0x1e70627278dfd84b381bbf7fe57df7a4b0dc0e75110ba890d330054c11d9750d2ecf6d55c887680f10e71774359d4721ded23f4803a9d1f14a8,0x824e3922e8ba2588b4046c1256309808b545e4c9d38f661b3a68c7e3e168af93321674fd41cb1fed8051e1f007add6da14e7e0764e0429d1f176a,0x4f5f7ebbf9dd56268efae420dcd6ab5013b03068b117690601177aba45d8f9b115f5316042991519e8]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound264 : YangPairTransfer.MaskBound 264 :=
  YangPairKernel.bound 264 256 c264 (by decide +kernel)

private def c272 := YangPackets.read [0x3e163409a2dca49770232334007ac5fba0f4d5100ee248cd06474af207923c2867443387a22d3c64215c7fc277c8b617e7eeedd7c74692c0431d1f0015,0x20129b88a99ea937080461209425cd24700046c98f7dc99995ff23316eec00b1e98f7ab0ffb93a02d203086910d610869a28e0c0fee043211f02a8,0x1504901ea2b492e5090b602e09740a803202962075d63bd118d023118210eac45ba42911fe869c5e5e7a4f84f5ff87bdb9fb5e4b6c848b66043211f0525,0xe55fe683e64e16d461f8e598c9eb695333735a0e0321ff79836f7c2004849a4d2743305e090deb1c74603fff182f0a0525071256b0431cdf0824,0x2cd29a001f672c94404615c94c7a16712ff05e305b067e30b060d51dcc7c0b59346d3a30d399b770e0fa8d200e8eaface1d45c1c7b1d640429d5f0a55,0x6f8c67c948322e91877ff38b531de1b326a28133cada964eec7200113c84f54d3e329056016c2ab01dedf52ddf577276bf00c858626931cfc042a55f0e4a,0x1efd007d97ba8cc4ef51d7c4d2f7a9702cf506768ed7d2cccd9c8787e1018d06a676c2b930660680f5df544ee808142279acb2f669cbaabab4042a15f12f9,0x4915259ea8a8400f82b24d2a14c70c81cd8c445a6a53dd6eff88f5d109e2b12110d337d10bc3a194c0d44a69d573eeb2f3080a90504318df181a,0x2aa141e0e5557f9c025265230e518412585282502c4229f5a80594d3c1da972cb2a6b54816e427b04765a4bf2b2c9e0403a98df19e9,0x41f14a125636a1ec7b33a9e9f4748fe4af9402193ae703a948f1b54]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound272 : YangPairTransfer.MaskBound 272 :=
  YangPairKernel.bound 272 256 c272 (by decide +kernel)

private def c513 := YangPackets.read [0x6eb671b2d17fd6e0c7a0b848812968eeb30e4d26e2306fa033b155e3b3081202c826ed1a5d84ec70958b81c4a51f395210f5397f70431cdf0004,0x75efa0b79eea8c9e7f854ff68a708ce950c8d268192a3c84ce4df82c6c1d6ee16021e02830d3c678c347a9346108303621843189f01b6,0x4006098164d12708097dfeec50802855ac98ee85aaa5d169fef061a7194ffbea31bcc87fbda800551422bff687e2287571806656454a020043211f02d8,0x11aa6adff750ec9f63e6f1b8a2632c4510de500407e16eb19e98131f4356d77e696c25c6cd48e90822241363322b49906944880e00431d1f05f5,0xccf8ec4d1d09b6bcb9f851c0ec3341eeec3aa9a2192456a665a0bc1b568ad42fde727f15df95f99362d92d5c865b7c3043189f088a,0x9aba1c9254a63a0be07b0b1f1bf2f0c2cd167a2ed4000a38d96838e27b6e2b7ae3740c0c9addf07d436ffde1eb42e7fbffe9904298df0991,0xe0df84e136615d6cea6b311fef72cadb4bf7fc60bbbc3fdda09622d49cc91bd2f610fd01bcea32cbc26409f6109929fed0c1d086ebaa042a51f0bb1,0x3ab950eb33192864be5f5e90664d553ee1cac471be6cce95a013889214c00133cca89834237ef8bf657686b4477b5959b9c7a42fd60f40429d5f0fb6,0x2843dd7700dbf00749bc287f47a7378756d270f301ee2bf283ae30edc58d635a1988a08caa9bf29c3bc0de6065d4a654a01290121889d420431d1f14db,0x77fdff21231d80e1f92d79b99690b4d9edbed49e422218ae1bb14b1168b2b8043211018c6]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound513 : YangPairTransfer.MaskBound 513 :=
  YangPairKernel.bound 513 256 c513 (by decide +kernel)

private def c514 := YangPackets.read [0xac8ecbb9642de60b361171aec2257c0a108606a33396fbb249922d08b9d41cd58cebe71d02c381aea07890463a03a98df0004,0x2596228e0b31141a585b2622156045645bf132635fb06d02adf503e80f08b103f1809cdfd0d3c6dffe6cbff267b42625cfba3503a9cdf0130,0x1efaff09d0ee1de3907eff65be812920c7e17fd96076d4620fc4fc68840a4b329be0366e010ad4e519fe2ecf220658964f89053603aa11f03ee,0xeb62434b642dd1c377813ae568cb315a2634c09a289600581688e5692fded1f170e39fb80e17af146b3dbc476559102c46803a9d1f078b,0xa41d9aa467b8616bee6ad29c4fa80a26c0f703fa525a6102f5f428aeeaf6484f7d3440cdc0e1251b0bd910db9d03aa003a1d1f0a39,0xe85a1f37586d85375b0060b135b214a8b6f2904522a841a4ae2bb3406b81c6fe67644a028643ac400831048ba103a9cdf0d3c,0xd6d0d71fbd1dde9b122d30989ff2f559c280b03d1a8db11801ee808544b0e21cf03c58c4e5648cdfc0ff00bc6a68fc40e0ea803a211f0ea3,0x1666444d513ae0fd439859ff47aa990c047384daba0d9b0bd4fdb1247ce616027d58b87157a09d2963a5db1214592d8aec403a211f123d,0x5ba4d41d7784420c442d20ce3089632b11fd850501d9680ea86b969bba63bc7c8bf270f5530004f89c8c8735bba2227bfe9d8c03a9d1f1608,0xd7c7db22b8544d76c151707b49ee6c0f62dd35602fe966fdb11be2c9a3a9be3ee080203a1d15197d]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound514 : YangPairTransfer.MaskBound 514 :=
  YangPairKernel.bound 514 128 c514 (by decide +kernel)

private def c516 := YangPackets.read [0xc51da789726eb166526ad80a4490b836a0b2a1a50b695ecaf88886826fc947ed33f755bbf79fc27ff68bcd72dfe2258497f30b21843209f0004,0x147c5fa84e57c28175411e12bf069dacae27882a7a7d102734715896209f3e2ff524cf9ff5bfe99fdff49037ed842338121c8a30c089c9060429d1f01fb,0x1c10ebe22e4989324a3a89a8fa375268239b05861b664533c8a4b2b194cd327d6ee93559db5f4ed39b2f9c04ee4569ee2d111789046c540431d1f0567,0x55341b9890590ccdd1a697e81f92f4590a8914a8ff44b3a2fd9d5ec45a6ce7fdc526cad7f15306334a08a96d7e6e99cffee4006c4b8042a11f0820,0x1b58cf0917b1871da0db1c35b0fb43b1e7b009536f5aef8b7e87411b2f97fbb382bb4b283ca94b5c078739a1fffd04cbf3a9129cb0429cdf0b97,0x851ff271e063c0d223fe4f35cbba1ed24535152588f189fa5c05038f8eb913e5e41d8c8f95900b0f129e298d694e82ca20429cdf0e05,0x79a402a0ca7e7a48a2f534ee20dd102ab0407166149a211aaa6890a5b020d65bada7cc04a1bb882bb0bc632900be12b2940429d1f0f9c,0x53cc341fd44675006fc8f9bb0292cce650929bf2ec92f8473a2cd1f9078ee88196a4b065a375303b3b8f98fddfb4baae496bcd3c740429d1f11c0,0x16b4d34dd30883ba840cb15fbbaef215e8625a23f02f77fd4701799eaa7370f8c83f96ce246d501828803c6dda46bb7249f17ed80429d1f14e3,0x73f7153330419bf07c5b2c516585fee871b1c522a0742a1738ddcd884c52a2f665c8b53972a3982abb51e08a9828282d13eae6252f220431d1f181f,0x14e3f1798e5c62faa0caa81db2602b1540f8362403a9d0b1a96]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound516 : YangPairTransfer.MaskBound 516 :=
  YangPairKernel.bound 516 256 c516 (by decide +kernel)

private def c520 := YangPackets.read [0x26c7ddd503f2cecb6cd1f914f2100abf328c2223c3a0071d249d6272747c293827de57604955cec9f7160ecca2c9031cb36b651907f603a9d1f000e,0xa51f217beff66f49e73a2f64fffe8ee0a09d57fc0385e919f44cd0d1bebf9ba518adfe253fd965a380926e4ec5131d8ed1c03a1d1f03db,0xb83acd3477c6ec7524532ea1780b389701255c346c881be059a0577a82d23ef6dc215125d7d2f59b56ec3e670d690b8769203a9d1f069c,0xa409e146a87558a56578795d7d926a4a3623422b11dced4ec92f7f1c11c424da7d659d3eb23f6c55774da5638950b3e03a1d1f0946,0x29c9270e8341e5ba2f03dbfa8a1525efb2dcc4c435c6ff464fc3e942f1380468b992bc03dcaf4c825c7efc5bc0b178e825b803a211f0b95,0xf790c0cf921875d111324c14f91822c68a11a0395b54f6b20fe138cd0574832b0ba3808477b2c949e15513d2127802a03a191f0f01,0x3264b846c4469942e004e4c9960b5840611e4544d21afe7820442f1a543dca5b22dce26b7c37b741d5e5478926a69594364ce7403a215f115f,0x7ae060151af93ec56b84a90db3ecbe747d2af9bd811e2fe02496d65178b3b6383659ca24eb9c842e516b9df234b192f9003a211f1528,0x13411709a04d8c458dd2368d3af45dd70c836719162b458b9b058a213b4f4065ac2fe36a1931d10cbe2a7052b0dc05a4222a003a9d1f17fe,0x4b686327423d3038a0fd66f26c563a7831236e03a1d0b1a45]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound520 : YangPairTransfer.MaskBound 520 :=
  YangPairKernel.bound 520 128 c520 (by decide +kernel)

private def c1025 := YangPackets.read [0x36d8e79fab262bdad8cef13c0848e089d4454c1d48ec499f72e90303ad7b6010fb899e2d68181deff31b4dd8a7303a98df0005,0x128a3158ba41ce0b0a36368fc0e8fee6b504bcce95b434fe87e0fffa8003741431b9477c32110f05157ff29737dd83a9c9f0183,0x8b5a360f283e8209818c44b561305383cc4ad9ffb1f9482b5d19fe2a57f9a5d4781ef20ffe9f198b49c75b5b98be0f11f6603aa0df02e4,0x1a8591e766fe406203b3970c82f4c110ee3bbfcae374ff43bd1a147fe865e83db289056b8a62aa3802a0a4224a34a38ed03a9cdf05ec,0x324a4527e8795f792354448ca9c32802388d4955505b410860a95ffecf5b59ec975ce309a7863b12ffd49ffbc2483a9c9f082b,0x1aa9160ac265607a3283d0690df08928f69c790b44f80ef6b711e5a0441e1cc2dbcb0c351f01e8f7f968044b7c4a06a03a1d1f098d,0x3b0f57fff176e9a3f007e2b0fb474c3bdcc6aa59229a8c1072a5fe7378fe6259fad5032a066b932111ba18520730444c89603a1d1f0b9b,0x1ea0a2b322b45c1f275fbf11c910229dd0e2ff7fc9adbc5fc7fff230934a216cc1e0948c45916c4244343492c158bfc61496603a1d1f0ee7,0x3c2d554be4b934a2b5dde5dc832a6fbb32f8fbf4c612ebd4a02738a8a9231ccc66523d12c51a232370b2d46fc5e991c03a1d1f1271,0x1457f41b23f1a40da1dfd23aae0622b45045bf28afa34cf5931ab9fbe21b7fb89f7c2775482e8c23e1992d694ac3ab12191b220840803aa55e1592]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound1025 : YangPairTransfer.MaskBound 1025 :=
  YangPairKernel.bound 1025 128 c1025 (by decide +kernel)

private def c1026 := YangPackets.read [0x84fc64c87cb0f725a17a27060f16014426d54b0276887bc2ad7505794cb8d4d202b34fe9fea9ac166409c3303a18df0005,0x849e57a0060e712aaf4d49f94a5145a0d195cd811bf543eca70fe170a16a3fc79eea7664f565c296631d0ef13322495c7a03a1d1f0112,0x341b000fe73dbb2b8009c04ba2997f71ace9e4370600c632a06ab003e58c7cc66f3bea14410ca980d7a412985c00c8b007003a9d1f03e1,0x1180d8571ded5a8cc06aafddf1343d54507da15020d54c30b04d9119faeee1f21c50f8d9a3140a64b163f61bb38898ef4603a1d1f06c3,0x539606dc75254db735f7351745996cb9aad84850e4ba4e80c99bcd1a95bd1f87b8c9cb990f6575a17bd9182b03a18df092c,0xa4052722670262ff7c1b899c65d2c7e3ed842b2bb844abf452ddbcecff108fafa31230d5758f4628205c6d4a2a6b763203a1d1f0a83,0x3172fb9ace9598133e72a171eb0b0a458310d1c8d02dd0d0a93479efecee5eda3bda9c92b482fc56029b4b4b003a20df0ce3,0xb51fe96f165f791abedde0e5a7cb8bf63e7dcad2e7ff0672a00eae48ef75320b0f0f298ec7352995021f33f824e8a6c1e31203a211f0ef5,0x12019db3c6f8cdf6f349bdf56984b36a1ecfef6591d8f52c1eb20cad8c9f97114a31e42a2b02fbb7337da8269ab9bf80f203a1d1f12af,0x1862e5beeefa288f8e56024c46db5a52ce1e2c0b2dcdb049d537eb4b75d9817c046e08d258db2960c3125fba8426ddc164a2803a991f16a8,0x1293845b8934a32fc249850f000d2195b760709f8a98bfafa5dec00dde425710203a1d141950]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound1026 : YangPairTransfer.MaskBound 1026 :=
  YangPairKernel.bound 1026 128 c1026 (by decide +kernel)

private def c1028 := YangPackets.read [0x110f0694d1bee57014170195b8b8e412fdd80adce82eb05fb24d90bcfbae1394dff937f93671358d2b7e026c8fe943f003a9cdf0006,0x559a987e69e925e73a162a7f0ba9a10c3620a148bd00f78be009398915417fb002852e981a2cfddacc227450042c26482a03aa0df01ea,0x442c0851b08dd0b3f3f8023580ac766f3136038184eae87b064861b9b88b9d9ef4ec8db70020e16697d4821c8e86e399138bde36834003aa15f0405,0xcd08cd2f05018ac648014b518c0d5050059748bc19276595fb5b7747ba2e9fe52ffd7f5f52d98096d1c5a65e83df37557fc00603a211f08d9,0x2d903c2e9d5f8820e0d52040c19c19b38958ed6ebcea814b84994ec2069ff764c04d7faf3f0776ac99ffb3e2794e31f03a1cdf0c5c,0x41448a63e06524955951d171c7a842b0927d432062bcd0073a0d5dbf760aaac43e4d551a8bb919d6530a5da643fd9d70f0803aa11f0e94,0x2c9e5688b5323f184ac18184ae802973aef220796e6671f17910bf9cdb67fd3b6ad78536e6114b66c50762660e03a1cdf1199,0x14a117d3dc84515c901367ea132798addcca7aa96a9101980d1baadbd6c0174d173d0a4c12c07906f84825bc1a31aae291d9f29c03a215f1377,0x6d2f9ddde9a0aae624c820d831224c228f791331cdba91a55f098924a50e02fe9586441b82a49bdf05edc3eb3c903a278c03a9d1f17f8,0x67918ac022ae9922adb217d5ac1debf9f261e9ffc9e0e9720c6b3d2ab2703a1cd31a27]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound1028 : YangPairTransfer.MaskBound 1028 :=
  YangPairKernel.bound 1028 128 c1028 (by decide +kernel)

private def c2049 := YangPackets.read [0x5050930158820300a0d6eb421d07f90be0017cd4ecff5763b83dec761818989f0002,0x1b7b850c3013442040306096eb86df65a1ef8d003f32494c1b30f03101818df010d,0xf03b1b9ccf2b8e139cfe75fde95d47f7401d427191350093a1c0f2d45084fd72146018211f0236,0x2f90f792ff5be2d82df2903b90679fe7357b3a3c1d0e0124343557020ec75fe04524018a0df0578,0x56fd59682888bd0da7fab7f707bde2407403b3c9a3df68cdfec2c1c2c6960e1f60181cdf0890,0x6095284117a4a1b003ae688d73648e802248220084c9420e8a8af77ef2760181d1f0adc,0x15188f2c35a7e5b8933cad70db9fb59e24642008ce20e6992603abf790899c1ece7c0c4010215f0d32,0x3ff532c9852519aa991a8a2487824c477500262704d939a796b01366a0312bca3ee7e4018215f1274,0x547b96776786b0d8e6412a4884251fc34583f9eb4018a54f1750]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound2049 : YangPairTransfer.MaskBound 2049 :=
  YangPairKernel.bound 2049 8 c2049 (by decide +kernel)

private def c2050 := YangPackets.read [0x25c8a7002b45228de08a63918a82d190ffef3fde7c4ccc0ca024e317054aa3198c2cf491666667e27a227bbe64068f6043149f0005,0xf7aa04d196b56fc3061d1af94f6372dff7bf4dfcac613a0a1fec5dfe418ff7b0302b5102a3fffc6e21ff678b070689ba574f4c92842a09f00ee,0x116de82f2eca63d686e4ef47202c7fe757ffc43dc6729e9c6f260be2badd90c36d26e8d420c80c3afeb32103d39f77ed2a97c260429cdf039b,0x1426fde45a4df432a8f75c1066c5b5422940264ad84149f40663453124986dbbada58920a9ec2031857477a227974690d514fba7455caa0431d1f0566,0xe0dc0556df0ddd379265d50eb81d0828a493ebb05d76afa9fcd0e887408ffa4c0fc65e0c04e494fa6bf1fff2b65f40c0728269cc042a11f0871,0x1120edcf08a266808ca0431b706da04a04b061b9ca68ca3b56c96723a934b8e5f32f99547df8c8cecb9974016118bbfb7a3a03a9d1f0b54,0xa6c3ce04495d33fd0eff40e91d7f7a1c5d96f5957a2018ed02979f0b754b84301b295359725b919634ce4d8a7d6f92c3fe63c3042a0df0d82,0x1dad4c293eb7a04ffe739fe52feeaec4f991fa3a95c65de0620e52690e2f48fbb3a12e919871fa4cb91e3c118733ff8ad76a78429c9f0ff9,0xc633fa80f21b97ab9937b50a7ea8b93e15a047113d0c4b6edb0c01d41b3560b4d27e4e8325af39959748bfdc9fd397d1a90ea5fb35c752c042a11f11f5,0xddeff60f13a88174d050e7ced67a04dcab403b264b686762adfdc549f4202419970c249e8a24b90e0e70073622394dc72514d2cb207d00431d1f15ce,0x213191b7f890a1db143d3ed45abee161067d9753fb1dc4fc44cc043214d1917]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound2050 : YangPairTransfer.MaskBound 2050 :=
  YangPairKernel.bound 2050 256 c2050 (by decide +kernel)

private def c4097 := YangPackets.read [0x37a81d1d302e0ef52832c4bd01ba6ab14a758ec172ec0066d9eb4fa09129bc0f560f7702118df0006,0x60c98043e21d7bde2078821c4207a0858989d89a128c09942ff179390c04d7e646738302118df0147,0xa0e2966e7a0574cf252535aef96ff7e6e27ece44ffec7fefd8c7e17d883a89750918218a020a0df0306,0x7cea5b6b7ff291e91fe34b7cf77080efff618b86a4b25c831050502070a33f903a7dd8020a0df0581,0x308277ee80338d45fc454d27b92c30501036c51a817a3fc480683fb6ea5411b84352030211cdf08a4,0x19a05b72a4c5d32530dd4e18f566fb62097e86739ee235ea90396af1497c16321e01898df0a56,0x1661aaf4e6754c3543cc2518b70c2e862153b85c8161093b1fde76a10a34742dc8c26ad5b37cf8018a15f0c47,0x2c46ab2ff72728b14167d534b292c503a5e4199b323ad92927a98c2a4f036bf67a1f79e9b18018a11f1148,0xc242d9e35f85cbbf5c3bf8a1d1f8e552901d1b89b8957521d398815741475701ae73549619992028a080021215f14d2,0x2d2bfc10a4011a6f]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound4097 : YangPairTransfer.MaskBound 4097 :=
  YangPairKernel.bound 4097 16 c4097 (by decide +kernel)

private def c11 := YangPackets.read [0x310f58cc25caa56f9b019b312678889940920384b017f850e429f021105f0004,0x67e219664f3034ba2ea3b8c0f721d818ce87f50c4fb7df37b6020905f0071,0x49dd6048648298acd1f66328ff1aaa910dd1056bcc2666d0960d421145f00da,0x178d4dda1efe16529b711c727387a377854c0d2b8f8704fc149842daf39ce844cd302094df0157,0x549d5cb4784a1769750ef59a058cf8ab43300229a2dcf0ed33070f9e5a697874002098df02c5,0x24f8b47d02465a35ab5f400ff73d3b518a5c546340edeb7ff8b9f53f9021e09c8ada1fb4020a0df041f,0x6228d937295cfe121f6968002472b9051755018231171c050ea364d0d7b1362288708020991f06f2,0x5f54500840eaf161062c1c3962f971139e0f01130fb0c43c8e662c53820949f0926,0x6bd531c7a230bf61d4acbb37167b9b4a0765f38d30208c1f09c3,0x687944099c6754441509854464a945e419b05f897c210c1f09fe,0x273185b52c082443db03aefbaecaf50b8646c42208c1f0a3d,0x1dda60b0a518ffad557c59504257c264101a237290d0d1c21101f0a71,0x17c69a2b51f41f7f74e5167af10d959544f0baef5366208c1f0ab4,0xe8d9b8967ce1220a9bac5b5342ccc0328c0f2584182d2f80e0b43354821149f0af2,0x9030ef12d9c8d215f636e4894630fa2aaac6bedb27922823a4c05820949f0b8e,0x17a6aca4dd2d245d3c34b64625e62bb353335476180280864250695696e01894df0c49,0xb1cd58439091d209d5293d6bcd45080c34482b9fcf4fe702ceeace26946230e0189cdf0d7f,0x68d78a36577ed1ad1116a125a1c631755d43802f0413ac23d4a1e90e601898df0f6c,0x1915194219e7c30c11ea540b5ffcafcf4b9992552f3cddf7f9459321863576efa8c41268146020a11f1099,0xb829a784585815691b4ef675164926051b321a2cc53dcb20e63042ac399c4eac018991e1483]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound11 : YangTripleTransfer.Bounded 11 :=
  YangTripleTransfer.of_cert (a:=11) (d:=32) (src:=c11) (by decide +kernel)

private def c13 := YangPackets.read [0x10d8c8e13d30e3bb38731ce2341d5a82bec7da9afb2c73472efd8beff0a55d818949f0004,0x42ec06904b278e54c39511072344034395039c56110ce1ac4abb4a8b4021149f0113,0x7ff8bfd4bdd9c61f0e28bc590851c26530a8e145aaa175a3c210c1f01a9,0x10e57d2f5a39af3d1262d59dd65838418885f294dc5f023009d1062c1820949f01f9,0x5f14d25ca41f7354f3df48d35aca0d5e9a2a7c38483bcb9992ce345c92e4f975c500763a60189d1f0297,0x2e5961e72b151d947388f4cd9f262e7a5e58247c8ca3d1407da446053835c404cc94000209d1f05dd,0x5416555421b4353ca91ed0045694db34cecd27c3e7da96e9ec035422df2cdfbeb902098df088a,0x5c9f58255659c7dc8018f63a8bae9f54e808aef5c8f1b60e5c50640020949f09ef,0x1d9d3b7a9e0f87518123eac953e7470fe58417a61038dfa10e820945f0aa9,0xb4304cafb6a431573f557b6d2bb890d62caa4208c1f0b1f,0x5d3e12474b41376ea8a2ecdf8e03598d986858620881f0b55,0x6d02d53155200f39922be51121610742c2e249142210c1f0b86,0xb4d3173b78a6cb24b0ebed8c6dc24e3a009bb6db7020881f0bb7,0x92f310ea127031fe5ac2642971cf1c491a482e15a683a21101f0bef,0x48fe27fe43fcfffb4ffa92ef662e6b29ba9bd2b6132c54d78c0ea20981f0c31,0xa45e7d0aa5637585c72b816bf8d9bdcddfa160e32d0fd12b250b7dce795cc37010209cdf0d18,0xc9c17b3cf5c5c030bd389c14cc1f23e4544752393e5fda272b509a02abeb5102098df0f1b,0xa3a7bcd5380d826476335913a1c1561272e246092b7c63c99fec4ce4bbd8189c9f1062,0x354eef133a9d367e167db8366d5ae4ddba9582ea4cd991e4135b4f72580d12b02098df1178,0x16452da8bd053228444a3f8642d8ad5a4147994aa2cd44ef78709e588480045040209d5b1328]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound13 : YangTripleTransfer.Bounded 13 :=
  YangTripleTransfer.of_cert (a:=13) (d:=32) (src:=c13) (by decide +kernel)

private def c22 := YangPackets.read [0x28c0964edfe1f9c4d599e48147d5cccf17136d55d891b25706a0c4262fbc820989f0001,0x77eca87233d358b7cb5b4257d0c7bf18c34d107938bb4a489929625aafce2a1021149f00ef,0x34356ac1d6191ab34fcb6089e61037630d59308b68081c81fe5668c1226e00632b8860211cdf01e5,0x4e66d7e9a62ecc8fdc788626703030310fccc5c4f716b174b031ae5be08d76ba92a28002118df037a,0x6d228272407c89a0215d1856c8276cd8480fc46559d55d3c6d9affec0727e71a5959028020a11f0533,0x2f2233c5e57072a7f37851cffa1d435403c8b0dc791c4a102bfabcf23fe91c377c55bfb91020a0df089c,0x152d0076bf1526b43dfd9ca399e908842be55a0661a40ca86d3640cfcc396bc302098df0b20,0x208387d027cad0101d925bc4b959f0652eb868622c78ea78d867357820949f0c70,0x212230a53649269c3f0a0ee1a4a50727b284d41d4787e1f5ac021105f0d18,0x11a6da5724ccb084bac4c66b032a5982c4592e546221081f0d7d,0xe24dad9150697b34e358c78dcbe93dc88f6474d5ee20881f0dad,0x5a5084c627511515120d43b4aa4a6d0881723cc21081f0de5,0xd93312aaaf8870684831988ae0b649485012a86f2210c1f0e13,0x8c840162816f83247ba4e6a43a16d4253996506c29081f0e44,0x87ec0da2d858c7c5051188a1b6bc6b0be9478208c1f0e6f,0x1cd868657338df43fe5be8617a940c02d81f038094094170428180001402f81230209cdf0e9d,0x467031ff85c0ef8f7e20da2f6413ee669ac84d3ac442e3e0d7ad1eb0bd009b0189cdf0fe5,0x9e274341da9f4d4fbccc2d60a89ae4a065452211c911a686e9f3be498d040ec0efde0209d1f11af,0x266b66aa286c53a27262997058489658370e88d0bf28fce9df96eab80189d18148e]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound22 : YangTripleTransfer.Bounded 22 :=
  YangTripleTransfer.of_cert (a:=22) (d:=32) (src:=c22) (by decide +kernel)

private def c26 := YangPackets.read [0xb3f4cdf2d5efc2cddf4a9f8b35e136072e421028a0f4e3a71bf020905f0002,0x4a4f724b03fa854309c4838a6a4cd824839b14845a02081993b8c2478a09638a18610211cdf008d,0x2690d0a56579fe48b03d058e33c1d8f51317eb38984d4434f5ae33b1868e2f661d02098df0209,0xde2e886133b9974ec82802dc04b7b84e3208f74c9bba244a200b38ba166aa3c9402114df0380,0xb630eb8bb907794e993399d6d1cdc2ffb95a0154f5cfc51144246dc0c9a1b0b14a1204020a11f04c8,0x1c3620852825a7030e7135f90fc229e71e4bf2aea624780e91d1b9d9c180f29f1101898df07ec,0x5af590ea78f1703c0b1d5c0dae7adcca3accec7a9c1f9058e074d4c15d8820949f09e6,0x16732056333e4abc1e14a8daf0b0100540db401440806d32760c881868fd8158902118df0a9f,0x1b820c1fc27ea2216afec9617d1bf5ae022f5d947b3462b1fff51fef3cee773820989f0bc6,0x899126d7cb06dd0fa50729984d3cf7b8c9efe672c57f79f5c94edec20905f0cdc,0x3c4a810f130adcc3e89c4b95daf84cbc585f0996ce34b6078a0003f1820949f0d6b,0xb1f0199767805205759697939012a893ce7920c9a3af9a2ac38209018949f0e19,0x868ec4807e8d2e80eaf58cd70440b01021930d4abb8745297b837820949f0edd,0x3564fc3c28e30d6dbb3759d2ec8b6c9efd67d5ff7bf53fce5620941f0f8b,0xbb50b365e370fa537cd8f495a1f42a9b437b9fbdf156208c1f0ffa,0x24d0b2dbd47449e698ab9f09b91b3b40aaaa514208c1f103b,0x7dd58736a2e15675514b850af4e1792861ce3f5e20881f1070,0x93f7f303ffdc7fb5ffbc9fce3fcf71e54f4c052e9cbe1c044c75210f2e384420985f10a5,0x3387cc111532bdc1d42df58902cc8cfac6eba6bfd59783ca123f945fe73cdc997f3818a09f11f9,0xc8fbe0fa024f02c09909880bc0de4cf33c969f5fcfe31ef8ba502acba25236e913d02098df1428,0x6499be496d1d91445d03c2b1eac018190c15fa]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound26 : YangTripleTransfer.Bounded 26 :=
  YangTripleTransfer.of_cert (a:=26) (d:=32) (src:=c26) (by decide +kernel)

private def c44 := YangPackets.read [0x1056717b81496aa2b62e5728677bc94049f98e4ca42f472205e14598a6a174312b02118df0001,0x1a8e2df1f70cb9a0014272b900ebaf107c0eee3f10642d22b29e185cbaa1902098df014d,0x2f9d6908b700709b937adc705e4cb73a834965c9102048ffbf94cfa7b1abf80c45c02098df0277,0x6055fff30820c8aff3bac973f9eaae050eaf3cc4efa54654177082b6183e2029d25cb550502120df0426,0xc8a1fc0db799d4ab1fe67e60a8aa390592f396a826441085d18c8094403a5262048c0211cdf06c9,0x58a53a4996ad2404c904d80621546315a249a297715c02ec3cad9f2ae90bbce2ea5800189d1f08a8,0x221fbaade15cce830798a49bc9c0be4ec0f2e36a2527b967d7420905f0af5,0x186909ca9c95e787a80809680878b0b1bda80d1122332805a5154e056e7a821149f0b68,0xcacf254ba581c08119fec7cd4a9b7ce79fa45b15dac123c0c281815f08123a58b020a0df0c27,0x60cb22cad8b159254e2f25afc8b32e946833e6830a6db95f0cea7a1dd02b26712e8c020991f0dbe,0x2e08b07007a85060544007e0e8fe4b83e89307e68e3ff72891cc4359dfd0020989f1022,0x36304c4f1ac8ced02a15ce9354f9ae6b96ad22ab2821081f10eb,0x66185c83d5ce408501ca55c3af5cad8e821702554c6210c1f1122,0x9469a25ead633068959128d1910855b1cbcf63953498290c1f115c,0x122c83d4aa0d565a648a6ebb2c429c8da52b741b66b1021081f1192,0x7d3ff9f3df5ffccbfcf3ae98ac6ec28757576cd7105d1c6d4da20941f11cb,0xe3c7131c039deea2f5028b4844c23ae2c3beb54dfb119efc041fee81ee4820989f1237,0x7eff32479697f8850f7a8d5fd8c584fc1c1a1fd9b1bd9b40d4cd3c8158e4820989f133b,0x4aabb3712c5d5d99b915679be498e04560e18341f23f531fefc0181d171489]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound44 : YangTripleTransfer.Bounded 44 :=
  YangTripleTransfer.of_cert (a:=44) (d:=32) (src:=c44) (by decide +kernel)

private def c52 := YangPackets.read [0x2b83a539ac58a70693be1304181a8434fbe5c8a94713a67da85a7aa3d5ca10618b3dcd8b203102998df0001,0x5c231de59ae06b9cfd9bf4051d3a8bcfbd03ad394620f930c066e1b3c35df525829149f018f,0x292c364b567390b00dc601a1eb50c7ec0e3c51dfc8a307018196348ea743b6557854278b02914df0266,0x8461b89b881859f00a8b995c455831119f6d8c6e8e02f8d42da4a60f82f6af48d23274829949f0392,0x875459b9e44352f0c16530f072179cf608a381c6051215ec4f41f13c77f165d829905f047e,0x29deaf78f7b8cf7145318c8c925b6726eac5db28292cd00ebf3801990290c5f0501,0x274f7bae9b05bc0e70d6f40988e965c8b58070168df8c8300dcfe20a67f458f6fe3ad514d090211cdf0568,0x2523c43d6560087aeb5d7d594efa05942455aa80898092205a8d64294690480757300b0412960291d1f07d7,0x207d014b3a54e385aa7244a040d1d159829e0d52252aba6ba0174839558a6f1fca17fee72480e0299cdf0a1f,0xb0e14f050815c1a78cb45f84d7ec781da6b2159c0073f08aa0c4884abf4a7ee6d2a971dd02918df0c28,0x50d532199a686203082b8a0741e1c180783e5d2b52fd243bb671d70c569029905f0d88,0x1354ed99d8220b73f63f0148e2af696a4f53105a9877851695248daea134829905f0df1,0x99dfe829ae26af2035162840ec2362390a32c4b420fe9a7870345289773b429905f0e58,0x9d7580f95950cf3ee774cd9166f16fdc54968b6f88219806818fde718af0d75acba031c78e0fd02918df0ec9,0x754245715193f99c3506c7fa65340ea713da998b91caa28f5148913017c7dfea4029945f10a9,0x521ce5c3288e7a176c5f0e46a8bf7fac4893469c8f1c38a8e004d43ee9029105f1154,0x219b1cec989a30bae6bf6fb8fcfa12673e43f592a2dd6233d8ae80108e00f7a58c2029149f11ba,0x37a1db9d23f33f261ee14fba23c772799578cc4293cb150eaef7573a38a947a514829149f1294,0x27efc96be8b0895399fea575fc7906ed306b2709ddb821c171c1d9309a61b8169412a0603f02918df1349,0x13f5ab7869e1e793d6bdc1aaf165c94844913f13c2920a209b01f6a8e98f3e7f2c1ff54f31a1cf02920df1526,0x61004001753]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound52 : YangTripleTransfer.Bounded 52 :=
  YangTripleTransfer.of_cert (a:=52) (d:=64) (src:=c52) (by decide +kernel)

private def c88 := YangPackets.read [0x168b4db2fb3edbed22381cad94a43739eb1a7d54b343580dbcf6a16474a0c36df04f02098df000d,0x10b18df3e1cc68c1d2b3981330712855c1dddac558bfddfbb07d56c3f7df3820989f01af,0x52a5903a0a95200f67029bcec77cb7dbeeb42c0e7bb5c4c3cccc7dafc4f0584db600502098df02da,0x17d9201c3f38ad2c03e17e1c0e031c0da0a2eddcbd89ed1b2f304b923d40d3079a602098df0491,0x10212e6ad205c71360523820461e6538b9ac3c1e01906d626416762cdf25795ed1402114df05fc,0x70403561127a4e3ba2b2a0aefc4e21c51be21f0f4744d5d04fab1dea06e1db203a815860189d1f0740,0xe0e3e12972c279be792fad8dbe803fae42fd0df4706db2cc985f8cda5967eb2ac0602098df09d2,0x2f25401586035fb79fe6c6bf8cfa3b63672df4bc4ee570e451cfb148c3adf7d043ad02098df0b49,0x179f94197adb1c82c0655242d6f2c60477b39eccaa516a48304862118818f56a81802118df0d23,0x21dc34f0e9b620fd885931d08ee0482b7600a362851c1473061acff018989f0e98,0x5ad8d1427b55f1e47d0480c9e40c021de9e506373aac40c5edad0020949f0f6c,0x3ca83cce7bc4e8b87189ddfc6eba900c391a33215202e1f1e22a3ad820909f1003,0x1640647573f6c3985e9c8db8dd12654e52e42c2495ffe2979034b5a534474eab2902098df109c,0x2d676bae5e52251f8a3bed557dd3b3a76b3b29d42a02a0160290c70fe879c46c02098df121e,0x2c6c45447272393350b99c58f36247e3b14b83e9d4f641170eaa3aad0820909f13cf,0x589cd892fb01453fb359d83e3bf5dea904121285719966a4695f71ba820949f1470,0x2efa4f9284bf566189d996a115f4048129000e84a88a78f6d4e3820949f1526,0x52d7c8ec04a4512a12430587711e18150768f3062260615587b481c8a9821149f15cb,0x23f0a1d593b21feacf2aa52c69487c24fdf13883c656cc8c7c028905f1670,0x87fbf0f607c8f15a1ec507e7963b99d0c820945316e3]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound88 : YangTripleTransfer.Bounded 88 :=
  YangTripleTransfer.of_cert (a:=88) (d:=32) (src:=c88) (by decide +kernel)

private def c104 := YangPackets.read [0x24bc426132f11c695635f0257bb25b95305ec7c700bb325023396a87ef604188bc7438ea302118df000d,0x1ce6480c30798561b08c723c08483d5016f9fc6703a2d0f216bd417b3a03f55b9a5ebd8d602118df01f7,0x11a0a7478f1a61600de5f06979e072cd367b2556b03c507c32a398bada0380002098df03f2,0x2f6c20a134464b28486d44a8016b470589e409b4637a891fb5bc035684cd90bc02118df0543,0x284575c2ee99bf56240d6dc4335df9842cdf20b67f8efaf32228c36c21145f067f,0x29999b61f9233e3ba9f9e3f98fb261f4e1b8168da8af220901f0710,0xa0846021bac67f24336636bcc3c1c59898bcce4b992db1368c07140b05053192d449457e020a11f075a,0x1e0437b1a9602b76261ef37bd84e2f13d8e31d483917e3d50b0a7ceed1cdd6238302098df09d3,0x5fb033f5da308f9e2c7647c601ecd0ec82906e5689f3132c8652d25900b867440f02098df0b3f,0xaee0b400910a8b0a71c4a81249d6cac46286764d0b3c7730c98b566ff4e065c929cff6020a11f0cf3,0x58aa0727b7790c5fc157e7eab03338f11df73211d9670569ce181ce0c4f5c820989f0fd9,0x445e025839b49c04938a378c5f7dbfa86c3fae8c0c0a13a8f0ea2266c429145f10da,0xaace9c8482ac0ac4882ce7049b04ea4e1e419642310393a5780c210c5f1159,0xd20984340c73debbe551f90ec624ce6757591f519291bc1f56c9d0593156ba5021149f11bf,0x29c2d6344415ce40df16e9e274822a31e047da716f6a73e690c7eb6bff820949f129b,0xbc048153bc5d1e90ac7c97ceced19b783fe8180d8a91fc508891e6cf9a6728aa9030209cdf1374,0xfd9cba95a37877bd9cf29c0e9756cc3318a154e30e39723be820905f150b,0x151fe13798cc5d4151d3d607a358c0750205b6719350a4c9e0b7ef01a020989f1573,0x1dbf32f336d37707b722da193a3da08023d01898d01654]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound104 : YangTripleTransfer.Bounded 104 :=
  YangTripleTransfer.of_cert (a:=104) (d:=32) (src:=c104) (by decide +kernel)

private def c176 := YangPackets.read [0x13ba0b86581bcbd17c6900e1d4fa9216bc61b794e2cb0cc8d44bc48c8f064305409fb45e102918df000a,0x100a38031c7904b18c0a436122f809e8eb0741301c2019ab130e55d2cc1c489c0f2a18e94603194df01a8,0xcb10496883f6942e95a0b27b82c02d726352241487ddf93498c8ddee9db0607b171034bd802998df02c9,0x30de324cbcd64720af0e80fb51825702436514a4372ddbe077286b40f753ab6540831949f0410,0x401b439e34fc84360291a03434e2e2f8778cb8935468e52ad0e7d043a4c42b031905f04ab,0x364ea32ad3f12fae0ff1968fcc001dc6c23fbf2620449e403721c9407e85272407d05364b20030291cdf051c,0x16094a3f19df2612a0d18d459250b022b3632e7f94043aff501f67f881d53ab3e1103f4884fe831989f06a1,0x6c93ff3dd1cc3eefa7d584f1cde831c58a0976654ea92880cff8f10ae663cb9f829145f07d6,0x45eb607b5ff9661ff00807a517fb557f8effacbd0ccfbf8177f6d1d8718360a7a72a8f355440d39ac29a05f0864,0x30c44a3648462e32219579f9d6353887d6ea8bb5e389982a81111033dc2111a519fa915bafdc8963680299d1f0b56,0x1f689b2b6c5fa05959e490f4be1f54f8981ea9ad24f505b45a88bf969648328c4d2509c203118df0dce,0x3734396f504f501aa2f5fb2ac46f0171da3fd8c0538f5e89cf9b9557147fec17cab0a94683b50f0291cdf0f2d,0x752c894c458f5a50715b02222464849c31bc354a786b03906f5044a0672c933ef9189a97791202998df1121,0x4cb6119597f036dec191c7a9f01f4dcbc5e5574d69b3cc9020900505b8b3bc843d0c6cd102914df1284,0xd87f465cfc66905c444ad3fe9f8218f0da39473e8d9fe897b877baa09f1114029145f1398,0x52665d6c05cd673eefb5c20980988defaefffece7d0afe88eb62e37dbe38339c29105f143d,0x4840cca1b4365a9bf7c1580f9fa31f5c871d7137c5f8e1043708b793928d4db2834595646e02918df14c7,0x6dd1c5d7cdc78660d8614e75f7324bbf8f2b83c02df8ef097b1769b9b6fd46c29105f162b,0xb7e0f94d58473a1a4881a570f0b6119cb40d00a091ac314d829949616b1]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound176 : YangTripleTransfer.Bounded 176 :=
  YangTripleTransfer.of_cert (a:=176) (d:=64) (src:=c176) (by decide +kernel)

private def c208 := YangPackets.read [0x53fe6450e7a1e42a73631637385a148c0990ecc540e003445382acc58eaa0189cdf0004,0x1208a515bcfb2d95261630e6a85084042438585fed26504504c71330527e0189cdf0182,0x660021bf61ed017a84c97027607c98a8975e6df489cac0f068c391b477c036fc7f00181d1f02cb,0x31239055471398d4df6df43206dec9a4d7d047bd239dc9660c10d9792e6e5ac901898df059b,0x29f235e65f95214f78c7079a043292214db47c455244422018818949f07a3,0x1f0655c2d37d7dc7b6ecafcafa31dfdf0019b8b76124d602050504114900ccd432018211f0863,0x1109619134076e6442ae377b75e1b91204e1ba426414dba144063d72bfdc4c1c010211f0b9e,0x1e6defb87284a250c5c7029a0a8bf643ed4040d644e5b99c415e262d86209a4320181d1f0e49,0x39d843bdd2f880cdf0ad0e8686524249c115ad6c344c54929cd41a310c00101d1f1124,0xe2764a6fb0ee01dc1f1d84f566f01eade8ed26405aa8fd1eca7018149f139f,0x5767ba794337aa87a94b11d69a78057b1d4368715334c39018149f14a4,0x861fc844ace66f063dc76612f7e270057418ac29b3c540818149f155e,0x19d0cb59ce62f5494a3da283b9a11fce20081f1612,0x56c1c9a9aac8a02ec7873b4ba48a618081f1644,0x83aabd1f2e536601a059e9a9721148062914208c1f1675,0x20b0c928980105af6c8469f58018081f16ac,0x264d4288a27cd5a0a4e85884a467284792188c1f16d5,0x38284518fcafa0b0180811170f]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound208 : YangTripleTransfer.Bounded 208 :=
  YangTripleTransfer.of_cert (a:=208) (d:=16) (src:=c208) (by decide +kernel)

private def c19 := YangPackets.read [0x4226a243465c2b803f87cde79e5f0aa85220820cf1cc588f81dc29f029105f0004,0x2c937187bccb8d8379bb418708e7c84719165befa30733895820905f008f,0x1672928f41c98c7e388bc49fd70c10aa65a83923233b0a1352d32920e0157021189f00f6,0x196a1717c8da833dc56e870c86cd4486b561455d1c8bf40a56c6234428ffbbe029189f01d2,0xd57b0c9f840e0f428a07425f5a98c5318d3846155c730d44950421105f02b5,0x26968d66032a65c31615975e9917abca6194e7a96831a4605da5912296462ce3016069060c0211d1f0313,0xbbd1f1734b398708fa965a271854f93b84d9f14b51a7176449a3c26bcaddb75ba02098df053c,0x1f56b77a1ad75980c6896262da5a9f4fcd1976b88cfdd342e697fe8411723250000209cdf07a8,0x100468d83c7385d6899e6203d00b8c9a1b0752f3af5b39c21bdb9018949f097b,0xe1f7404bcec1c62517a9ecbd80b0748132e49d27b61fc27c6ba272e8189c991e8cb02898df0a3f,0x314a167e7a0971be4ac67eac3a2a5fcd9917d95c9ffeafc147fe0bff11dfc6211c1f0bc6,0x861078e3599ca09d1432ab42c02d4c4261025423221081f0c9f,0x1575867bc59b360f4c6aced6a3dead36bee0f02cb13820881f0cd0,0x880df6ecb807d39dcd34b8ff4569eea08ec932cd277a20901f0d0c,0x8e9f29feae1f5305f18fea97fd78b452a0e9b6d90ce46a4c041341c371021185f0d51,0x5f572d16f77a21da080e69c726d4d7330e28260123fb9db12c25b1f9c3fc820989f0e03,0xb63271dae7798ba5f30512d185074cd8d307ddda7c7565c2dc688db7d07e8fae02098df0efa,0x2cf69d009622781beb9a54aa9d90fe77307c1b352a5e5530e289dc4949f2fe6172812641e23880c84028a15f1084,0x7efe616fc7437acbb157ea0181cca1620]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound19 : YangTripleTransfer.Bounded 19 :=
  YangTripleTransfer.of_cert (a:=19) (d:=32) (src:=c19) (by decide +kernel)

private def c25 := YangPackets.read [0x3b21745291c662870c64d90ddfac0f3f710cfb5f16f7c38104e4fce54e297f10b02098df0004,0xd221113d88a0c3a85251e031b3d95446773ae9dff5c7e1c9f02b7c9ebd2751e00821189f0161,0x30d7a3732995169961ac82d84e28a86f254e9471f190b36821105f0287,0x4906ae1d7f822dcf5cf078d2fe178ddff1a7fd08391e211083215b334a6507d6b428820211c9f02ec,0x145ef8fa67dfe3e2dc72589c56ae640b10840b4679dedefea942224089d88a0c1d8049c0209d1f04c8,0x3aa28a240bba44b3423833908090e504792419f22a252a58aebd475db21669666de8fee0209d1f0734,0x143395230f8ea88ca1e6e6b44e2d5be8aa7ae4444723a846c6e58cf9020949f09b7,0x2d85b41f1aacb9b4e8d4e9f53e05a06e0b8bdb0791c765312c98bc2020909f0a70,0x737567955f96a639d3ce939af962758d9d333757d8679ccbff2b29fbc20945f0b33,0x36d7cebe5c9bb3947b5c5e40b6aea887b879a33cd178f8545661f3fa48ee2de820949f0bd8,0xb1fb85feebe54ff3c1144087eaa7d30418d5cc15b3a90c4477f9d11ed1c81f2708209c9f0ceb,0x213a16b212d88d302100646ab2e41052b5aa5bf89afe9cb7f8cbfe2211c1f0e18,0x1e2c76b0eebac6e424aa9146113d27b1add5efe0620881f0ef2,0x68949c576754d8a4cac7a445845574f630f3b420881f0f25,0x30a9b6f4cdcf0cf48c9d889b9801b75434916420881f0f57,0x2ba66d6409081f0aca367305f2338ad540210a21a210c1f0f8d,0xb0860e27ed5f73c2140a547a1be6f0c59b1f9bdf48f8084a67cc16048c0cae148f02098df0fc1,0x17c6a22562b615570817f1d1480c0fe6757e494f92da03b3207830a7bd353eb337fb020a0df1184,0x172fdadb1fc0f75cf1c4fa161cd888c611a67f5707cb1b488a70241b42c543c0d6d10209cdf1403,0x2f59d1fa1a51b63e4a8300e0189d0915fd]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound25 : YangTripleTransfer.Bounded 25 :=
  YangTripleTransfer.of_cert (a:=25) (d:=32) (src:=c25) (by decide +kernel)

private def c38 := YangPackets.read [0xc8c30c3a825e5d62c93f53f3ccaf2cce6d9f951437fa5257e008cabd04468ca4323805289f83b2832149f0001,0x5c4de780ef0f2b5e105d5ee7a4fd675cf0077e5a1e22325679573e3bc6a30a4ed64e57d9ad59831949f00fb,0x84e66140dd063097ca0061e0842c84647fffe4e6be0c16435c2df766cf110245d37ad46d7ed4dbd961c03218df01e8,0x8058e46fe4e12649b9680228c77501b4be850f209b460e4d051476662442fba21b432105f036e,0x36aa1fddbee77f3386473b84d5913fe4d6a1f57398bc15746b8e1e070004626f022126632141f03db,0xde1406cbc22197dc8ccef4d5283fc518161228ed0315a95b0ae73b904d289eb316a03db838802d2a41b74d68040321d1f0445,0x178416b5ff37310e0a9914888a13ed9d13a88ef2412fca6d94017c66cabfbacb69645f16ed2fbc5332903198df06cd,0x1c0bb520977f4a903a3c38608a5b1f2114e3451601a84a60f16c299c9a9ac59344c516c2cffa6fffcc217904503a1cdf08b2,0x122c1fa67bf6696348718c2d01fb69ea7c97bbd882deada530aa56634eb4ccc562e2837425c43e77ee103198df0ad0,0x6c1b64d7b43107e0ed1c4bf9c5607143ec5c38ce934a16d13606826c35f012c45e0da39b3c79bb03198df0c55,0x7af06d094eaf59512c19dadcc2b405a032312037744f048f245cc58c5c8424a58d2432105f0d8a,0x2166eb20d273e061a6c44d18e8410c544a4acc02b403825f1f4e019bc9205347849243a105f0ded,0x56f46c97441060d324edd5c140fc78534e14f0fb791c6db88d37f8e41628918aa8bad432105f0e4d,0x4030cc04174180a82b4e3c3e021d0150f690120dcb656283f88f11615e6fdfd35e72fc38c01eaf63954d8214031991f0ec7,0x6c7279a699bc5aae4310488362df933a719903e526f2c21c0139e645436c498c36b82b3404832149f10e4,0xa279232df0a83b81f01f37a1a3193d391656c9901c881d501804d1d8a07b4ec409197b5743b231412903a18df1195,0x41279e9b0ef8bb7a9ea7ea2d3b38a21f0955da6959939b2cbc37e843328caa4009c6a8883a105f12b9,0xd2fd74da77f48499bb7a76ffa192e4e55a7b30042a05c67b0708191908075291a45847a57e0df8dc172e0319cdf133a,0x3aef7a0f5fc5d72415e8bee0ef36bc3aca875db0c2095ac65b2bbc2b943ab9729ae4924aae08bd20319d1c14d0]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound38 : YangTripleTransfer.Bounded 38 :=
  YangTripleTransfer.of_cert (a:=38) (d:=128) (src:=c38) (by decide +kernel)

private def c50 := YangPackets.read [0x5a4f69481250d4a1313349ddc64b4722c33c4b151c4125c63c496603180bd0b80902114df0009,0x382fae98ec68be35ad068fc9087f100b085fd60c58772f05603d1014aced0d5cbbbb151e0209d1f0129,0x12c0ee384523bb660248f37c11893e37520b0993fe34a0b2819377821145f033d,0x440bc895d4025f8c389337e9d83e362eb2c391c55bc1be6c774210c1f03b1,0x4dc48dd5cbc9668b3f829f5ca79d04313c64bea68c1794d8b108195711421105f0403,0x1490067875bae3b40f7084386d685cd4268fd2e94049707c34777821105f0488,0x358f5b033e491af920bd4837d5afa4e6831bf45b1e3cafa7c8290c1f0501,0x8048605422fb2e0102b2b6e6cb7c9d4e4601816e9758a750322af3fd8f94777a2904018a11f0559,0x3ad2c892f9de017373ba1f3d23e5d2174627fc82f2bebcf10282cc4a41124225649000d233d84029211f0830,0x181868c4808e114b0503280e8c286149d5bf9231aaee61f40f6fc2ce3dd86460209cdf0b20,0xa340a0cd26197a14c470995a6322a9254d239aa16e6459ce52323ec1821109f0cbe,0x20629083e684e39a4161cec86a352b67abc145c06d7862c1a9c5f07820949f0d57,0x5d70e4e07cd3300eb7de6770e8c0ce17d0a1871f13fe6398673ff1f95c20945f0df6,0x88c0882e096f51528385fcdbcfa2d8c8f7d0a1f5eb4c5f03684fccea6070308a60f0209cdf0e90,0x55f6a31ea00eda412bd662714837c315d1aad462ddce6294732cf4b89206f84821149f1014,0x2e3dd7c945c71ad3fbe1d5a3f15ea402b2a3258768607a772d0ca796f28cf94eaca14d02098df112e,0x12cd0b9d0e3c7a493333d69983a79022762c2b3a200854745a400405cc5394d4f43294841ce0211d1f1349,0x3ceba45df18c7b26aa0d36fdde034280972b520209910161b]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound50 : YangTripleTransfer.Bounded 50 :=
  YangTripleTransfer.of_cert (a:=50) (d:=32) (src:=c50) (by decide +kernel)

private def c76 := YangPackets.read [0x5010f0aaa90f14a80e133d845cb6a6e2f28c3492b4c4925b6dc9e38b9eec53013c0142e03d02998df000d,0x383f0aabf478403c7f40875a0909d70e22aa89ce1baa58f76879a4091862551a2f13849b9528c202998df016c,0x41838322c02606a1b04401b03dd8efe370e5232ebca5d2f6a9bb9524b460c32d586625a1964da63e1ccfc0319d1f030c,0x6f061bc7120683afa0878b4f597386598a879c29069f716e9d73350472c84b01487de3e402118df057c,0x45c2264deefd23c65cb1b2ad846085a216c52b2c41c76fe07fbc3a270dc161b54d11bb7a2cd36d06e0291d1f070e,0x9a3850225007262481677343428e042b0026426ec9facf10c0822dcc328b044b30cfd538d502998df09f9,0x49c4ceff8f1240a3af03a4874de668fbf3e7efe6b304bc0d70f2c8c0f6f89c29105f0b40,0x3493e7bd4667c8febadf507d1b1afffd3305b068c9389cf5e0200e7b9d3de25429105f0bb9,0xd0a8adb8ca047362e8435870c92f6bbeb93fd77e29b79a7828339c7f47a16c87f943487800291cdf0c44,0x153b6caee55c7ed715eaaf531ca9bbf9c8325fe8b4ec89002d416552e692c364589ecaa02914df0df7,0x4f4cd064b145ebf3168dcf51ca3c38c4a120a235c073d61a54b7cfabd2f5968fd214ed9afa2a02918df0f53,0x6eaf9ba3ed54fb54a75ed2659ddc833770ebed79dad4518cdf270109bd4d429105f10ec,0x2265eda043c93638cb7d0ca55f14a11855230ef5698d2056f8d974ff858d1067f829945f1163,0xcc43c8fe5d42499b6221aaa983060ca19ce48ec45428c51895ff3798f21d47498c8008299c9f11fd,0xca9baaf55406aa8d7a3d359853599279bad4f71929e521b8f3ec40ff01a17838029109f12ed,0x4375d73da39fe77d74ce3b8b9e7c1b070a2410bf77f68dabaeb5e13b5383ea0792a7c7029149f13a4,0x2555b8c64715e91b347d3e4312b178457bc9d5947fcd80b8aba1ecc4fd11c29145f14d1,0x3792909b9cd5a1857e1987eaf9b59e98c79aec7911d96e2e0941c983cadd429105f1557,0x19c6c25e2922328060fe42174e95d97f0e0cda30af40220239ff260201cb4ed74b1a94b42029989f15cb,0x3b67f1e77708029190416d1]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound76 : YangTripleTransfer.Bounded 76 :=
  YangTripleTransfer.of_cert (a:=76) (d:=64) (src:=c76) (by decide +kernel)

private def c100 := YangPackets.read [0x52bb3101f5a7b0a8759683cdacbeecd885b7a1b1aa769feb6dc65d9195dac2617d702098df000d,0x452ffea04ffe4ec18a7832aa82b954221d059e0dc64493bf2f1c62f84a455483021189f016b,0x98d65aa55b994c94ea2bc559a846c181632409809487c4b44b26d5bf180451ae49e702118df0285,0xbf024422ac62f17fc93089ecf0efa3880613b24736700a2fcfdc06d573dad1e0a10209cdf03f2,0x286800737d3475ab3c8e9f730b5de3e46f1239717af48fe75e2fcbd151acf2c98209c9f056d,0x2ce48881cb886360e89e9d0679cc8735f77efb9aeae55e77f710ff7c20945f06a5,0x16bcff63fca487c152fc8b50dec389b35051dd29ac0604d59c20945f0734,0x44810ae4015c69b07ed3966e08c302092041878519ccd13c9bf3fc0e7e2e0ec8d5afdabc0e60209d1f07de,0x2084dbb8f32800f33323f424e4cfc7275b2180c0fd03471c1007b9808b021254ca020991f0b32,0x519291b525337ab02992d8b8788db43bb4feab0aa72a2b6de848f849024ad4202094df0d8f,0x2232b0b8046c787d803095ec750417f1ff50d7ceadeff1287dfdf90d42f79c6dcfa5b9bfc0209cdf0ec7,0x16ce2f46795b234089517ef3bde247cd96c2745e7266e1225420905f110b,0x2dfba9446d6df322719eb93eedcec38e0bd988d2a07efcbc5f8cc20905f1189,0x1b0a152e41a09a06b10ea099a804325db78b4c6d446e16b723c7ad50605029149f1214,0x2a69a008d7536251ac6b7d5e9deb156e561c29fff71e208c1f12b3,0x2d4efe60aaaac6dac5942b684ebb843ac7844a208c1f12f5,0xa76b4ae34c0a775362adf012c603daca22107e20881f1328,0x1097f9df46ff4f133f894fe24bfcba73e836842e76c5494c9467f824e6164211c1f1359,0x27cd188f07d00ba99017e8008aa0d651fc54868f09c7c9f3ec83d05e3f1820989f14c8,0x1a672377ac80d9e19e1dcb653f44e281e765f394d502098d215e3]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound100 : YangTripleTransfer.Bounded 100 :=
  YangTripleTransfer.of_cert (a:=100) (d:=32) (src:=c100) (by decide +kernel)

private def c152 := YangPackets.read [0x2b5f7fe4f302348c3808716412c0d6e8244316f0163f6105085c4506d673b0d01898df0004,0x1756bf890ac9c369ae11c7868c587be964ccd69155003c0e2936d922db2ee60189cdf01ba,0xad68d3f6468775442b8a8981278bb28f20d14941ec00286be167b0032b737c4160189d1f03a0,0xa214584074910b128ac1112641614802e10444707af9b4402fec240f6f08f6f1b00189d1f0605,0x19d8e1fb1bfbabec0fcf72e47f51e3e4febe4d393143005b84c00febe90d290181cdf082e,0x33bfdebf05d3620896391569c2cb19b781e4dce8346f326075ca020449a80018211f09fd,0x365a3bb521028313700100c3d5d4e5184f581138155a1922d89b6a6028fa0101d1f0c7a,0x4bb7485210cf30d7263eb97ee7ca08418a5c771ac45cde83e818149f0eb3,0x11b3bf52ecbaec86234af27e1084b3839ddb1dd7bc85efba0dd0c818149f0f75,0x4588379eecce852e11b0dee0c83d85e04ce983c80409a0bc4d00901018df106e,0x9e2818c3294d030e0221e18630e984fee93fd9e5dfe8fff06d3b08d818209f11f9,0x5ed59ec8799ce2c9bf46d0c139cc216ef6180c1f13a9,0x10ace548df6aa69d4dbed97618792833818081f13e8,0x2b53ceae9d596ef95d8cc1e6f2ab241494180c1f141b,0x179b90c4d0ee6df57218d9d1eee6e3ac8e4180c1f1456,0x1e9b207cb6eff3bb3ddd3b198d86bda3dbb10a18141f1498,0xc33f7e3b8fb435a88f2f0497c83de37a540a4d2d0fb4205b3018149f1505,0x71d6200795a69204c4091d62c6292834f13da9a047101818da161e]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound152 : YangTripleTransfer.Bounded 152 :=
  YangTripleTransfer.of_cert (a:=152) (d:=16) (src:=c152) (by decide +kernel)

private def c200 := YangPackets.read [0x6d79ce8f5d099c073db583e21d483313fff95b4ca6c3c816b2fd495c16d07b1f962cf02098df0004,0x39f1bf38d9103c7111ef0bfdbdd0dde810785c0c5e9813038e647a95eb23cb46cbe602098df01ba,0x20461a9f6af82f55cd2ff239a91f03c6ba0213dc6050389e76755d0d9c2b2c471fc1f105530211cdf0343,0x107064f409f836a23f858fe9c929e3eb48aeb687353777a4dc43e1b8529d8cd4f02098df0578,0x1b323f95f391365a130f23f29d6c13dcfc41845fc09d8334812c5ed3557af4dd57342273102118df0708,0x5896dc8fe5bf0b396cc6ce396e072c00cd5c2708b328a6ee194cc12e2df7f9d10d2480189cdf091a,0x2244fccc209945c031cf20cf83ea034da4d5a198258b1c3848192b74050446d10c060189d1f0b4e,0x14584159f4120fbd41f0b02b0140aed1a78728e2f9809b0c08f19600e6f4420d200189d1f0d9b,0x7c47262fbe05bb1cea912b8f887c6f99f899268780ad719007ebd601a23903c02098df0fbc,0x5a8d75216baf59e6acef6ba2a0658ab4c20ce37ec6843f68228a22234796a72e711c98020991f1167,0x50ea69045501f0ad357874e980d8e0ef2db0e8e60d5b46e16b3a70818909f1384,0xbe3cbc2a02b8bb05c5665c62e49222d594eb1a6439ea5867b94ec820909f1431,0x2b2938634a4eea377b6e62bd0553a8e9628e25ef020881f14da,0x10a0864286c62475282e5d44861a42f14a8aa5693c21081f1511,0x17a218f7635a530cf1b9496a8600a748ac05eb020881f1540,0xad58ac583427a2a017c5658e75d562acc4506010d0829081f156c,0x16d28ce052904d562330834b885d708ac40992a021081f15a2,0x50dee3ab5d78d0bad86d24b675482b9dc8a62020881f15ce,0x5900b51806e3def2d518dc97fcbe738b4b01383c3828ebf2f0734a04020989f1602,0x424581407c98afcf73820948916ea]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound200 : YangTripleTransfer.Bounded 200 :=
  YangTripleTransfer.of_cert (a:=200) (d:=32) (src:=c200) (by decide +kernel)

private def c304 := YangPackets.read [0x2ce4a62b76e0f81dc27d42b6dfa9c897daf013b8f6cf26b3e4d047febe8fe029424e28492d21520c3286ee45bff80f8b345641390431cdf000a,0x6533409cfe6b0bd4df01ebaf880bca7cca84c5eafbde51b9d0bdeaa7d2391b867a5f0c8fb9c69f191407522fdcd9cbfe042949f01fa,0x1e941604f22c1aafa2dac8ee9e51111dcac4b38be444872e854db02e614b5292d01e07355c7f88c61a115e0ac28ffaa3c043189f0313,0x465b20c2ad0c91c03b111c889d0ba5161a96c0c38a0920f14e816e2e1cfb4ac2f3d3a0146fa6c4ac526b6cb10f2843149f0424,0x58e9632faa0659f42e224ac40edc6c1989f48c912add928540c69bc5188aca2c7434f987a8c95f03550984b105f04cf,0x8f80b00b9981def02070e3e74a4fca2b043a9d64e5e66e0fa7aa07f0baf0048f434f3e2b6b3d3608904c20e1b7e1900c4e5ae0429cdf0534,0x698fbacce1065603ad96855da9de98d41a02a0e9794d325afdfeec604c43cf6ed9ff121fc5b978df49b2ed976c17ec553ea04298df06c3,0x1d8266b81e92f831cd399c113a8c16816d8e5ce09d0c3b697bc83025183dc18652ccd5f92741e640c68ec214703104aee7ad04b18df0845,0x19db65418153ee6ef69c697bfca37c9cdc8ccd330aa91a082d60ab156b21c00793b7f29fffa2c28580a322cd5fe2603b3338f1294d3b0431cdf0989,0x31906e5db1cb8a7da453100eb8e08ab83644dbca520c47f5b1f64da0a7a4309f89155584d91fac3e86dd682413864e8825bed404b18df0c5a,0x2704926a3c16fba8e0f953d9980dfae54becb2e123fcaa6765722d70d8b0d11650b1259f2ad0bd50a4081785e2db828043149f0dfc,0x50215d43262e5eda6625bb62dfc9355a54dffab2980401d65fe8b84fb906c1ba3235f20a8a98a3abd73c587348241a2c8010431cdf0ef9,0x89c9d5c7408c7da7c6df9154a3a43897bf64203ae61c1dfffe163853e1ad559641ed49f5d250f1ee78b2f98ae6f27842989f104a,0x4a335173581375e3d0357bc1010ecfa316e0e122bc1750403efffcd8fbffdb57b49c64f5df2d629f40041291ee2adf6043149f1162,0x2671c82c47280858a04e11bf0c230579a706c5614873db831b38af2ca880859d4a6139140d0c25e40835943b0330b3c8fb904318df125b,0x1e8aa313a73b515155a968c70b10063a6db941ba1a0bc6678692f64211e673ede3566a0de6f26466ffb87260c79c13b043189f1388,0x44df90d5ecba1bff1be2a199d6e1026399ba44f32a0b531ad71c8024ab1445b4f7046be5b402ae22c5eafd2dd142ccdf01a12804318df146a,0x6dfd7f4dc8bff950dff15713c7721c14fd66084cada8bb725459eec98222290300333948218161d6b9a0dd081813eec27e0505f2deeb04324df1630,0x5a77f8ddb829a4821a16]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound304 : YangTripleTransfer.Bounded 304 :=
  YangTripleTransfer.of_cert (a:=304) (d:=512) (src:=c304) (by decide +kernel)

private def c35 := YangPackets.read [0x496793544ac099191b2f4ccb2ee646979fd27fe2f28a1b4aed46516b75be12ffc4a32141f000d,0x70fc5d1110520d67a71304159902e1fdd81e705a4b6b9e044c860c21f551e7a244ea0983a145f0070,0x68fa9e09eff2db5d47d2e8609231a94da000329cab06141b7f1a4c29ace5c48afe4b432105f00d6,0x11e3054d0e91d4ae72bb74c50716a0696d5c81556102ef81016037ac7e0f10927d8a4d3d601b581aefdffa03218df0148,0x4ab0d8e0666c43135d1954d89a090ac120b076e031cc4b39cef083106afa1ddf0649fd9f728832109f0306,0x3da134013e178c2738118a53086025d5026e97ec51118c3ec8c69a38b10ee232833b83a105f03a5,0x2420d06a030b8bc51ff02cb7f2dfd62414716dff967ab847821c87dca7835422580754897728b706812403a1c9f03fe,0x15fde8315a541ecd5d2c29097fdefa3ce9fc61c331379338e73a82365fa7547e85a6efa48a80a410f5403198df0539,0x1d911ca327ca91f048e1da3bc72e023c2106a8b64275e859b04bc8226de594cb30557f4a05f808a903198df06b6,0x787476c1800200c861cfa031753cda41f21417982e49d3183868b8f9ab394625e5daf5f2ff0e22380319cdf0831,0xa7472bb818407833dd195253644133d5638d77c804159ec87125b1ca1ca03e00cd298ef62032149f09a3,0x346418bdf61f8cf17be1cc37d922cb74d510d21cb0a64c75068275232a35d06124f60e578d30615b032149f0a53,0x408b0747cac0b20f81706a7337a179619a1de35bad6cf805c1fe95206b2645af9be051e5d772f989d0319cdf0b66,0xbc438f229cbcf2d579400842f928ab0d13fe2e3753fa874fd2a8dd850449a811e3aa20c25839949f0cb0,0x8d19295262e0c60916fdda0a508f4827b39da70efc7e88d0d30e769884e72d530211c6985469ce444ce1b562c20321d1f0d5c,0x2a6c31d212fdbead14581f4c1f497ccb50fd77665c53f91a5225fce3cf7688aebf78a5e09e7ad269f69ee0103198df0fa8,0x14609c0cc45614d96af47bb2504d27495e063203db5074ac81c3d451a35abb0f10ff11c83b9c3203a149f11b1,0x9f5303031b2306cca7d1f8eb2b4a21dde7f46f5fe25efa028bc8531814d2070201b66655037c8a2f65752fb80e0319d1f1295,0x144a4202e0da56d2032527e9308ff5f7f2edc40321d0c156b]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound35 : YangTripleTransfer.Bounded 35 :=
  YangTripleTransfer.of_cert (a:=35) (d:=128) (src:=c35) (by decide +kernel)

private def c37 := YangPackets.read [0xbd3658ab4d49a88361e1c854ce41020ea19cf9acb4d0d07134cdbbafef1e02cdf0196ffbd02918df000e,0xc69da9922a651b79d6e4951e97e5caeda6c4bfc5d1d368faf4233f944a1229941f016b,0x715cc518059dc5cb380813a9a6a5680c54e3cb8b18aa33c2260408520e029905f01d0,0x125eee214c6d26792b1e28b0cc1ea02e14ad9918df4b0188820e591349df9874621142b0702998df021f,0xac9398209ec6611672486d5b8ba8efe782753f56065f43072cca0bd19d2affcc4713b370299c9f0340,0xcb7d78e4a9c1c07c603c3bda06c4f2cd86c830514cfb1f0ea6b11638520cab2927e3eb174d6b902918df044b,0x150e6d0688830ad452a0a1a64bc61aa52f44fe859a81921921f80366e82907d814ba4a71d8c02998df05e2,0xc10a39231f0f70cf8c83c16be3fab1374f58c5d4b9010ca0b4c1c842934214d22205b02918df073a,0x17f114b83c2dc435bc20e3880a6bccf41a40e6550ea89979aa4fc3ec9488041027a2750a02918df08b2,0x4048329319e8c30148b2aa80ac120546aa425a48b3ce4f00e17f1083563cbd6e5712bc1353102998df0a17,0x2242765205e4ead23de5b51343315b720cc24d3622024dc70c7173a4ab5d305cca06029949f0b50,0x61c6e3a6fe7d3bfac23c351892de7fd5f858c17161b6f61a3417024430cc312b4fb6b7564db610291cdf0c2d,0x312527239794051bc0072b760ae689937074c1e60874592b054d8859915964012da50a30e940bc2bba029991f0df8,0x2fde4c86264b3c85cad148fa788742ea70e17665f95c79038616234a14cfe347fe458291c9f1062,0x115c6b493dc0509c7920c5264a75c2cb940bc8569b201baa4665c11158e657842139e829949f115f,0x20782d6aefe260544088c30e5028d5408703e5228bf446f4e200ae4d018891d4ad48031949f1202,0x95fe4049d892481772030dca18add878d92d6e9ff41a403716cbc9625d11585c2808e029989f12b6,0xbd9fd69c750f145d9744dc3fa121f100bf01fd6c3d5dec3177dff70e5114a970845990f20b657bd9956029211e1376]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound37 : YangTripleTransfer.Bounded 37 :=
  YangTripleTransfer.of_cert (a:=37) (d:=64) (src:=c37) (by decide +kernel)

private def c41 := YangPackets.read [0xe6a4e7be0cb9e57c1b83b17c1bb1f7ebd33c52702d9d1c754960fd616c050e82fb10902118df000d,0x24be3526e0423e5d31406a3ad2355e24413eb6aca2b549848a04497b18633745880c02118df01b2,0x85f19a50037154f91fa48621b64752be9498fd7ef7b4a170a06160e26b9f780302098df030b,0x106e7ff81458362b49345f230277af38552083d810f7fef354e92e9c145008386a94d090211cdf041c,0x723f5f5d85df9e5c82c5146cf50157effb140c089e106fc7d3e7b4f2ed204904a58902098df05d0,0x4a8e90f1825adfc25cff6178578e4144e30517daeea92a4bc10973b813faa1291237ded02918df0745,0x180185b38a463388c338c24751166fd4bbe5728b15fe18af8c7b872ee28045fc52821189f0927,0x254118aad9741d72de11bf6382f6b0962354a342b1b0821fece42a621a24a821149f0a42,0xd1b55c0003a6cb9a1680056281bcb78e87af44a84f908cf18c12b5566029149f0af8,0x4522201e08d2c02e856490b3c066a104c9eda2afbdf6731a10ff612f868d021149f0b99,0x299a6016077c421cf0bfda1a37fbd33c391cc43fa081f7e29ba5752952c2dbc4038deb020a0df0c60,0x11e346245a3520da43f1cb1580741138b7062dc15df15bc10ce6597820909f0ee8,0xba800a15fff67f38ff6277edfbcfff067982f962e229ea24682d18518757f5d18209c9f0f87,0x13dfb036add1b77faa1c211c311ce646247cc87f633b62b15b81b38dfdd1ba22e21021149f10e3,0x4909091f3bfe31686fb245be85c462fa8384509376ac068fe4d1194f821105f11eb,0xed409f39deeeee0f4434d8ffbfa7ee402053c03d0aed5393fd9eb1b5da768a68e5520209cdf126f,0x16fd8bfce47e6e7e22a07098358586aba8c1dabc333f51d947856020a1151499]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound41 : YangTripleTransfer.Bounded 41 :=
  YangTripleTransfer.of_cert (a:=41) (d:=32) (src:=c41) (by decide +kernel)

private def c49 := YangPackets.read [0x1673238c1a931a4f0720ac6c2165e65e11acc1e960e0566827ef098cf8f0b0bac9502098df000e,0x1ead6822d55a734623364c5825bff9f3cc6ea1239f317e5efbdbf8b038fcc95020989f0186,0x5f55c594f0085b9d3b67bdb473e3d365574df44119fe5c20901f02a3,0x2c1cff598c0c032810ce20abffd283305094659ed649be1f51001645c21185f02e9,0x2327c1ef55f1800b75d1eb0056cd5d76f8425f022cdd1d88f8bf1f9e7820949f039e,0x252a102074b2f4357b0518b080568ca108598ca0687afda1782b64ea45fd829149f044b,0x10d21b23b7dd7ef5316c7edac9a2bfb5d9ab5955deb28208c1f04f1,0x7793eb583cdf4346d5bf41011d69434ff4ba895658b044f27b94b016e50b9aa021189f053a,0x4a65d2840bd4eae659c1acad90794c9bf555c8f55b4c59d07046d4ce532027174998012020991f0642,0x5d94ff817e556014e8dfeeb362660f47b497d586b0f2455ac2b20236dad5f3e7c73e990209cdf088b,0x42c7d40d2eddbe503f80e7c45e7111c3bf8297d08079643839f8d905f09071cb7702098df0aea,0x5985c9ed1826234b2a069f86f6673aaf7c76e85d74135cbbb844a256b95280821149f0c74,0x69de1d79947a48801b4978743978160cb453f1c3ece7b98267f5a5df31eeb51f89409d24c0291cdf0d56,0x72e31f791fbbf179caa10ce815500115c2c8951df2038ee90295d1cb7c2682d002098df0f48,0x9321529c1348025303b694a752ca21c86ec1536975002793a57bdf19e8d6ab9fa67fd0211cdf1097,0x1df9afb83fbf99e6fde22fe71e758ec66ac3130606cbc510ee01c870fa56252e7820989f1239,0xb85f9b4c859bca90318ac1613cf61af35e5faf2155c00b3eed34b1eef8a3905d599763140209d1f1374,0xbee7c5948614f349ed5227df1e02098cb1662]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound49 : YangTripleTransfer.Bounded 49 :=
  YangTripleTransfer.of_cert (a:=49) (d:=32) (src:=c49) (by decide +kernel)

private def c70 := YangPackets.read [0x513f4754310eac29df632a8373cfd9e79db257dd4e6a0ee18c3ed3682ebc03b94154108fae623ecc81f6cd31c7203a949f0002,0x55c94bf115a4348a9834890a1b813be46adb682fbd12752f0dbf0d18014de1446e8922c78cd2a958f61fa48fd4099945843149f00e0,0x5602ce19b47b97305161810604a80cc226281d5c8071c5947c336c1bacca42f3915b2a02cc477ac8817e69428bb9305e75035d00520431d1f01e7,0x3a474c68e1191f15686187429583a0e1051221ca069a0b7cc5116f051245f9e2990e0bf3fea0f9e0ee299098471b55d2e1696c8404318df03e7,0x5c2547d2ead21277ea48895606c384d7e69c7ff74299eefe1076e584dce6c7492dfd856bb0c397632dd1d1ce4023f3b09d00429cdf0585,0x7006549384383e85105a9a60a40a981b395b43c689293ad914c448415974009ccfb020a83e9b6fd55be1ba6aa11272e7c43431656e0431d1f072b,0x14bc83ee8a1530ae65c619955e712bff9c95ed45928701f492d58ae03f0d28192cb64a6e89bc4b43ac6b57d404cc49568cbc04b18df09ee,0x1730e40908409e419deadc88a31bf5162cea60b1e9a4ee06a4706b254a9ec5f439245b0d3a3e1146d85dcbb515d5158b165b04318df0b94,0x3c8ac18454860b2722244d7ad73596196a15ae794767503a1349a7a43d338648086abe287ed0b7e1083aeb6fde99e843149f0ce4,0xf8c28563aa489127b2c9f40fc8b51abc570561a9c491bbf15286630e4eab3ffd8b2a530366dc0073931f245043105f0dac,0x16ec4708d974b5f56e3c002b28820f93aaf406c09a8d48dc3d1093c15dcd68783074d471c3546441f4dc443105f0e28,0x67de0f065ec261faa44021d59eaa4972cda54726d9129beeff9c8313f7f438b55b7dffcf7e548af80f87369f7c26e3097d9c304298df0e8d,0xbbb261905b4b45f7c77b4055985e05f1c67ad522b57f583d92d0d06369c1438130561e374a1cb8df8a7cf04229860d24604298df1043,0x16cfc2cfa7da2926e52680fe376649a53f483aabb70a86631e9f760da772cc1ff7d9b2ff820feb2dc29ffea821f1c0feb44b205f119c,0x799699cb135394e514c87809aecda1086d0035179ae421d7b3d7e11498e32ccea3e339755804c07c74ef88b043105f12e2,0xf2cda962bff998489623b65d7a276fb2839113ad7013748869a70cdbadfe6c3aef01e9e698b0036901f21a8b55aa20e514785604b1cdf1356,0x46a5c9313c37d270ea28d6e954ab0f060e85731b26a0082f2b4190bdce0138b851123c229293893ac6d9749ccceed4e904318df14db,0xab28847153ff8b60eb124ffdb8e1ff6f87e8a7303133311bfa9d83a4ef8753919c4bc3d8b87520559f9d5471acec22588f85d0d9be15a042a8df15ff,0x5fa9517bae454da66d3925c203a19071ae2]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound70 : YangTripleTransfer.Bounded 70 :=
  YangTripleTransfer.of_cert (a:=70) (d:=512) (src:=c70) (by decide +kernel)

private def c74 := YangPackets.read [0x5258bfede0342e47b1fe990e4a21c8e623e071af07c1313a94dadd106563bba021189f0009,0x14571df161860d1a27991d9a00994a09253c8620146d46b5e395fe02c941859d4324a14820211d1f0117,0x6c3c888d6b7fddbfc6ee5451569350050966594115851af17424c9202db18001e1aa860211cdf0380,0x16aa3a8f44681f10c7b7b0c9bd664a8fea620c7ee18ffc036ab6070c2994f0a772029189f0561,0xb0ffde9fe7c4d924b552be13def85fd05b8ab3670a50ae59a0cb0bbfb0bf97e201f0420209cdf066f,0x148b6697eb1729ace453fbc3f16b71210d247af4cd718ab0aebf8ffaa2012e89fea1090289cdf0831,0xc23dd9fa310745200452dec3c2246f0eb740c6edcef1215c1282c7020909f0a04,0x293f9772843f00fa8e69d24a3cb2d9169f1293c2f7efbbc0d2b99420985f0aa9,0x3046789f6ee158d729310ad613183df96afb76e5bf04dbc6401e90329e55efb5ccb702098df0b3e,0x26cc6a19609f8da0904d5d2b6629595151c318daf130b52993d20e0e12140d6bc1502118df0cf2,0x140a5f0f0179450b082c189a4c0fd30efefdeff90f9e1b82f13a0db8fe1763a4646402098df0e6a,0x23d2efa75f02f8f99260df78f5459a321d4905e05ee57473a254e8d1dc29105f1015,0x3237207a2c30d02797fecb22fe306fd0cfe3cce0c86d37b4a32b0bb5030b375002f0209cdf10a4,0x4a24c888540dfab54d26b844d9cc40962a79ef027d9d8e3c86d409d201f821c6264402118df123f,0x2f5cf2f31ffacd8ffb9c2cf9c6bde3bdd2f70e7959c64963765470f2057c4d0028989f13d6,0x9681be0b76f193545b15ef54eecccc4ae97fc543052d401a0c48ff04c21145f14f3,0x1618f23620cf1cab87ea09d03b74eb014ac555e4547c7ed8fe18a066829105f157a,0x1f2e75395bb96078d7699dd65b94f9b1402f23899ca533b02098d515ff]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound74 : YangTripleTransfer.Bounded 74 :=
  YangTripleTransfer.of_cert (a:=74) (d:=32) (src:=c74) (by decide +kernel)

private def c82 := YangPackets.read [0x282d427271d8b82e59d6e4240a979b1768239b82bac2025e822f5dae501894df0002,0x52ea1a670630734aba82685219c6508717ba4b31e8f847157ec0bf506f07cc49701898df0132,0x2053d6daf96c97214a09449d3d5a6181900604c854ea48468c95a054601898df032f,0x1f0b7f40fa0cb755e3fc19b55f281503031e968a6b16d1d63ba0e73e612cd84fe01898df0474,0x3d857497a5819215139f57dc07e4b9ea163039a63ddb0a079e50f303d1e94f233ab01898df066f,0x5892caf308b741879cec2a21da533f4828c66c48f709713e01b4b8a6a055c37270720189d1f089e,0x3c3e50fe03cfc4c59083e433c1300d652f8873cef13fda0eafc1818209f0b9e,0x80206409482f7a41814232c6663c40018eac644183cba2b1e818949f0cc1,0x2723904c72f02a02c5f2203794dedcc516a133ab4100b342257c018949f0d45,0x3327448c1d4d890b16ca745210a50215c28515419bcc1399018949f0e0e,0x6be533b34863c2c1e20f65199fbfeef881017b00a1e771fd1b5b95c26a801818df0ea2,0x1f07f627b7af3f9eff1dfe8b7b4f9e2e7b1f561e5be3ce8b53f13e81aef5721a0181c9f1033,0x1b746953575b6641ec950c0d4fcd66a01830165541e0c81bea8be610455201898df1205,0x3a21c40bf884532d3228c0e6e89175a3a14f8ce9aa03c3c8fc4d0fc9fbb4aaa0181d1f1393,0x2eb10bb5c4da168331a9c900dc809cc27dc0e6a6e12774538ffa3cddfc818989f15b5,0x7cbb8451304b608d01814c816ef]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound82 : YangTripleTransfer.Bounded 82 :=
  YangTripleTransfer.of_cert (a:=82) (d:=16) (src:=c82) (by decide +kernel)

private def c98 := YangPackets.read [0x97c94cdc8ef7f03c4e763f7e242bc7ca1a1e2d65d882abf6fc1c1ef14afbcb6820949f0002,0x323ba384206ce30b160204588a3ca705eb64dcb055e34d25baab1249bc280084c11b88e8021191f0101,0x2dcc90769188e7a941de930412aebffe8b961ff1accaff40829b72b384f1c21145f0338,0xa503916f02e2d2a685630569e208c51efc296494059a290c1f03be,0x8883940ef8d3fc5f83c016a1cfd07f81fb18ec58c8129120789123e8a083840568291c9f03f6,0x8043759894250b4d8b10e64e56cf74a349e352488708063741208241beccd478e02118df051c,0x2a581ea69e43034e498164c060d5293f6bf185c659e95e55d955c607e0b46d029149f0632,0x7b33922e30dbee75ccae18ea5261369ae6f214043c36cf8c9820905f06f7,0xb6fecc75f53337f524d413eff1cebd00885409ac524301050d0c08802c0828196850d0211cdf0754,0xc68040000afc83e4c325772be30e8665d60ce799a4ed5518acfa7346430686b895423341ff1e1a021211f092c,0x1b0b01d3f2696830442faaa53d58c730e43c3b28cef985a68baca53959d3838934354002118df0c8e,0x2f0a8eaee978c842ee3c260e1105cb99c678ded667a959aec091628079a82fc4ab08c020991f0e04,0x16147079a648f737ac8f0b56753865ef197aee747141cddb80e9e01e9752d001f02098df1051,0x2c9b67c9861e6217108ca0ae09d761a7832c4fd8d35860df47d28346922821149f1205,0x18bfc4e2c7faf1fe67138a3b46922f348d6848e02318a5342b8d22446a2bc7e7eca46a8291c9f12f1,0x41aefa2e7babf05d4c4947e86a518ca670c60874e41254dded52d792829df7f52518237802918df14a4,0x692f467811f389e8072786762af02098cc16a2]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound98 : YangTripleTransfer.Bounded 98 :=
  YangTripleTransfer.of_cert (a:=98) (d:=32) (src:=c98) (by decide +kernel)

private def c140 := YangPackets.read [0x2a20d535894b45bab1bec48899ab8f10d28c745c53c4fdc89afed11b72e12c8bce61d02918df0004,0x2c3fe10879a7fab39f38bfcfef032d5a6ff655679507f74d07e643abe3d4521a88798209c9f018f,0xb6a6d04ad53f2427e74e211c478b887b39f108cfc466f15752a7448a87ae49578b7eec5d440209d1f0343,0x30a1616810642ecce8024de6437172027785bf78f2d60b6543f594c9e555b787223c2d8d040211d1f05d4,0x18653d0c2d9c383d520148304b2a71806ad2651e855c49d1cde745a51698c9716f04f7b68240291d1f085d,0x6e0c2a620c795d0b004ab0d1222ea62db15bbe2c0929d1302327ffc18c6fe828211c9f0a8d,0x421e25241469dacbadd75d28a89379710c87f13a069857ab90ba421145f0b80,0x134f815de978f3f4d43cfe8bfcc78b36f9fe5b6950cc15050fc5f94010072ae6ee201c20209cdf0bee,0x28c720f12fefab18c359b00af64fbe05b4c80ed0de816760c4041fd8512d3179760f902118df0d97,0x1b0d20038cd25665407cffdc9d7f11bb60e6634b4d3684c440a9fecf82638fbf5ade88b2b02118df0f41,0x2d1781993abae3b89f37222412345e9fc70936d79154069fd68a6503421145f1111,0x1918942221accd4e4ebe0dfa8e7545973b4dcd7d313603c1f15a91a3d8fc5802098df119f,0x54360986eb90816e058a4e282c1a0946882408a14fcdfc19f0ffb071e47e4c021189f12e7,0xb946548d03fa7c95cfb0b8324c8b3beff80aea8b56bc4e3701ea8a1c53820949f13d1,0x1a20e772a37d0a6a1916da458ee0b21a186acca898ffccad4b1510bbc6905821189f148f,0x59ccccd1b0ce1f72cc9576b7743ddef8bd892327c3a9a7925709ec20905f1559,0x6a37e6e69f287494d5fdc5061dd201d4c8b7e250f11102098d415e7]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound140 : YangTripleTransfer.Bounded 140 :=
  YangTripleTransfer.of_cert (a:=140) (d:=32) (src:=c140) (by decide +kernel)

private def c148 := YangPackets.read [0x13a13b1faef86c58265e7f9045ecbc942a7e6a36f8d417acf8fb81fd1f5cdc92e778602098df0004,0x64b401555ed6b7c47c8aafa08f9191d5757c0c091549344f019195741ee0be8821149f01a3,0x6f4264968938eb417cb1c55d7cf5f2ba7f8052c64f18ea8d57ffb282b318ace05e9d1c5e05790291cdf0297,0xb72d8249140f55716a47ceb4a7bead4ee2b5c948ca68b8116804d9da8c2d83208e02a593b3a0211d1f04f6,0x107df90e44a6269a9df803dba1fc69ffefb1ecc77fcfbf0733ab3ce54820945f0795,0xfc1f9efe64e9fc2f27efe0fab00d02f59ec93f6b263220ccef9f0f6e7e5820985f0835,0x1d8b0f98217554f910019a0a711f0bd278a4588fe61bfb04933789428277cd7a17c3a53fb40209d1f091a,0x367090932c87141cc16a798d6429eb0a000a14fe3086b2e9f04d700303d71ff66a6b549902118df0b9e,0x2ab768648538f123bacc582315730b35a25464932fe4ffea0c5ff6d68421185f0d6d,0x18c638a71864a9c20a4f0c90ee01449f6d10d6784cc4ada8753e73821105f0e0c,0xf983cff28fb71cc6fcfe4f927f015827e3de94ea2ab83a894f470605b585827020989f0e71,0x8b9aa48d2131bbd203c41d0c780f6e86e719645f0cd81174b91f47ff6534b4220209cdf0fc1,0x594904a2092d9caddb11b1dfe9683f5c35a48a046085bf8abed28c04831496bd39302118df118e,0x442a4718a9dfc3ffc60717eb381a35ab745cf6083060c3fc3dd1fe5f3de05e0421185f1307,0x22a917493141c6034cccdc6b029583658a44936d605b13c82eaa63bb5821109f13f0,0x2bc41340f6f189994e5d48894247e05bbfad4fe24f528daaec250a8100958950209cdf14a5,0x2c4168bf837bdf1dacbaaa9eb6bef673ee8f48ea8157dd97d66ce00286875020989f161b,0x3d85a959c91a181890871704]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound148 : YangTripleTransfer.Bounded 148 :=
  YangTripleTransfer.of_cert (a:=148) (d:=32) (src:=c148) (by decide +kernel)

private def c164 := YangPackets.read [0x90350f4fcf4040d66885c447ddafadf639a73f6454624108ab80b56e81e6e302098df000d,0x91c1fc8ffde43ee147256cb015b9b3ab2000931e8bc8a47a1918828818989f01ab,0x7657460333250360aceba7440ce38fe54257a0712395fceb877fda47e0cd818189c9f0296,0x2ef9acd20c4d3a13a70476c3ebcf32b0d1dc3d2738313e5248e033eb692cb19502098df03f8,0x84a51e6c7aa8af886c1c4e0ecaf63e160488c27a15cfe65f772c675be560b0ede0189cdf05ba,0x61098b08b277dc91d6f3a00f1a493b400526f11c1530138a9025a0ba44ca596930a0209d1f07f0,0x33ffeaee3ad519a67f2d04f88a0a62fe088603c974294401c269748dbef1933fc8d018a0df0a49,0x1f1f14963a0b018cdcb112ae8562036b234359b5449103935f303dff44ee01898df0d26,0x2018092829031aa903594c993d8bc450f5bac2938e75c4644aa5e439e031d1a0b8240189d1f0e89,0x84c71108584aaf3c89aa1807ac8a2ecc899639389bfb00ee5d9018949f1115,0x21a301082444af0b85b8c7206c1593246738d624478ae455388e20cf002094df11c8,0xb12148b4f6770653465c02c476e2889b56521268bdd534413a8818909f12e5,0x3eb7e8ad9ccd4bef97d6db9bb6491a9723afbc512122c1829f076707d0001818df138b,0x1f7dfcfeed7671ae080acd0268830eebd236a5360b2543e0f80f4ed6c2bb01818df1503,0x3a2816f90c9340101d0616be]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound164 : YangTripleTransfer.Bounded 164 :=
  YangTripleTransfer.of_cert (a:=164) (d:=16) (src:=c164) (by decide +kernel)

private def c196 := YangPackets.read [0x398d8599213058f3e0fb5e9c8feb32630cb10aca6b548f2caa0f4877a526a06201b510211cdf0016,0x27b80c0f395f1c0e22cc1f5720659304c8d1b401219bb34a6a0a0b5161650631402914df017b,0x57450f682bd995f5f9e6e63a8db6834fa0b9d09802a98a08050da175b38a96782a7dce6a0211d1f0297,0x5c5d834a6d2284f6381ad490ba518b1becf8f53de075984fae54185d2e453c7fdfe02098df0511,0x1a01c50110ac8dfaae2af68346a6140a96cc768a48040480a6cc818631ba6dda020dde30e2ac0211d1f0679,0x5803988953526e7c079a67c23bed72c1ef3a95941bd5077c68a8951d830bed9841723228a20291d1f08c1,0x227908f7f8a48248c7f74f536b07c6a16f81ea59da06cb39c2136334aab3a45916f099102918df0b56,0xb1186d3a052ded02c431b2439f834277860544a00c583979b9d3f56ae00539327e02118df0d1a,0x9bafe7de5a559391df9ce46c67ac5899c03e0a1a3e9e24ca6c24e5e3650d3096865d91884a0291d1f0e55,0x8017a66a39d018070b590151f7289b8a90f7042ca23a80c953a24ca04861c20402114df10dd,0x3e66d5038043b94b3f96930091c42d98383db9e57ee7f55f91175d57be0552a50029149f11fe,0x866fd4a2a818e6895c1a081457f3455caec17cc390e10f371dd16c421105f12f4,0x54a8b5aa1ffd2e72a8dfca3a7876eb96933a2adbe91eff0331655ad2a1a58214a0209cdf1370,0x6533650825c38c4d69b76764da075ed1afd451030f59bb6c511d249d1f6821149f14e6,0x4189f54b2d4c03e6994a00e9d8723578d6388d78798242e9ceab5da7a08221021149f1597,0x1e13176f50767eb3ba073899c5df13ece1f4a54ed618ec7982094991676]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound196 : YangTripleTransfer.Bounded 196 :=
  YangTripleTransfer.of_cert (a:=196) (d:=32) (src:=c196) (by decide +kernel)

private def c280 := YangPackets.read [0x3271d78656eb53f03a802dc87dec9a8fc012182d07026625fce4106e9145ee0a410304d81eaa6d02998df0002,0x1a8782a1f6bedb68d63d636f577c324b417ceba614b43d75846b8db8ef43018e92cc7dbc17b202918df01af,0x44d3b617acebb999f39e90081166928a69b26894db10abc6aea2e0b4d1bc58571d3b89058de625613c031991f032a,0x21807d942c3a4f789ce2f5cc1ab0bf89fc1815a912326ef14cbfff83a55bce772e32473a6c3ad8b0f0319cdf05e9,0x5cbd594b785056c80dacf6818345e164580da4cd2e881d6af00ad7ab4596e490cef6d748782003198df083a,0x1a1a3c613e82a07a7a94fbde2e3940c4459e34252ffa4111038c841b1980c9ba2447de062e080299cdf096b,0xf02254e0aeb40f1b0692eca182ebc9594bd26aeab106836b4749d418e003c42d8bf096e7bb802998df0ac9,0x546a492900903ba3a21c07b376e9e6f20c11068105573138aa696ff3b0ae8018550a737e43f6f03198df0c6a,0xfd82a88d5230a3169958857edab471ba39e9de18ffb7c33861357860295b041fb72c50831949f0e12,0x1c02782fa2ab262b300a027be0a94cda7b1eb4dcdaa2a300510f91150f853bac828829949f0f09,0x102908fe88aa05f37acf08803d38b4a3a0f0a1095e2371a54607fab7f7ac75433029149f0fb7,0x12277eb0bc5f7c45fe528daf11bdb355be3ab067ea0692a2ecd5aa70d406954ad0029189f105b,0xe6f54d1180dac889e6861456bb4984468004b08a2602518b063b3f2237634db34d49e88b29920acd0029991f1126,0xc2a028bed04d48b8d476950d9e158ca2a21d27da21ad8309466105885260339392fa829949f1357,0x43178f6189c9c26a577fad9b83c10046e88e7ff590dbfe8e74af9664a0232a2a31941f1404,0x181571fff8058bbe99946ada93dc2fdd4e277ed1a8b7a7404602a245a7296b51f757b07029949f1474,0x68fde81af11c170d1bbe43b660fd18c3680eab0af054b2ffcdbf4034c10843052d1d3d06f490e20319cde1566]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound280 : YangTripleTransfer.Bounded 280 :=
  YangTripleTransfer.of_cert (a:=280) (d:=64) (src:=c280) (by decide +kernel)

private def c296 := YangPackets.read [0x8b8b92c89770082f44d93d083370d6d4322924b479cac82880a1f28b41016c8ad94ce84c302998df0002,0xef68a7dce7e0d7b0081c82a602d2848209444fa9d70a8831c8202a33b3820cdc14dde856312c40d1780299d1f0123,0xb31ae9783c93d8ad0c3a3b2dc2a2d9cd97387cd325d0d6d185106194dd633c3cb9fb0fb42831949f034d,0x68388319eb498c5e41ca49719d804ab5ae580cc5db6808b964595420a05045d6fe654bf5b2e7702ff20299d1f044a,0x200104aa9ff2965d0d366fc92dd7a8a01c91270a865a5771c87a24ee20a609a0fbc021a538faac0f40299cdf069c,0x1cb2b0160ab5129b8d185d39b7ae30abe7c00eeecfb46db5ee5ffc1576dd6e13a93b00d6bcc831989f08a8,0x8e5f3e06159c5c75c1b090b724920faffc89953ee285ad6f0b5bef220a60c4c84752b16fc8bd70df5b02998df0994,0x4ab307a41087289b9db0a1b8f9808e8d580ea64d09c81b704df380dee3103a9c3708912028cdd91c4e0299d1f0b68,0x540c04e39108bee00a1ce4302a19558d1965c55a57236a6d4ebad68cd77639c4a1883e5da03c866562031991f0d5a,0x2ba2953eeab2876e1e3431e8c3e8282cf030d53509a4d026ff357f09f90d87a47880e86644029989f0f87,0x88b30d695602b908b114db7742b28547488cf57aa3315b860e034b4f4b1670e9fc2bb029989f10a1,0x88b52e9343c5fd1751f68321d825dd8c39e591fcad3d1f8166c23f9b9a0cc2c0b029905f1175,0x2390926dec0f4ba7a112d70987d86e1dff81ce1f2e4b2fff8469dda03dddbe86c5bc4797a2102918df120c,0x4606713068c3383fc6429450a32836877d0a6fd0e1b9489097f91fc71189c27065a05829985f137f,0x2280dff7b183d54ddd4296563b8ad95739523a66c0c4c91c2890d140409a3db23d00293ae803198df1447,0x3c464dfaaf1f11ea2f11cc7f4eb40cb04ccba0d84014be01401bf6dd15348a31760e120291d1b158d]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound296 : YangTripleTransfer.Bounded 296 :=
  YangTripleTransfer.of_cert (a:=296) (d:=64) (src:=c296) (by decide +kernel)

private def c328 := YangPackets.read [0x33e20b5ac66bc00511e4e53e212516c42644240832baa520b08fc1976102321c8dec102918df0002,0x37796fd6334ea57ff92328018d2f9c34033ffe4819452f15ddd5d4bab0899a6f62d4b8c5f80211cdf017d,0x221048aaec75a0c68680c01dcac0c30047e6b3cf98eb425a0ad8302b3595f6446816a1468a0211d1f03a2,0x9e10896c86f75cf69608efd950f4366b2a4627b019fb612158726ef792b103d2f60c02118df05df,0x5d679b6ca12e8e524b4c42bffb80f6a57a59776ff9acf85fccf8316918d4790addff3c20d0289cdf073b,0x2e7e384381aebf26ab45ff6e964eb078bf02a3e6e503bc9204a9ab894fb03c4c32b1029189f0936,0x547852013d99bfdfa06f06bd1dde9fceeeb9f31de79eca911b6ac07bffa4bb466820989f0a37,0x4d801011f4559227bed063341bc8de011334415919424bd914d0462d44f3add9c02918df0b85,0xbca5808ce54e9a626200239d8ebfc5c1801ec78c84740ebabf8c18f644bd25f5c4ae465f80291cdf0d0e,0x8ac5bf3706b6bdf44394b42007cfb38a69f40b4f1d1e96a85dacb3b511790b02098df0f42,0x80922110039ac468a521cc0d32ec804089a3c95eb1630f3a957d93470962c30f38f502918df10be,0xc14e9774498f306b984a67365cc31aea1f36f726091c8873560a4f9406d35c80d02098df11f6,0x9b56968d2c2ce2a9867c0a0006a70041bc441403665b102a610b7e81ed25290902118df1397,0x1403e3ca2a90d5808a10cd544e84688ee8c62a857b62be32661021587f8c712821189f149d,0x14fafdfeb017404ab6464f48f4cf652a199a14a4830cc36fa71c78241eece77021149f155b,0x8e3b56435469b427c3400c8fcc5b535a21e6aa5562d1ca02918d5163e]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound328 : YangTripleTransfer.Bounded 328 :=
  YangTripleTransfer.of_cert (a:=328) (d:=32) (src:=c328) (by decide +kernel)

private def c392 := YangPackets.read [0x491b1f9fd6b568018ac9529bd5316fc6d5b85b81731a6bef42d05c3b04b298f8613a25302118df0002,0x13aaf5b9b5c71e3e4ca25f02ae4f88f3b8d5847096a3fc6061a8a931c7a13e5a43d4ce32a7680211cdf01a8,0x9941592025af0ea7014678cb0165cf7d654f8fdfd07da7f8c86d901e8e0db54e2e73792bf0170211cdf03b6,0x1c21aea99b9172360bc855054001f24039a7403c738be65c31dceac8e8f91b588a2141e0209d1f063c,0x414468e2dc67b1bc66c12dd7fcd197f85217a3e14f8e2441258fbd6e06337eb9cb54029189f086b,0x789abfb416f42ee0731ebd08b30943849214b6cc5285fcf566845723e1707f5b20209cdf0974,0x49a6cdfd0d5b101a8bf98da67fa7c6740c7dab1fc0a92d49ab5e69a7f9ef4c22dd6021189f0ad8,0xa18f1c1e806dadbed63df0389a2fc8f51f21dda94d730a807afbfe622f42f63d55b3cded3020211cdf0c35,0x68e76f284200ca45b68d9d37274da36dc4a860092459082ee8b5758ff709bc45860802118df0ede,0xb1e4941983b080323d68092001fc5db09669c9724f7a50d59e03450a0b22113469102118df1059,0x10094265a11bf903ee2be939f3fd83fc527411a6c71700ebf28408d1522d051645b1e88c40211cdf11b4,0x10f21840006467ed32734eb6d1e223afb23a68c457c7883bfa32031e021105f1390,0x87817ab8a1d17a83462090e3b9a88c87421472b56a232eb3304ce325ac94029109f140e,0x245d8c8c7161a8b5a54850e1a1ecc5d43ba231723603bdd799819386adc6a021109f14b6,0x1fdde29ffcee94e7fbc692f1b9347ada45965b3abdc16a5985340201fdf96b8209c9f1572,0x605295538b23341871278e0211d081697]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound392 : YangTripleTransfer.Bounded 392 :=
  YangTripleTransfer.of_cert (a:=392) (d:=32) (src:=c392) (by decide +kernel)

private def c67 := YangPackets.read [0x2a2460223275db4581d581955204d8285213e36464e4fff0719717f0c6e5c7f83f029945f0004,0x3a66111bb4c10ab9697f048d6b8192a4aca01b04ac339802c6a0089078829905f0096,0x227601bccbcda00fdc7ad4022db3ebb2f5321c3787f5cc3ad82c621f4822980f11838586f02918df00e9,0x35ad29216be4a87687ae59c499257b2e2753a317d6e03351a3496caa5f11a8cd12287fff1e4ef302998df0215,0x1701e8bc30482fb280659e8f213c9fc27227654fe2d94e79b06137eb6d82fec4d86c3636054f0291cdf03b6,0x69475d44cc4ca74cc782b812ab67293ffa706e3c204ad4bf266bfe301e2258e646429945f0571,0x9f6e7b6146b89a245a0decde3cb80449f93badcb32ca7b029595530702fc860831905f05f9,0x21425500f555857087ba5274160cd99bac0c228a1c83b2a0895e0eed050c702a10b61ae1d0602994df0661,0xb6f59405593c8f7f8c8ad86eaa061471f50b03186b7efe2f438c74bf1f87fca0f597f813598291c9f077c,0x1bdbcab0afed738c346be3398dfb0bb070383b6c4e44ec1189b85aeb8c97acdc0e1029149f093a,0x338bc84c2f006aaa118371fa2e692b025ae43bec11c05411904a48c84d055732f0efa029949f0a1e,0x486b56d0984f23c1de4a1fecb4b00434bbfdfb8c05b50788f056c387e973605df4807c103f002918df0ae5,0x1a37b196c38297b1471f973e35098d725b7cec19969c5a4a2c14e903188242429905f0c7f,0x5eac00fbaf1ffd93b7c3e03ee8712475bb6a24f17f0e85a8b1fa10c07ea438498029189f0cfb,0x8d583487aa1a0f8f469bf7d15a228a3b39c3a30ab141163c5391a0c9e87d583c03570acfc236225a00291d1f0db7,0x12db5dc2a5e7b0c070e945334340415bdf81a008193d1027cd80e53fcf9fdc7ce9950df10f6902920df10d9,0x5dd235e83ba0df4985623fe4af472e2912da36a1c8bf3b2202f575077403629a39d6152bb35beca031191f1298,0x17809488e31e5aca9f4339529af8f63932945b4f2f595fd22f07d8429bd571bdf4efb1833e7e7d90291cdf14d0,0xd2e51e621ee86102194c516f2]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound67 : YangTripleTransfer.Bounded 67 :=
  YangTripleTransfer.of_cert (a:=67) (d:=64) (src:=c67) (by decide +kernel)

private def c69 := YangPackets.read [0x220f15b22253256ca98187ca8530a83db852935b2d6a70132d61b0a47bda944b7bc02118df0006,0xd14a1c099d153ab86428340b15d553c50d4e8d9bebf8cf0631d5e0821145f0146,0x2ca01a010c30f2245d1b161a9a8f310ab2b1fd4ad2bb4221101f01c1,0x83ac5fe66368285bea2ff97c1f63a4608492d082801465807c522f0016842e6829189f01fd,0xac334c9f821b264a4207454bb7fd2af2c7e96f201b205fc486aa85331699589acba01b1c2480211d1f02d9,0x2851e1316231ac8e125da2d33a6594b89de14445f1e42303cb85d86cb0b27829149f0569,0x4cbd624e371a15f826d8cdcadf4c64e7c63838d47204d2d7fc21101f05fd,0x102d715bee36367d582bdc87893f05fa19cff58101d93b5d19a91d31ea8620b26f83046a0a020991f064e,0x3002f209eef185bf2f6bf48d30af8f216076e271ad1e852c2876448b1063ba5edcc202098df08e8,0x84b6e28814217a010524e05125d2b2d69cca00250a907a7d4db3dcd62e3f81fd87f302118df0a61,0x5a7f7f0f877895f459bbbfd053ebe643560593e40d7202e799598fee9d166a020989f0bd1,0x2143a65018a0e50c99a3c5a0a7c90f574bb8ce00919b007320025e02104c54b469008249a780291d1f0cff,0x10379b20bf30ecf035475e3092d00db4d05cd470d171ccb16a342d094bff596ff9a30e5b8e3fe02120df0f46,0x2dd461ac9450e5c4a33001c615f1e91f83534552859642be404960f5bb03029149f120a,0x294294d4881f14545fcb7e5685798962051a699b996844d13ba25c7060bb8311a06302918df12ca,0x8d687972585ebacbe28380e6982f8a7f7663094f9209516331d95b8a773914493faa3c0189d1f1418,0x95e6b2a018150316ff]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound69 : YangTripleTransfer.Bounded 69 :=
  YangTripleTransfer.of_cert (a:=69) (d:=32) (src:=c69) (by decide +kernel)

private def c81 := YangPackets.read [0x12f62d254126ccdaeb29809added3414631a6b2341b60caf16916401018df0004,0x414410608571840cb44c60126986adb55a6ed674dadf529f4901018df0180,0x8f014bd11ee41b331cd4ebb188984b445e843410105f02b9,0x392724660d106371b72cf90dd47cfe6b5bfa887d060e724091fd0eb20101cdf031d,0x13844edb22ef1ef2a14bd618c6f88b7457f8f47518010145f0573,0x3dfdcffe1b98ec76959e80a81827a00b99a024f8a48851ce98181c9f060a,0x1d832428ee25ec2f92a33c74808839a819556950b609c942a6aaa1fb20e8e9d0010215f0717,0x195281e3e716cd03944494f3025f82e6db3d5eedc9887dc9ac560501018df0b6a,0x1032e7ce04300c158e22292978f998a34dbea5fbb4c407132b904c4e20101d1f0d10,0xbf7cfe9aaff0a28f5101500bb608fa4212269502f7682fd140101c9f0f17,0x37e47fe0f8bbc55941d4f0200bc41b50e4208249008050f3fdd07f30901020df10dd,0x1066b0245f2c80c5b51b1d97fe6448dded62c00a0ebc32b503bf6164414010211f136d,0x3cddd0a4695562c40501014cb16c1]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound81 : YangTripleTransfer.Bounded 81 :=
  YangTripleTransfer.of_cert (a:=81) (d:=8) (src:=c81) (by decide +kernel)

private def c97 := YangPackets.read [0xb33cb74a74cdf2b2c1f9c2d2c7d59cb1a67d810e7b5c3e7519c470744be7820949f0010,0x2029c8d1a8eb48a1d61db7de937b0b300459babd58b40cbe6beffa5258108a01898df013b,0xb3c822fd88198b19ed7b45fe73026072c6c7e40f48aabbbd3dc3d8e8380209c9f02cf,0xd181812b0bb2d00427284cc738be75120ff9864ac5e85a880e6040305389020a0df03e6,0x33309a6d58444539906d2f5a5f6e84ae6d09d28dd08ffd2418985f0574,0x8d081b71903cf68ebb56ece90151e8cae3b2c0014018905f05f7,0x2023b28a0e8944a10ad1cb2a0b9e294acde6f0668963e7af468a3d1020949f0653,0x2a07e567f07e9c04fff32fe7fff3b6e73a28b82210a5aa1a94e3006dd006540189c9f073a,0x6760bf0fdcbfaa237d160f4edb26c7fed0927d61059c3cd17260c05aa4cc0181cdf0904,0x7e5fb62832ef83fef4a6bd9d177240bc065c15541f52b60410731a1dd88c04e1b502018211f0b3e,0x3162768c5d3604cd9a81e3dfaf2303ee8694293fc089009f59fe32a2aca85aa8849e0201d1f0ebe,0x214d2521e52d684f6822314e5f3ab5504ffe56e78188c1f11f4,0x4ef8af94e1348689816f47f820f7222b1f895a4220901f123b,0x81b646e131cbbf6377cb4eafab467f128904868e41ec06c3f26b673174631c8018211f1287,0x1a7b454df18449eeb26e9d6edee0181d0c15c3]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound97 : YangTripleTransfer.Bounded 97 :=
  YangTripleTransfer.of_cert (a:=97) (d:=16) (src:=c97) (by decide +kernel)

private def c134 := YangPackets.read [0x26e401c588351e1a2ff7c93a1365705ab106612acaf6d7981470554848a80b82341e663f667f346d5d062ed842949f0004,0xd1e90ae64579fee137447213e7fda290e804377757531e13893ab7cec028daed9a49be9f04d79786b903a189f00ce,0x664748c6689897de88dec8c4424018a361813f2b4d47db07ff9c943994fc80c4c2c19d6036f0d39dd0cc1cd84bd08cc3103a9cdf01c4,0x1d6fe4f2fec6affb71c0414e872a8f814475d0557452d0b94b1a44e7b45a9e8942d420020419b7652be4353b5cc103a989f039a,0x1ed3237e928e54981de6c9af41281827f290983fa4811428a0756e5ac3e6b95553bed905521e72ae84994282f0986f7150b20429d1f04fc,0x482a95d4f91d30d961960860a77feacba200264bb8829a51600daab6ec640ceb1315fb28b4a94552334f1119b10d03a98df0794,0x71043fff930634f6b325307a6cc70f634c40e168e3194501e498bf597316b740538ab91c12bd2c09f0c2fc5bb26a65453803a98df0902,0x25faf260d40a8ed1cbd3f2e0700ea7a70c5ac8d5ea23c4434364e665220f4112f23bf9fa2b4be93fd6deb8dfac3a04218df0ac4,0x1427ee9d6087568250b40c059bb2684db1667c66df780765b30a267059c37b89c780c8252e60b7025470204495303a98df0c54,0x1b1421c5986681a04a0358aee7b4863963a5780e6f10e711aded274363295b5994ddf68037e18da8b2a003a949f0d83,0x9bdd004ad0792d38c6c6e96b488c79aeda87611882463adacfd1d0df50c4b9783596ed4e647243a905f0e1a,0x15d2787fb436c67639569c53288fd9232546ec9ad621533fad15fc2ab12fe5526288da9353853ee836610c58f054817c2d042a0df0e84,0x190a4c8659f68cb353a754810427d198a9c5bd7b9417c5c8a884d5fa4aa2cee45aa257642791ac3061033478504298df10da,0x880035025551ccb5279e3147d652d1bb63686765e27d710d3323035a295592a63cefb6070049c5c24b32bd86c1404298df120a,0x260e203dc4afc816b318c5bdfc6c7fce8fcdbb811c787510e3a1d23907492382645063876ff4fc68484e918a183a989f1348,0xd0d244b80c5d229dd60d6bca619ebc862eaea6aec2d19ddf523d64d2f0a2ea3254135a713180ed44b69ca03d303a98df144a,0x25290becc77154b76375c9e9e00b4bdadf90b2f3dcc53667f7e050cba856c22ebd72b6bb68bebb1ad227a472569503a18df159c]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound134 : YangTripleTransfer.Bounded 134 :=
  YangTripleTransfer.of_cert (a:=134) (d:=256) (src:=c134) (by decide +kernel)

private def c138 := YangPackets.read [0x580769e3cd76db13fb1d49581d94b4e96068cbf3454b6261d112d820949f0004,0x716139859c0ff3c602be7180ec47a940acb6b7a032403cd25a244d195319092850402018a11f00d8,0xf738d7d1297b8a3ae1484526b31c8c6400c40a14b80ccc913d30018949f0390,0x144556408b8c84c51a9f4d0509f8ace553977223d6504deaa0473e200fc7ec834c17ce3e60189d1f044a,0x394b81f118f2bfbc2501e57ce5b639b985070cc50305d419397802a9dcda4802098df07ab,0x1e3c56d2047ba043c6fcf2fb2f80010431ab67b95a41d5fdb4ff47e818189f095b,0x607f84cb5ccd30061a29223cbde28c44f12a0f9d0e0b223aa8c0b18209c9f0a66,0x460d6948d761f93ade17f5764b3c05a1aa0f0a0944ff057ec7610fd9fb2e3ae0201cdf0b70,0x1c71fd0cdcec7b4ff686e026fc08091345a423194f46d385f9fc8d1101818df0d8a,0x1477150497536965b7a1bbc4a51571296d80a7b2f274ce66de21fe020989f0f89,0x88872ba8878be6bf3181d6a45218a7cffa84266a5020e089c7a15aad14a592b02098df1070,0x107a0482e76234246505d8e8488e050b7e68ff8a2ef762a9cf7bc8f8995e58c20c0189cdf11f9,0x428f3df91f227cfb0cab1e9dd27322ae680bb01e613029913dfcf436e018949f13f1,0x32ec00a097887ec062d21c650fcfc4bf3d87c438878fdcb8b53e818149f14f9,0xaf5c769f61dca9ef6c5d84126fa7ebcf4d0247c0c01818d515c9]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound138 : YangTripleTransfer.Bounded 138 :=
  YangTripleTransfer.of_cert (a:=138) (d:=16) (src:=c138) (by decide +kernel)

private def c162 := YangPackets.read [0x54cbee70d7a2ef476352ad5b8c0244bb044c42e9154817ca64e4c67820949f0004,0x2a5de579c8ae46d5b058f27e75fabe4a8f8509c306f085418c8c22adb63a1913902098df00bc,0x2c0de8ae4c5831498a0f421ddfcb4f231239032c65a2f1fe0f3cffdb62ff018989f0296,0xb6247731646fcfa9cabffc98f0b7ce928154a47222208c1f03b6,0x253c79cf7e65fedb77790479bff8b09131de0cd9c838b0608bb201400ab8a8820989f03fb,0xa899842181a4aa9202229f28f60f1548859f6e23b2a94e56a95ca47d581558a0189d1f051c,0x16c76abfc2a19e56101c1f642041c09039724163b6a73feefa57aeb2a849ae650209cdf076f,0x36104add32fa3c411ab5bbfb778ccd6ff323e1c7bbd951ab08073e902af09ba4e42c66018a11f0947,0xb048dc0bdac050e73d998548bccfc86944fb570030c8ee46b8bcdee75cd084401898df0cae,0x3f33a8454d0a18ebaaf8455274f61a62a9e27f207c60b0345fca8f01fcc3fa8627eaa018251f0eaa,0x7280e2290bd8b62d5ae621f3c0981323ae88ee4ee1f33137c055120fa043c01898df1214,0x43c913ac7f7583ef4c206c03ed1afaa0028150bdcaf37a32f9bdca3224f3d3feca0189cdf139a,0xbf2e72da043c8099593b766b3168a6020990c1605]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound162 : YangTripleTransfer.Bounded 162 :=
  YangTripleTransfer.of_cert (a:=162) (d:=16) (src:=c162) (by decide +kernel)

private def c194 := YangPackets.read [0x34bd8a0c81b064d8ef68cab0ae5517488f682a29d38c76ed0a9818909f0004,0xa3f3eff49d5fc585b6a75d536009930190825763c348d4a8791da00b018989f00b5,0x121028268d6c32b2aafda021dd4e6040157e47963f88460c9fdd7cdbf7000e5820189cdf01dc,0x3145a12bcb2fff0fff39f5bff27458bb9473b0ea15cefd30983aa26463610018a09f03c7,0xb8e503fd6253556c0f4d5b3054e134ec59d0465e4643008191e4a7b02a1600189cdf0571,0x177dc42c2d73dbbf72923f94abe654bb534f48145118783fff06e1744cca361c30189cdf06e5,0x9d90f6cf017c2011ad72b074c5fa28e700630cb8669e2a3d5e6345394d3a02ccbcc0209d1f08cf,0xc28e509e64a9cd64649d4068056d680d79adba70faa7f1b072507a510b7460189cdf0b70,0xa9957e32b5164393d70c3cd1d82dbd3892c1bff271a324f3d309101814df0d3d,0x6b522de0875578f83a5fd03eaae8e6794fe2a5c5f547f00285fd95542c590c302020df0e47,0xc9f14b49c19fa6d79192f9e7f6396fb00e2a3f63fb96b88383c304c4f8a00181cdf1096,0x2dacf2fdf37f33675652164f664d3a7b293b076a60b2168eaad99c3989f6370181cdf1247,0x2f05049da120340af0718129ead713b0181562c363dcef6a84b9ad81c2d02094df1488,0xf39b361f112cd36cfe44afd509877b92b3400773a58250b0bdbb943018989f1597,0x51e0dbdf3b99107a0205037782fcc6ccf6d760020949516a8]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound194 : YangTripleTransfer.Bounded 194 :=
  YangTripleTransfer.of_cert (a:=194) (d:=16) (src:=c194) (by decide +kernel)

private def c268 := YangPackets.read [0xced2401ed61e618ba3857164d24ba32d8dfd30bad6bdab811f922740f283bc2a6034c4ae60132863450703a18df0015,0x162f65bf34766629f4daa5233ce038c495ba400b1581609a1ad1012f212e9264aa640d404a90556a7203218df0186,0x79dab269574620085b34dc0a13cec2f4020013b19a33b7f973443100a0a35a50684188c68648337b6534299319930220321d1f0315,0x3dfe4a05455c898b303585775f2b8af6baa9f3fb7cae12afea721157da613b7168ea683e458595ec1c6455571640319d1f05e9,0x830b74da32f29e1204c6845c16b86bec401b19bab7eb6519d9a539b7a22ffaa5478cedc6c12443aa83a189f08b3,0x980b2b213ac2d6158be44e08d73dc50d656e9a09981c0add73693e08cc0fecf29e2a18a6722859105c80b0321cdf098d,0x2dff020b664287e151c89ad079eb166c8cb243f8277124d1807688602b5c4bdaec564fbfb33903a145f0b05,0x6c01c2ab7fadf2e20e4c931fd9c97907463d988c2646501b91a121b14e6ef4041b9a3342032105f0bb5,0x50501f21038e5c0a5765fb92ba7ba9f37fec1fe8af2ccd1f05be2da488540d0285253684938181207030181c0321cdf0c31,0x707d390f0a59756c9cba4ed1bdfff2e38749dc619ae640e5e0c7307e4c95e12aae2c2b783a5f212032149f0de0,0x50bb06746096aae3475a8714f6da2c7f65b2e784e39d7e51145c7bd423cc736ffdbc237f29cd0560319c9f0ee7,0xeeb2cc01216c7915e1e2421678d31ea01e2234d2295ab0a8aa3cb3539425ffc987f9b5ec0413472df03a189f1073,0x85d6bb8c5b02d06131fc4049d0bf5f01463a8ef67711fd3ccfea6d8422b8028bdfd7a8832105f1172,0x8485b781d58a4b231ba4c7b6ec4390f35a374379f23628a40b783507e84fe87a461409f024e42e554768003a18df1202,0x2d7a2e7f54a106045194f28854f450e0f41c05d4f84f5dbc7fab3fe5a1da79aa5cb7ab2cfe985b9032185f1361,0xe0f1395c714f8ad5785d8793d5c74c0fd3fff9a43204bd404fa9dc78e159c0d0c1df34fc4d849ec103194df143d,0x1dccc1974c948b58713fa92d9e2c3640b86879adfdba0b71536db08032ea6e81a140cd0e4317350cfe636920370321cdf1575]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound268 : YangTripleTransfer.Bounded 268 :=
  YangTripleTransfer.of_cert (a:=268) (d:=128) (src:=c268) (by decide +kernel)

private def c276 := YangPackets.read [0xa172044d17894ec78d0f5ae8f191c3144549d182860e215862ab4edca749bd49934102118df0024,0x1334a9c02e362c39532c8e2ba4c7157c3c81c486b310ec56b563d955787e9fb821149f016b,0x9c19f0abae312434b7c5168056ff1630e61f88409094adf89554780630ee9b6449fc695a02118df0243,0x162fce2bb25f8e9e38f02881c0140083883e1c98d896a160a3b72b15bacd65c04489042219be20211d1f0454,0x9ef38b69f99f9602241c5a2ca6020ba81c740fc260e8865c5b72f0ffc4e4bc254f14f82fadb10291cdf06ff,0x18444f60558f0a17034f2a0c9c5691e241eba89069b7f69604cd8128922f149a401fff2d74a0291d1f090c,0x53d02d03b2ce67c361c861dd0be5b44e1b8fca3dc0f6cd0db054859dd576e5677d102098df0b25,0x6f004a1b4a05b6c33b3cc96c1424219b9e74300a038b2a88adca04941272de27f63502918df0cce,0xc43798526068d5731be48da062e02efa49ad0169056d0379c2d98c29105f0df7,0x1150e55986e46e271655309ce58f51b75ad189d619490119d4b98e54210c5f0e57,0x46a9471a92d9e74b858e93707a43425981b09101d44803274382f8d4071ac808aa60189d1f0ed3,0x44437066f4d8168be6e6dd6e6d9636cc699f87bf4dcab72b54fe30e80de43659d725a8702098df10fc,0x4019740dcc69eb4025a0a17d19e0cb5cdef2988a970b4b251d4bdb14e36021149f12cd,0x7b5e571018e7637003a22e0dbb2c1c2caafb43a30e57d77dbf820d39e5ee2f23002098df138e,0xfe5443ade7aacc8300e1d8060fb08fe9c8724217a47904628085a00aaa78954b8118b92643c180291d1f14b9,0x161884001752]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound276 : YangTripleTransfer.Bounded 276 :=
  YangTripleTransfer.of_cert (a:=276) (d:=32) (src:=c276) (by decide +kernel)

private def c324 := YangPackets.read [0x5ca39c6ecd7a97cc81754a97617974430c470d7822146b1c4b0185e68501898df0015,0x168e5d23b271dec2b995660a113484e3022476c196a54c7a66b6dfe68818989f0145,0xcbf2af50d9989777c649080e2769ed8675526b2fcf0270799f1376e272cd01140b71f8a00189d1f021f,0xafab27817207dd689d2ff400fa1381e36fb89e55b6d04b78b08f0157f6080223810209cdf0573,0x5c8f01d528fa940f43fe9c40640008c87108bb2f52aa9023b94e33dc2e5719011906c0209d1f076d,0x1ed5162cd0c478b436db27eb7269e2062b9184cb05431c5602a38ae8248c4845504a0c0209d1f0950,0x1639c4d2cfdde751a37a942fe041e42d969025e7e90023213895438290a7389710189cdf0b8f,0x32030b98798482865807480e8f2d378d27af074505ad7ec881b74196008cd2301898df0d70,0x4c4548210106848b2a03d395b6dac47f30561948770b94da80209c3e265be369a20018a11f0eb8,0xfa99271b349fb8e0ab8bf265b91800a107b89e69725057a818cffc201818df1185,0x8651f4e0c6ac33cc9820746bc2a3cd3ec1105cd5548f258487f90923818989f12af,0x24e3f53bbc1f928054a7ce54d9abfcef3969202f36c7894b9aec170922d40c600189cdf136a,0xbaf407176adefa050311d95916386aeed752f4e11905e02099151574]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound324 : YangTripleTransfer.Bounded 324 :=
  YangTripleTransfer.of_cert (a:=324) (d:=16) (src:=c324) (by decide +kernel)

private def c388 := YangPackets.read [0x1c4d82852dcb865342c9b254f47db6b9ee31f41581fd03ba6ea3270efba628f1c934f1c62c92706f250299cdf0015,0x4e299b7f61f019b9ceb898faa0d5440e1909344febe061846aa148681611d118991d11c031989f01b4,0x666a0ca15282ad550c2a7270d3ce1226d96aab5db565e331b741124e6d409f3b724661b31c451a7cf72029991f02b9,0x625d026d82d079387f3ed8ddadf21d6bdc6e3605c2cdbd2d53841a53f6e44ae5f5487d0569b14c820291d1f0517,0x841c304c4bc6e3a1b0dc421b73933f04943aba5a286105e1f1fe8b6dfe0dc95459fc21846fff4829989f0798,0x7476a8a8b7dd3de402d8614fac2b484ad3c4758498005113e3da6f877dbbdb0dd0471ec0f0f5a831949f08ab,0x5e9920e30400c978c48add09212a3153263378cdf5bc0ad11420f548d61ddcf26883ada5e4bbc889d560299d1f09a3,0x4f38db1341a0178fc8a17b9ba1a8d6e3065df6ad74717fa565b21017495e1030b14bcadcb0c0ca00299cdf0bd9,0x6c256c2a8e66b85710227dc8470e40453426318d5caa9bc6edad477b905bab0ee5dd6829909f0dc0,0x26853ab9e1e0875efcd54ff887e61fdde25b9fea394adbd6f14e2719b2fadfcbf6a8041e37c920c10291cdf0e78,0xca9b04bf7e02077dc4b621702718da1226508ee2e1d6188e7692fe880ee82d7c03639f53fae6503198df108d,0xb4316eea823f18a6287036597706a2227d23fccfc920ecd2768f00a14467e6fa5d27a0db41829949f1217,0x303894a30afbd707f1261d8e340819b1d621b1027277590cbc5603f33144e173d029189f1335,0x9e7fe24afc8323c0f83d19687269ef5cb3ea8f8d13cce36ffea7f2ad0ea5dacbe30e2ce029189f1401,0x409c17de1959a92e1cf92ad874e5beb9b1e0c2c149026548037e20d944a1aa39891bc12f5744602998df152d,0x1dc5bc59633e743e652d500319907169e]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound388 : YangTripleTransfer.Bounded 388 :=
  YangTripleTransfer.of_cert (a:=388) (d:=64) (src:=c388) (by decide +kernel)

private def c536 := YangPackets.read [0x172531d7a842636197a809629122f1284e643ca1720ff90e482dd8d9b12f8dbcc11b7c68bc90291cdf0004,0x18c1dcbb1cac6536281af8f805fd31ca4d8bab205e38f9802a4f6e3d865953f02098df01e3,0x2179a861439c28d12f9e16c41b5c057492016167b5c10c58e6aab224aef81dce4c50d0dfce6e60211d1f0329,0x1bc4c9f2838008061a450223deca1b3442884f4bc5582e23e5038234728adf05887710483ac4a0291d1f05dd,0xab16a7a347e335bc4210f0fbe7fa29de5b8e2916a290ce3ed7182c67224328492149a7a2102918df0874,0x271ca55324a5101cf4ba680182cac1eba1987e6190cc846887e60242f1f7983ac27f181402118df0a16,0x1a5b189b1248ebf0c074c40467fb18388480434438491e8b385dad3114b738cf45e63102118df0bc8,0x143b525e284a910b995323edbfb9e249f84d61108692840e98bc656ab7ebc8302098df0da8,0x85ec6d0424862d4b0a406158acac1f211a61efb060f649d769ca4fabd821109f0eb3,0xc3d5ec212056b3faeeca8e3026854238644dc1c859210b4a7ec292a88351021189f0f5f,0x329e95e69134628d450d8191095a801503e9140aedc868f431c48673c38829109f1027,0x481871a410c308e506c516028a20de12318a83f9580233443d5a964f052a7af22c078b26a0291d1f10c1,0xb4099b39e217bec1931e8c67bb868d48c6455e1868fa07df87fdbffa2c774f5820989f12ff,0xa5ecfcf280dffcda4fad7dc94889f261307dfa62755c27d248cdec20905f13fc,0x25fda24ccaa721c3fcfc9dc9d59af08e0d5cbbbfd863bee2e7a88f56b12bc4f020989f1476,0x1a817fc2584de7fe907a5d4bf9b640136d06a1913958640913e07cb276590514cde1888a024b524029291f159a,0x262104001bd3]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound536 : YangTripleTransfer.Bounded 536 :=
  YangTripleTransfer.of_cert (a:=536) (d:=32) (src:=c536) (by decide +kernel)

private def c552 := YangPackets.read [0x14e0f6b1765def98f42f6d16b92c7d7fa2d08cc1594cc595ae416b2dd49c9cb39401898df0004,0x1a4b61c00085020580b8f6dcc09df4873492f922c50fe01910adc03898c9190770189cdf01e3,0x8bf43bbd57c6bec7a87f38d283cd6a858f69336e30a14789b51f616061214ce390209cdf0381,0x81f9ab5460a2a8a44170605c301058012f5ea2fe662af8f98afb40453ddfaeec22510a20209d1f0549,0x8a7fa25d78502c43c04b5a693d6612004e605b92a872d58e52486e8b5899b902094df081b,0x1985fffdfe540760c11c2f2b266b4169aeb10c5fa9cff7c68f97bc9c651d601818df096c,0x16301db4a2f5fef72c1d9232e47be65451d31aba668b4c8949a4c9833663fb486462ca20189d1f0b39,0x5607e0e2d02eefcfb6806ab016de58937aec30f1f2a372e8065a5bfbff640181cdf0e5f,0x21601bc0e11460f7e43cb00677b34660e1ece433e8fddff6e02749613818949f103f,0x23f6f45821c98f7a330824b4a440a94fb9444f15733268ca5bb544820949f1145,0x393855c8d89c4442c79a8ddcff3af3c4987ef8b77efd05bad302def0842311100701898df1202,0x68f24824cbcdd260c7b4bda4c249132098e0f88e0f382181d2cd3e01018df13e6,0x2fd93fe0d698b57cb432c472fe17c2aff36894676e528951b485de6102d3cf3e2f601218a020a8df151d,0xa1084001ac6]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound552 : YangTripleTransfer.Bounded 552 :=
  YangTripleTransfer.of_cert (a:=552) (d:=16) (src:=c552) (by decide +kernel)

private def c131 := YangPackets.read [0xa808cb89b6022ac30a0519e250645531aef0eb562e1466708052c5eee129bed83fd029989f0005,0x2b0e7b13a837e19ff5f346f16eb927c6b857cb7fcd1b7ff666e57324e318c1f00bb,0xcc1f59f577177fb532e4fe1a40ebfa0f4458933260857a31af30a232a4c2d39351572c831989f010f,0x647002abaae37f2fb8b353542360a545fb34277dda8c9e253081923ced0fe5e738a12e8a91a4cd0299cdf01f9,0x42e79bfc38279857f02a37f0ebe9cffac5b8e2cb65bc4d42cb48c35c95ca4460c0720335d90509ac580299cdf03a6,0x45f1562c123839ab33440bd406aed66aa235ab70118eb350690290ce9b8d24928d74506902998df059b,0xc1df1831e95fb22092c4373091db440b159855f9fb36ef40ca43f15f71c7f5f5883a209fa7e43b02918df06d3,0x52641f433e11eea158b3a11dad52ab71b45ab16e80759cc4b963a765bd07ede648567d487e5831949f087d,0xb053578a41963a5d1fe3888aaa636f9a11885a93b679570e368b0827949e3535d00524e029989f0974,0x20f337252b8bfda7edf9a7b855384024860dae1f5e63512d93943146e112a15aec2e9495e0319c9f0a6a,0x2454c5002296e1bc4d3b65e67eb816c8abb3f0d7f358bc4c6720eb2e8b9f67cb6661310d02918df0b8f,0x197f2c7f90587f935f91fd7f2255cfe3daaf6fdaf568f0de0f840a22af028750e278d56339c6e8291c9f0cc6,0x49155af82606c9b1285d1cf14e325fb9e8024714e40a89480cada08cc8b812804084ebb0c4d3893eaf40319d1f0e8a,0x131e56a50e98c359b95f2027b2c184af1aa2dda2b21e0269037be0da8ff1bf1cdea47a5bb5b88a02998df10df,0xb14a53610c12a5170383673c825b70c895c4415680e5982b91b37083c5454a79c224aaac44a010aa029991f12a2,0x41f0f77c9ea610940010c3a8ad0430ee28b969b92abd614950187ce743d5d2ddf466a3119a202998df14c3,0x4b8110480d2b401377a22bc6100a3bf1880299d0d161e]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound131 : YangTripleTransfer.Bounded 131 :=
  YangTripleTransfer.of_cert (a:=131) (d:=64) (src:=c131) (by decide +kernel)

private def c133 := YangPackets.read [0x1224b320688211532b389898fb8a0dc4cbc4453943b51cfc8c88a53ac8526ee25296775cd02998df0006,0xc018284aec120eb30d1d08906566167793c9093db3d95a7e98d230d08924f6a42b721829949f0128,0xce37cd1f93900ef86d5161da9e2c30883cb5b63cd1050db6a78176be4298c1f01ce,0x76946d44bfa894fc62782cea3e4b7983f25e580d919f481fdb82ce6c818198320024345450319c9f021a,0x52b02e81a96d35c0cb9025479851842a01be8303e5e0da7c2e44b0893587674d493088be17b19b036980319d1f0338,0x14b735bcb7bfc2f1b84ef79a11d042d06ba9d48aba9a7721818708dba38a7315ca4300540299c9f05d4,0xeff01c4d38e1723cbb085bc31c5f0baa00e1a7cf885f4c8d104b21c37d25a34070c5c7a53bfe0291cdf0713,0x42d7415b3b551e82aa493c383c54dc09f7442c5518aa6ee331392d337bdbfe30a5b8a829989f089d,0x6482a10cec4f9ead55402d3ba72d4f197f9985bf0e56e42855087a174da210e58a1094c8a8a90b6a02998df0967,0x199921543e90106680a917ec4b0c277344f9b89f04ad44416c338a874159af08d19d7d029949f0b3e,0x19c545eaa71f6623a1a9fd3a5243f7a6027428b7f63feec27300b7cda66149a2e13f28d6a4409ab560319cdf0c23,0x275f0dce38f747ec57f0a340829be13f34d8ed996155ff971e98ab111c9a9a849f128cdde770cdf15b2029a0df0e0f,0x118207999a28997af451993984c3851b60b6f2155f9a924923a9d546cbd892a0004b081cdfd02998df10ba,0x270934dfe4c4f869bf6af81d0eefc328b4c35506c1a4b313166b076ebf145508b3907a55e029949f1205,0x67afe94ae35ae6e089393d86886008dd6501a5df941a10e2f11d551bdc9199b90fa30ac9a3acb602998df1316,0x600265cc7f07e6912f604525e2b7a49a699c4c141583005ce0c3de7fb252456efa8ad9877da1802998df1490,0x6cb3cbbe6937a3f96c19c17d48ccbd20e14029190d1629]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound133 : YangTripleTransfer.Bounded 133 :=
  YangTripleTransfer.of_cert (a:=133) (d:=64) (src:=c133) (by decide +kernel)

private def c137 := YangPackets.read [0xb184e8d466312c9bc2328638fafe75a189999eab8d7e5c8dcfe1ca7391c818989f0004,0x80d32948d48678f1fc0fcfa818f31f1e395b5865226a7883743cc09730b04330dc501898df0121,0x5abd23a6e4ac6aeb3e13c27988c1eb49fb5d3c60739002b26ee21a10e2102d90505740189d1f02d2,0x148f849fe07ec5fcaf252b016246a4331348665c201754128500847cb81d1e6400189cdf05b8,0xa33211706b73c0e78603c8f03153c0540e46029a14b32a5a165a713c0f94f0002098df0788,0x10b252d5e1a3a34511e56fcc205a9a9ae3fd5067b38e24dcf698e54a1313cb02098df0920,0x315790ea472cf3981060a3d232b1f5c98962acf9652b9d6e503a018949f0a90,0x11929caad7e8e8a82217339ac53560e38b00e477565f3e31f818149f0b66,0xf400e9011e1f332d8f7f1189d422dde2ec4fdec332c14c918c4b199038167c088018251f0c21,0x49b5190a28cb43c2d806dd98a28b0d722297143caa4a91fbd96018949f0eef,0x3a18981189a847a02288b4525becb778ba6efc606c01b5019ef7ea3aaa468200181d1f0faa,0x1c6a59d1a32a85949537287e04003226e46d1fff9f4bba1e4c0c981104cc2c80181d1f1220,0x37ca35f28143cc7068f01cf16185ba306e15ac8b24fc8c703a43aede020949f141a,0x1af3913366026471fa974346fafac46884070229172a8d121d244609535270346e0189d1f1528]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound137 : YangTripleTransfer.Bounded 137 :=
  YangTripleTransfer.of_cert (a:=137) (d:=16) (src:=c137) (by decide +kernel)

private def c145 := YangPackets.read [0x5c90e13b1088c58495c044687312a41579d8d51a547be200768e4375cc101898df0005,0x2a918341b4b9281be4371566a1471ac1a4e57028650b28682c477c0f3cf4801898df0140,0x53a0b6651d1049b004b70742c3a05c47b9130823ccf818905f029f,0x65fcd1fe6dff9a1feabc57c83f8523fd7cb24cf1e380a010e0a9c77f032948189c5f02fa,0x80d0b48407901d503cc85fb524fb289a3141695b0483aa59c3a02c1e42a101898df04e2,0x317ea5f58b14ab359cf881949734020200a8c579ff053bfd0bfd8e8c2f8132f400189cdf05fd,0x19f96ffa0c1878d676da0e806a1e3c43168ab70540262c03cdce8de7020989f0823,0x16e43bdabf13cf27fb1ab64eea1cc28ae1c896860902543a040662835400430189cdf0900,0x2600d0862b698c4e7d9704f5781f001e366ae54b9d30e4a6b323064771a6f6601898df0aad,0x45fef0ffb668f5872b4a2f482b30e9f20c30ce4ff1c817a58804c23a0fe7e0181cdf0c6e,0x41a988212aa3c50ef049667d24e6562f65d41bac0a294063fb5e63c9c8601898df0e23,0xeb92514ac61e7ab4a02802916a84a19277c42ff467f0a6ab6ecd1ff9a5ff04552c6018a0df0fb9,0x288831e3d8ae25357a07156a8fcc36d8196b7e01865331614522055fe667f123730189cdf12b4,0x120079051448ad056684a6b51eba25c94490356e1e6530b4cd4cd751e0831ba540209d1f14e4,0xfbb90101082170d]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound145 : YangTripleTransfer.Bounded 145 :=
  YangTripleTransfer.of_cert (a:=145) (d:=16) (src:=c145) (by decide +kernel)

private def c161 := YangPackets.read [0xc45e24039a86187b171cd5a6bee2012c7d4cf59b3f7379fef5bb810189f0010,0x7001d466e71a3c5871761cf34a5ab99fa93d9dbb116859bdf76e167cf01818df012f,0x213f68ae6e10fdb3794707f073fc982797e4391dd1893712ff673018189f02dc,0x1092fb6d4a94781e13c89fd87a04000dfa8a7e92cd2241d18296d55a30101cdf03ff,0x23f26aec60e85a6c96bfb1aa0ab27724b62c0814344f807a6b64069950101cdf05a7,0x90b569fbe90bc92762093932ea781dad23176915e1f9baca23c0685901818df078b,0x5b856581856475e71444c21142759935cf41bcef929f615709b9c843009280181d1f0941,0x30136a687ca1a8ae74a68d896ded5dfd0f3195163765aa7a8b7a6ea0dce3618010211f0c2d,0x21005410c104120f000415faecc9c2e83abcdc4b132351f63f1067f20101d1f0f99,0x51e202580a7dc3b6a4032d3f5d62aa80df049027a4863c9208f1518c00181d1f122f,0xe09bc391c0eec90c98a483592a7c324d1e95a50384f32b8861cc88c01a0101d1f144d,0x7ac01019011710]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound161 : YangTripleTransfer.Bounded 161 :=
  YangTripleTransfer.of_cert (a:=161) (d:=8) (src:=c161) (by decide +kernel)

private def c193 := YangPackets.read [0x10648428ce04012562a38c770d189e8fac325b7a5589c6e88345501814df0020,0x1d31d44494975da011db1ff8209b590033f5c9d9cf7b87f4983151a30101cdf012c,0x80aa49902430448a1060ed51bec0ff01021aeca4445459a992407bd14ca6a010211f02fd,0xd0da55344cc464d8970ba29ce1345e3fc5021fd010145f05a3,0x77685e94dc8f9df93617f61068c2c90aca2240912248828e03cc90101cdf0616,0x182082da9f56a07cd5fec727938a37f03eee4f34403837067d257ba12040181cdf0782,0x3cae42ac7ae18ca6dbdc08025d02560e800a9254638497315a172d44b80101d1f093f,0x18f004380fec3954a89442a1eb14f845642093642f702d865f48459475d4010211f0bb3,0xcf441335197110a0c4061b6d4bf7b33d26f6ff458065a21cb81d740a306e0010211f0ee7,0x1e991c212bc0a0fb62bcc5a508fa43d1332c35dab84452638e09530080101d1f125a,0x652c0801ee80461328f09ec971809fbdd90132cb08a4e0b8ee201018df14e5,0x176da0d92621a0d357744faca215dfe8530101cd2161e]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound193 : YangTripleTransfer.Bounded 193 :=
  YangTripleTransfer.of_cert (a:=193) (d:=8) (src:=c193) (by decide +kernel)

private def c262 := YangPackets.read [0x11030e8c9fb8bda1fe51e45606c758d4042c8f43502141104b5201d61d0d3bfd0797356a4d13bb9a7eabe910b9f551e843149f0014,0x2d438348aa0a4e3643bb8d64982a9b2788d7f98d8c3ec0d41208d0f026252e1ed677b92912f56ed40617cbfe109b875843189f00e7,0x3c4a1dc0564aac66505b65517a0900e32cfe47585a5230da2edff5d98ab584c115a131e54ef2e8aeb6254c941de94ae103a660431cdf01e3,0x1d319a01ada0e2abbcc3fd70f51e30c5b68ee32141d068ad84060a42a8c2f016c74025df4dce449a44a2150d1ff265a120431c9f03ab,0x820f00eb59860d82cbc59ce2a41af4390aebe82382ea50026f042b221d089bc2d4187da3368a3aaacc1b8c95930e1b79dbb8d236a0431d1f04f0,0x3f49f3f316d390fdbe85a140eec4aed022c5915f84b320e260248e2a800d314f93c6ead37ba2745491572268efc45a2f3c15174413ef92e04b1d1f072b,0x1fb0d583932663ba5b8163c6f990b0672353df2c4dbe685fa4f7348eb8a2e9b55a3123e3a7e9af20c57698a8653020cb02d23d04b18df094c,0x1630e01652d77d927b65fa055981037c40be1052e8e608ca79c883c91727d10c42af3901ce0c7d54e9a11d982c8b95211bbc104b18df0ad8,0x507ea1bb1d8a528c926bd23a49da3eb2c8c1079ee2ee7f44c067bf84c5c5f4ac60354b96b22939cf5273f883242139e9043149f0c75,0x5211e7403eced35aa8360d0e02138d85c0217b12280d9037dd27c56c80d7ed616406f710e9bc10241c51f007494bcef84b149f0d72,0x1d3bfae311ee0191d3a6621fe55202d83bd82da5e3b13949d84a877f08a399c649c71427c4ca93c196cc4971a197043145f0e1f,0xd01acfb111fd8b39f8e02f4289818c4382807cfb9acbc811403137dc9e9bfe2063bbfc1affa60c47881c8e46e0ed8dd5b13d33c0431cdf0ea3,0x1a0bc46302d1ed37a5bb112b2e6e0fbc5dc02b20f857829a0525b4e1ef7060a4a337f696d5f292c165d959247840210984ad04318df10d7,0x742ea17754d8faa7862563427e438bacce9eaf0a66bd7076869c2f1fd9d1dd96c88715dc28c23019e83bd219da86cf4c704b149f123c,0x2d871c081bc006dd545bfe0f5763062a0872a15ceba804dcff39e552d014cc6027eb74d12504c4534d708ca27090932836f1204318df1341,0x11c505319bb88a95dc98b387c2b37592440e4be964591ad42b4dd0c2216c1022bdc4da6a9536090589a36c7b22738ea4bd8300a1a0431d1f14c1,0x3afafb8e8e61b777f0349eff7ff6e4fedf39924a877cca8c4b58cf6c9c042a54e16be]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound262 : YangTripleTransfer.Bounded 262 :=
  YangTripleTransfer.of_cert (a:=262) (d:=512) (src:=c262) (by decide +kernel)

private def c266 := YangPackets.read [0x2bbbd50cd143118daec7a14344a721e5e518e5dbcae4c5ff315ed2f47bb4c089147aac8d54083a149f0014,0x270a3048a332041c73a4fa1ff11f10e2420c66529d0e94e9dcd5018a46a4ae55024a4245690c4b4508f603a1cdf00c7,0x254cd345882bdae91b6e120bb88fa9955c8de2488b5e8e9c990325a7f6e27f0618b3e458778aba00d92f6aba3b680321cdf0205,0x579598421a6a546046d428ba730d45ae47faa2422253d8811eb8de7785f80a697613e48bc207a52ea621015d81e03a1d1f0405,0x39040450d1b3334cfa0402404d30102f770ffb7576628a420ee579b3ad69bd70a73fd7b07a2ed746ef7fe0b0ebcf03a1cdf0667,0xd25672ea4932da82b76427c1df8c0a6d6703c97ffc851ddfcd42d07cff10bc1422adc57ce61092174583a189f0896,0x11bea49013899b461e0ad774f2d1da4786c10db77e557f54cb4d8ea0dac5e892d1e1c710635882a83a189f097f,0x1d54cd4671a1bad8d4a32979883f946c7602f6355854d74958f81a956f6d51b44a29a7020832149f0a65,0x665490629ee81e723c9094abf7a0d285a616a8a772b8c23004d03792723c7e0ea7ed452f75ff497423f0319cdf0b05,0x251e0634690a453430768733ee8c1082e22c58b903d0c9ba1c01069c89d8066275293a49d920179f8a1203a18df0ccf,0x80df6c04386656a61b22420b2212f3a5f4f6b69ff6f3d5f297696aedd2dca34f019fd5803c6e664241e310319cdf0e2e,0x139aca2b450437761a912d92447436bdae54027c092d903bd3fb7308756748ae51ed72fa57032109f0fe5,0x15cfc1c629830e59716d4bb4eeb3bf75444b8f2c788050b223b611b2936809e5800184d1c82684b48ac1503a18df1094,0x4852444d05b1a8c06f9ed8cb976ffb2afb52e5dfad0b1cb968194e73b5f677107e201c188a81c79c21ff03998df11ef,0xc4603480581a0f2da60632643a687b1006caf56c02500493071a7570941a11d70079a140f5eb1bc0a03218df1399,0x1af8cd2a0b112c2e8ba4f722960614c85e71d258af3e21825420db9a9bf95b311a0adc591028d06151c03218df149f,0x9e1f4c09f555fcbaccfa6f449fe8a07180b18d904a5042c352a835060da04b088503a1cd715cb]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound266 : YangTripleTransfer.Bounded 266 :=
  YangTripleTransfer.of_cert (a:=266) (d:=128) (src:=c266) (by decide +kernel)

private def c274 := YangPackets.read [0x12c10cc5e4b6a86662a233ac0a1b5d872e70f2821d33ab2219ac8818909f0014,0x5a7285091e73d4d3dacd3caf609503d69746ab0588e402069843015342e5f9d02098df00be,0x17112e9e2ba753847861b360d669b310198076108dc4024a8247f3b50bcac6bc0189cdf0211,0x1cd49560458727ebb07e799fff3be215ef8d0b6c5aac01c3c00691c00dc818a01898df03ac,0xa3da3631427d50f8562c1ef9e8f10d548c26f323aeb8c74d3d04ec7dc30765d012200209d1f0552,0x5d15f2846331c324e942ff107f17dd38ea7f9a7d730609d366d11792a1a97f020989f087a,0xc7887c94bb64ffb1023a702c102329931894356a0128143d933d138829480122e020a11f098e,0xab4d067439626f28d40c32009bdae947a6bdae92d5aaeff179b2644818949f0c67,0x4c5fb2471356f223809c8ee9347ee7011e62a06471d44a0d1584a1018949f0d4d,0x27eda3b5bcf5872ef48cec42e1f6d58786aa20a1a832fa821487818149f0e2b,0x8a719596090012000648e504f16c1c89e498a72e039e83feeac8bf17c867730189cdf0ef2,0x3c0897b914536b5c310c419e44132477fee3becadc040c930d4e454418e00181d1f109a,0x34b6b8c008f584c46861975d6c196688818c79eabae09821c468614051ec070937a0189d1f12fb,0x5c6e0deaca000f0d23a28441dd005b9319736f496a132c61dab80189917153f]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound274 : YangTripleTransfer.Bounded 274 :=
  YangTripleTransfer.of_cert (a:=274) (d:=16) (src:=c274) (by decide +kernel)

private def c290 := YangPackets.read [0x26c370a23175316a5700ad606409640cb702f78898ed6f6602f42136421f3821149f0014,0x3cc67e317f1a3f818b617560acc0c40022e199b580b0c48198b8d86e29c2f15e6d821189f00b2,0x16593920db432a1a425327654181b78a74c3d47b5acafa954ff3b1b8ce04a7541b1345b0211cdf01c2,0x404e8a8ba9d16171884c322d7115cb232757c2efd64716410b7c1e821105f0382,0xddccc65f3aa7fe1f7be929bf81f35ffb40a2721cd454eee8e842e668a1c183a01c6d2829189f03f2,0xb74a40067685002d7f75d4c5aec221152aa931650ca26a5414b44ba26e2c2c5344f0d68e5a021191f0529,0x2d2781258ac93a3d8f16c5bba126e61cf50f25e2aa50b8080d0cdf5e24801b829c37202118df0722,0x80ebbb539d23992ba54da503284890bf7f6a944774dc54e1ff2416578f4f02f4829189f08ad,0x2e44d23a1f8f47d60610b02244de65fec435621000adc0f3551e9fc02700955d1c00eb42a14ca000211d1f0994,0xba753c2b47969a4c7902d3ae5dce6a204009ca7b64b20b4510c5266a7ef0a8a4485002118df0cbb,0x65b00ef4d5b8c86d7f500938eefd79f9e59bfc974835111c32626eaa816601a90704b2f20291cdf0e23,0x22a75965f761645b258a89b3429005f834560ff5d38affe47a8c97e12255423a828f43bdc0211cdf1036,0x8eb5aaa6a37e1ee595373caf8f1f2f65e87420ba08653203beaec7057f409b9a02094df1242,0x4694fd63d60a27f5e325238ca175336a97ad90755355cc58dcfe2b3c3886810860615116800211cdf1385,0x904e23c1edca03844912bd325fd5be209555120f52029211015aa]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound290 : YangTripleTransfer.Bounded 290 :=
  YangTripleTransfer.of_cert (a:=290) (d:=32) (src:=c290) (by decide +kernel)

private def c322 := YangPackets.read [0x5071208c65e4676ebdc8b89e152d958274e3fbfd54885f74a3bd102bc818949f0002,0x168f5c6727f217efa0877522400182e65a9c1b7f9b1952b974ba30bdc6a0258060189cdf00f0,0xf0a18391036d83ab1709b3b415504a53dedc2ca81ce910f7388836b3f5be3601898df02dc,0x85e0c4e2eb4f3489659fd0826c110205010786c4c8e3f37983ff7827f617d2421020a0df0424,0x1d7f3d3fac860ee2a4b7777e0de4c048506178d10beac7e26001d0061d23aa302098df061d,0x1ac403591c0fc9e46ce99a679000d457c3db046970e06bf43cb743df3f9ec293750209cdf077a,0x133c17b816c9c5dd0146dea7ca5fecd6cc3c71a054e023c52a47164c86b2860189cdf095b,0x1614d292298021411cb71b000170762eaec0d8b43d9703d1555a80374a6a729c10018991f0b0c,0xb1cf93c3255943cfc0388da9841e0c8490872ca1a0d960fc2a787e4d9b8a552471140189d1f0d4d,0xfb3f1342067c291bf57e3c5f1ac08ba0bcd7a9053244d188bb0024e71a0dfeb98460181d1f0f84,0x5e6c468a5fa0a5ff9c3222e15133da8284bb6c9442d405f135a00b871885b29f6009d46020a11f1205,0x7622dfd89fe815d46c367e1430c5f2a0888ac36cb5ecb394845369ebcb413efc840209cdf14ce,0xa4d8e2afc6398c8b65f5553ed01898cd16bd]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound322 : YangTripleTransfer.Bounded 322 :=
  YangTripleTransfer.of_cert (a:=322) (d:=16) (src:=c322) (by decide +kernel)

private def c386 := YangPackets.read [0x2831fcc3db126a66f8fddbdf307f2e8784f4217d23e86ed68ce596fb7420985f0004,0x321cf7fa09fbc31cf7a48a989444fa5e2df24ae243aa408b63e864845533580e238208d2020a11f00c4,0x16bc89d242750a3eaca7edeba58641b1032640a23e710f60a83c9d7fe9f3820989f034e,0xf608edafd3c7512e747b0c65881c6d701e2ddc6735531eb6e006ccc5e84c51f84e71c420209d1f0445,0xac48d2f952f8503e3cef2d03e1b4a8d9d2c21c42be0bcfce07088f6c6e380c783fc0209cdf0749,0x59e53ec289098b440f1406c4389a1d38220b0bf291020045fc47ef92381ebfa02098df08c2,0x8018e1a403d649da4bd257acc92319859c5756f8c3e3a4d61a7926974b200500ca0189d1f0a0e,0x125af986840814eff5399119ae0008e257a4058a4e70c17037e4a06aa2d7b030189cdf0c91,0x297f27c81e1b4ce69f9a7e8df7f9e7f7293c6e83d10ea05a14450c0492600c121250189cdf0e2b,0x2e481990711ea58901e31948aeeb682cacf35aafe81f229394cdde45ea575e9e20bc20209d1f1084,0x9329b20a1ff02e6c2040ea578401a71275d9419879f77f3192d8a0a0523294fb8d0189cdf1348,0x53685d0c4e0416012b31200e1c8cbde37ca3989626025b96acd02db7ab0043880189d1f1546]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound386 : YangTripleTransfer.Bounded 386 :=
  YangTripleTransfer.of_cert (a:=386) (d:=16) (src:=c386) (by decide +kernel)

private def c524 := YangPackets.read [0x41ca50b24cb02576e5c7f105a762d7029b18b2ebdf67f9ff6b8c3c75772c200e7345c902918df0004,0x537fad076fdb7e83f9331b6bfce5f8bcc388cb850e8c4a4b5a1e701211246a5a0f258399976190291cdf0186,0x7e401e51b7d7ae045464b8b602c340abdfa97e5e9513087c2e661d3c200d3d533ba136e0209d1f03b1,0x21580c582d41c895977f8f2fce31c1fa82151bc1c918264bfc78ffbf132b51e4ef5c8e322dc60209d1f0608,0x8df8b149c0feab331975b504e937c1738002e1de5b284bed00c015564140ec79575098a0291cdf08bc,0x145add342504ea8e10f10e2faa8457b0603414d2d608328b318783408f89f04b2b9302918df0a49,0xbdc4cc1da03c865deb32b5f0f0068723a29d493e057bb5599d29ed421105f0b88,0x6efe59fc7fbf1d7f9a5fe2ff46465cbdd87a0211df0410320166709562043a912258e68291c9f0bfa,0x6968365887b5a2cf06f180c12990946e790bdc084e17c82255542a4271334fa4e6722b02118df0d71,0x92083220c3d4feb670cc9e17c9409f7f8e7fbb710f92561c0b57c70375450d0a89939eeb02118df0ef4,0x5e68ad14db5b6169e940d4c8eb2148d12705d96328450bc3d8d2058fb3021149f10fc,0x93fca1fcd3f83e8f9a6784583e9c9bd554edc69752b0c3b895a09de05204c21185f11af,0x668ed50fc5547ef538ee66e79fce3fa09a3178cd0fc0d76bcd6382fcfc1d7ccc2820949f1291,0x4281596a17f9f0241a525e8e4d5b8b770486a536984de720de70a1552385f513f88a01860211cdf13a8,0x375bf3a001f248adcff19997dbbe64db182060b3309d188a7872a0cce00081684c802920df1565,0x99dc143f1bd002925c318b8]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound524 : YangTripleTransfer.Bounded 524 :=
  YangTripleTransfer.of_cert (a:=524) (d:=32) (src:=c524) (by decide +kernel)

private def c532 := YangPackets.read [0x462f6b41028a70ebda6ce2e1c4ad1b81ce53c373eee1bb16dd6955547f917070eb41c902118df0004,0x21fe98b83f2ceff767f136ff4081dc5264d63c254ad68e4009ee26aba0f579bcd8e021189f01a8,0x8dfad7e3ca4810cf11ceb6085572d1acc84b388c75dc0e1334175181a9037e5ed6580a0902918df02d9,0x7d1856be809c414d883f9e78e98d725647c089b36290d7318acb1b64726657e268639a402918df04ac,0x3601ba487041372b466248055526648e32b90a471d606a06c4ccc7a2fba1ae34a0e8c324a5e029191f066f,0x4c082f6e9a80fe3b198ff13c21ca2d9b499a50a4f6fa1be536ff5441f1a2f16d0d82865168402920df08aa,0x1c3c7a3b0abc084490e749d41265680d659d93e3590ca7948c8a64b2832faa10ae6b0c9602118df0b20,0x2508003224380d512cac31826f1c179203e12c828472b7325396c0329599f315929202118df0cca,0x273fea2ec73a74218c5077f4b9ff92a859049ec12278a96f407e0d647d2e429145f0df1,0x2a9369f1681fccac8e857cd35ca66fb0a56174410a140f6347e536380570b6bc54b0209cdf0e8d,0xb7284c2a589500cccb0a5d46b98d028a74dc0cd8806c882bb911a27876841ca1dc89097b0021191f0fd8,0x2fa77325905380d4e26ead25c5a254584b953424afec727d484894804af98324a3002118df11f8,0xb4464391013a1a635901465cd752d034a034b2959d4ffb1eb6893590c2c000d72f10400211cdf134d,0x2d0f936104b6b00728220468aafbdfdab02333411a6368cb050098053076251bf3c4f8ec480211d1f14f8,0x5b23faf5fffb6cffa3027a1f918a02924c81717]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound532 : YangTripleTransfer.Bounded 532 :=
  YangTripleTransfer.of_cert (a:=532) (d:=32) (src:=c532) (by decide +kernel)

private def c548 := YangPackets.read [0xa1255b3578b4a5e1a65a6c7d78ee0d2860b3212a65f58ddc6d1f3fd8416752e502098df0004,0xc8563b08d09a2c102350c0ee90b5c2830524e8a09c38ecf79f3818949f0182,0x5ae6ac666b61420297d9f77b83dc09456162117f7b36e649daa0ff2447f6b20400189cdf0228,0x15643a87045e408fcb19794aac18af9ee6e6246d243f73ee3f08dafdd02d72d6e8101898df03fd,0xadd23d9c18dfbbe1633e43e4380753d681a642e666c643bc8252e8c97f256c76f2bfa2018a0df0610,0x2aad194e77c35f2e5bdfd0931fa81843c06581417e330953b2bb05aa528c11aa1f6440209d1f0876,0x9999c183205ea2509802d30c2cd7b193e640691b44e534b038262325be7e7902098df0b04,0x2972bd9872f8edfc010ab491059ece3cbbddab2c0d52b889fb47ddbeb3b01818df0ce3,0x95b0d91094a2c39dabca2612ee37acda54e21cff9ed833626b98c8356d00c0900140189d1f0e87,0x859213730422b2e86a822b8380dd80194cb42f9cb5df033ec5a818949f110c,0x39c1472c8e0a59ab6bc770475be93261e92f789b452fc7278a0b6157801818df11cd,0x20b8e558ccdff677bb1f2d5a4792e48d66e6b0a22e22960b1083d8694241e5050209cdf1314,0x269fee4c4bfdfd8ff6abed81be4ef94e53c69d1244b37dd0465310c6d34ebf38a0445130020a51d14d7]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound548 : YangTripleTransfer.Bounded 548 :=
  YangTripleTransfer.of_cert (a:=548) (d:=16) (src:=c548) (by decide +kernel)

private def c580 := YangPackets.read [0x9740d040949096fb08745942e6b0fa9b284a207e8bea6f3db7a8784ad4194301898df000b,0x60210f3d337bb93d18801da78d2b721b103d90f9b24a02941a34baa964e5302098df018f,0x3511fac901f21df422951c7f7450164d4722284be0f1833b4060998d02c9cca7dce48c0209d1f02e8,0x2b79a9a4cefb29f9d89780b10b910cbbc8113c84220205c41b1ce30741f1fce50001898df0576,0x7013d818187e6d552e0646591e09816f1401798d0526bf16f9fe04081b575e798f0209cdf076d,0x941f711ec1150c0430ef2573958cd7733c7c8755fe433c3278fe07746b00a60a407d0189cdf0964,0x59123a50a5da8d13ee2153f4a9dfcec0e22a4c855a868e3d29810fa0e4234230189cdf0bd2,0x1166baa11b1c979500ba568d7a2050190b1179f4040d01e81a722e4fd8bc01898df0d76,0x115a93c5836503f69ddc482378074fefd7d25aeaa3fcb2e6b2bdfad71fbdb795b30181cdf0eb1,0x1f4904801d31e2f902c2e9053cda4a535d79f1d2e8bc18785eafddd4501814df110d,0xd5454814d570d54dcaf872e5800e2adadc72e58c82b628540b0d0c7a9c01894df1257,0x41f9c2958164e666df298b2506c83f549c464ff7b2427c8fed8c780788a45812690189cdf135f,0xffe9e03d1f4664aa9b6fb7bc6b0ca8d233ee17e9601aa95a8429647807e4e5d02098dd15ac]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound580 : YangTripleTransfer.Bounded 580 :=
  YangTripleTransfer.of_cert (a:=580) (d:=16) (src:=c580) (by decide +kernel)

private def c644 := YangPackets.read [0x1621b02588c5afbf67b806d40439f348d607b1f2eb9988d101f4670c2033b4b02098df000b,0x34219d728c5e75578b608c019114c0999e5d1e25c35b61bd8e3ed6818949f016b,0x1d0a2979e9cea434df49a92e4ec0daf42a452682d363094d9c01f58420b81c0bdda260189d1f0230,0x6aa7fc89fe4e0f9d3b8a112c5581129d86679e647865afc8c61d35ac49e0f923278e0209cdf04e9,0x6738e4cb8995eb94b8243189a6816e372cfdbccde73fb62d254ae829d162bd23fd0189cdf0724,0x261f22a360cf2bf031098f1e72e0a713f16368321f04950101e2a0a0b29ec5a85c108e2c0209d1f08f0,0x373c4a7b7f1be0676833020da14cb0c129f319bc1a1e8a881ca52801cdcc6167d0189cdf0b29,0x17b3e9be4411304fa05d0838ccde6488871507bfd8f87f4ea28a3e35e6c818949f0d4b,0xfc3d4705ecc1dca9eff36d7d8c746ca766ab2179e3db60901e03830c101818df0e55,0x34d85e3f498384dec0ef0b58cdfc078f0ddc25bf54b03f3fd2fdf1d878a4ea3c901818df100a,0x2b503517050e44fdba588c46086b4030696615f0c5bf30d65615e71a17c1301898df120e,0x3b4c5b714934f2184e4d464044fa45330224419a6d55119a839eee53c5b9d9880562020991f139e,0x37d6d0aa74a167895d104a0d96904af3d14c0587c021191115e0]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound644 : YangTripleTransfer.Bounded 644 :=
  YangTripleTransfer.of_cert (a:=644) (d:=16) (src:=c644) (by decide +kernel)

private def c772 := YangPackets.read [0x24352bd6e021d4a49d67bd28f3de07ce002440c97dde9222d6b965d7f88b172dd40e260e02118df0002,0x13f9318324679046455f6a5af58be09c2935816c15188f046b128b5249fc74338829189f0160,0x14697c981176d10629c67936c046122e45949969182516b40b83f30b748683acbd68a142fd4120211d1f0245,0x36d565d9c3d1730cea0baa2855be7a946f60308ee3873a14a409602e505a7b95fdcd07d7e1902918df04c6,0x568a5a6528a4b8df932c4578d912ec6a31f755f01adbae15cb298cc4138595fe5baeb5af2580291cdf06de,0x4b27814dd2858cc5def385d175e38c400bf5a2452dcf03f81467196c0d65ea7f26b829149f08ca,0x66a0503c1c9002a2338b60c4098d0913936cfa2f2b3656892e89e1344ccd38b480551c8f0600211d1f09b0,0x2e1ad31d668c041062f10f921fd88045f7825ac465b13c561748bb8d832a4ee8a99042102918df0c0b,0x3dbdddf77a1292e6b717042b1a8069581f015838deb4059dd8c6000969ffa51821189f0daa,0xe09cd8408443a377b005cc9567a78ddb60f2afd965ef66d2b56d2a1116f06068a2201886a59ba0211d1f0ea1,0xe0f7e79f19816274de4354213a878a9b49e487d9bf129d4c1600006bf50a7021149f1195,0x154b2e6479896cda27dca621b8285820a441056c24017341e40c42dcecd280c8802114df1272,0x1337f2f96ff33e03935bbd56dda46cab2899e15538860031f78ca715f8b077b918d0a80f840209d1f138c,0xfff2602550300754fc5787c5879956a19bc41aee5b6903b076200291d1415f3]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound772 : YangTripleTransfer.Bounded 772 :=
  YangTripleTransfer.of_cert (a:=772) (d:=32) (src:=c772) (by decide +kernel)

private def c259 := YangPackets.read [0xe93b112a9ccfe30a02c5b506a17bfe147213a9fa187626a5fae33a3d421145f0004,0x26d87b8b9d5c5f3edffa4829600d7317cf08cc38e3925124d029101f0099,0x1168e08f8b744d7eb8b77efeb054a18a340d6493abc9a950026ccc2054ef43029189f00ec,0x355d22424b94ac219a9b637400b46960b8c71bf8b0a42ee6a132b48e0ea8b0d71290211cdf01c9,0x28f1891b2cfb4b85b8f32b2847118ed4284a206637073ffd7afe3426cb38deec3f68021189f0315,0x274516c38b9dd67a9cda5c634a0321c60575bea7f12dd21e318be6029c1adea146682fd2bfa0291cdf0475,0x16c18b551b348ca330748b414a85aea5b95d2211dd59c202418906da925e0edc38d176c906021191f0660,0x97924a235cd0364d4cc904ff8cff57a469dd6e08a31dbaac578a235f8bd829145f089e,0xc694cd2aa29cadcfb233f549a1c5ca6bc527274c307601bd881aa429105f092c,0x20fc314054ca4476a7f089f9470aef7f53fd58df8ad8ef65e08262a5a836871317829149f0985,0x1eb3b483f39df61a789527ce77a9efa65ff9bde75017550d204172b28d1491e053cb40209cdf0a8c,0x177264bdc5d0caa8c105859d12276513b1f2308841077a8421c03dac087fa821189f0c92,0x14bf6b0ba06e9644acb50efb43f2cd33e8c2796dc30005629f4f3c2ea905f1191f68928340209d1f0d4d,0x327cf8d3b457578cda63edb672cd00ce993c2b806f9188bee59ec3f909fee7e8c013f68efb020a0df0fe6,0xfda975b622eb13fbb655741f4a6c547c23bcc04803b07f7fc2531cba225a8267eda966d160209d1f12fb,0x1e2c7855f225079d0225f952d9a0291d0a1606]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound259 : YangTripleTransfer.Bounded 259 :=
  YangTripleTransfer.of_cert (a:=259) (d:=32) (src:=c259) (by decide +kernel)

private def c261 := YangPackets.read [0x1ad79c60fcebefdb660e29c784151e60c399a57915f64afd002607ddaf69818949f0006,0x2c222051cb3b8825a954b5491eb8be842cbfc1f6c8f795b137228c818989f0128,0x3efe3b45098a40a6bb75f25c74072d3781cdfb7683b618901f01e1,0x1da5708ef903959fbc7f8b96b350ecd407a59fba035c6219909044159f43f386802098df0239,0x7a3faa49a24472a6f1f435a19d3050de1ec923396cf9d7f78f0f7e0fea780c0b0181cdf043d,0xbbad96e8510011125e2804c7c813a8be1c46d75fc93ba4d709d9b90f4897400a648810020a11f062d,0x8f70b591ae8863611abf9e3d63c4ec7e5ff9d0cee0d3fc220941f08e9,0x51ffd264e35c97fb293ac388f6c12c557ca811d2a84f251c40189c5f0951,0x1c1242c2e7e360a660835d675b973f27abe1c1df083824277d831dfa9d6d01818df0a4d,0x1f27e9f974fca57de97effb0634768f8c11f8170c80566535842b4142b0181cdf0bd8,0x5904420ad4da9ac8dfb88e8be20587b0412d56a8c16102575e248103a2905c5e9e4280878018a15f0d73,0x2f6540427863f272328228315b92592808714183a04084a12e9491cf1d3701898df11ba,0x4bd0816364eaad3889023155b321e1ef94040da00006d0b09b705408b1745d40a0189d1f1314,0xc16086dbee465a9e757df6fe8bc0a2110180209d0e153c]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound261 : YangTripleTransfer.Bounded 261 :=
  YangTripleTransfer.of_cert (a:=261) (d:=16) (src:=c261) (by decide +kernel)

private def c265 := YangPackets.read [0x76c72742205180bb0f7a1c3864503f9c2f6731cebf2f2acb191f0b276ce0189c9f0011,0x51942901fafe61542ea2427ad5593632b84e289abcac9e9413526175e73bc2502098df0160,0x350ac0bfaf9dc7e8bec454fa771d44483a115fd15206b94ed4084560b6d94a0040d60189d1f02d3,0x110089fca8d99f1a646b7778bd35c12d9854609de602c05c228205aa162d20189cdf05cd,0x54fd850baea400a068c84211143f0f1cbbfe6b5312005c85a060f47c2ec2d2ff050209cdf0744,0x241da282c4d634d0e91b8bc4beb8d4dc4f1fcfbf9bcb0818901f0900,0x53e77cde9c2cbe3d7beb885c3003163e20c0d1d2c3149811822441020949f0955,0xb1379ab46ba4542a8f3051b69f20d41a4e34c238578bb79398f32ff47f018989f09fc,0x231edc8d9f1e37e75fabdc0573de0ae34e8c03df793a5507f484371018189f0b25,0x187cc0c387e4fb379f6c7f7013c9e9bc1c281e9bfe8ec53a332b9393c215d08f01820df0c36,0xfa8fe8423aa4cf0ea334f1d3a3f8b16bbda204c83dd9dbe0fa6820189f0f16,0x19ca279ad193b9c0f0c0c023d9f4fab818aeae841b62d83f68caa0ae150d049a0181d1f101d,0xd6431651807a945924b6808545b8290e5560ca128275564c03ccd34f3629328462c0189d1f126f,0x501a0ba84948b8a0d9bb797fb46fad8167366101533e3378e81e420209d1714ef]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound265 : YangTripleTransfer.Bounded 265 :=
  YangTripleTransfer.of_cert (a:=265) (d:=16) (src:=c265) (by decide +kernel)

private def c289 := YangPackets.read [0x4987deb069301cff62a7050d623468c34bb3e57d07a8b107e62c809301018df000e,0x1840f5e41e996ecb72e5cde4bcaa5280dbf014962a06d0a50d01cbd01818df0186,0x1a270597ee123bdd0dd4951777dd5cbfa3ef30c54e4122afb3614810189f0314,0x216cdaa20a69c64483d610bfa80ca2cdb4b88b6beea18bfdafd26cd2270101cdf042c,0x565ae61b3aed648516cc1359c2165a7490f7a8bf84072ca8a112072a60181d1f060a,0xc627c052ea066e82837b48a3f50a96e24691748b1dfff018149f086d,0x64db7b69d18331dc000e187113601ceda410105f092c,0x692cd632738133a6ecbf78dbec09528dd9189c003c1a08004604080000260101d1f0989,0x1f7fee3b9102cf84088f1866db270b601cd585b663f7f7dada5d79fc068c16eacc010211f0c36,0x120c2892f0a011b5ee14aa114c280b93995dfdcaefe6dfd83fb08101c9f10f2,0x34c2577f42dab3cd10c262ab4f1bf5d81608665675d03934f9a0a44f8000010211f126d,0x2c73201c18a85a074d80101d4815d1]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound289 : YangTripleTransfer.Bounded 289 :=
  YangTripleTransfer.of_cert (a:=289) (d:=8) (src:=c289) (by decide +kernel)

private def c321 := YangPackets.read [0x1e3a13835e9a1e07baf2ac23f75eed96131efcc6dfc34de56f58e0db818189f0006,0x7159d130c3169da7ef6868dc1e8a00594d6284b43180f1ef9d61f701018df0142,0x167704f7ba917e57ed972cbd0d315a08b8c097ee84c85e11812207059e39100181d1f02cc,0x184d0f06ca435be8028422c723d0c17e9f26b9e029901018149f0567,0x32ff68a6db87d2b2e0cb8452e2967c230c1de532418185f060f,0x947438887c440df4b0137b889449489802d7415c584125d305a9334600181d1f06ab,0x319cab64c82cc18e33618efb55ace6d18efef6fe9b810185f08c2,0x65acbaba4a78151f53cad9bf10260789c4fd14204e040004812332050e4e4100181d1f096b,0x77d89f4de12f1c1705149066839758cd269a7ab70b1c4a1df7d2359960a5002b8b0010215f0bc5,0x1c7ee7dafb50da00764c4ef6c169135000e130108251b144960404e41a760101d1f11ba,0xd64a094c09b4b1115a45e18221de5af46c0010215014ca]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound321 : YangTripleTransfer.Bounded 321 :=
  YangTripleTransfer.of_cert (a:=321) (d:=8) (src:=c321) (by decide +kernel)

private def c385 := YangPackets.read [0x3a73270c1674eac1ac8459d1065db305bbd29bc30f75ed2a29f9c525a01018df0005,0x4f323d47bdfd825701c1f50f1213d49d84a16c212d2c11ef60fb2720101cdf0131,0x880b9db9100b35d94f2842fa27754e5247c02290c0c9a6a618ef452e0dce0101d1f0317,0x28135bd15a26efb436674f4e522e6c6070500610a19b2230054aaf0ed4e0101d1f057b,0x347406e821013f3449909104d19397d406169581f32f4bee61fb4d01018df07a5,0x479e490edece312ee4bd1d67cd2babf7bf85210101f0904,0x1a1ea6fea2fede1597f78ff829a43a53829a130a260248b5a32508101c9f0963,0x18a03ef72a6ac60dc00548e80aba03120b1482111b435ee02ef605d02980101d1f0ad8,0x1c0739c919b2b9485beed48518aade49810018370ce8f970901d696d81d4b7bd4a344010215f0d08,0xa437b8b5b711f9ae02b67f990f7c57ba1f23d7f36c9e8143118db25a480101cdf121c,0x164a70a2dc64d2db1c7f80528d112ede5fdad4f7659933f22a0101d1714b1]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound385 : YangTripleTransfer.Bounded 385 :=
  YangTripleTransfer.of_cert (a:=385) (d:=8) (src:=c385) (by decide +kernel)

private def c518 := YangPackets.read [0xd814a8cc0b4bd4b32194e64e0897500226ba780e7bcacbea5f362240a4293402e099b72c72602998df0002,0x2971baf44d8832ab3ca7302299d71b537ee7da26ff21a06fd536262b5c54c08a748a363829949f0121,0x258a4249ab98601547706aa5efe3919549791269ce96c5bfc0ee7ccaf3fa57f18861b4406b42b503198df020f,0x311a8beca1f5810b105dd247999913b91245ce8e13c3ed134784820647a93597405424a206f0282d400299d1f03f7,0x56230568b0cc2b7a64f2476ec26de215815a2322b93677dbb681003ab72d19f52212193486cc2e82320319d1f0610,0x735107a52850f0e8dcbe645857cb13f500141c46fbf94a43a29e60b0132d4100238356057068bd03198df085d,0x28267846ff1e142035d77c6e4d290622158c1928df00c63c104170a00c1d83cb71f4eff86093c24e340299cdf09aa,0x33009f07fd94031ba6c1f09d369ef5e5912f08871f4420169d01fb620a118308e579b53da540291cdf0b7e,0xd86cfaaecf8e3b9fe917d2d4169cb2288add20d37e6ce31ac163867e43f412d5534a0fe0549031949f0ce6,0x4215df1859891b72303db1ab1b90d014887acff194e987859f27f47012c3b96767431905f0df6,0x6068540a090eddedf3f2390c50ffc4b7fe86bb40db9710b4c8240e994a8468ba29518d1c2641c6711029a0df0e78,0x5088447e3d15d229ac518e7c52fc5513acce7c1dc64588e5acb3a274c4b8f08456412b7c35975c4102998df1055,0x14ab5a0770839c7504c3a5320a00c19c1a0a65eea59140b8a471c022d2914c6982f163c556beb02998df1266,0x2320a0b7851b854921d93286429137c71a7be1829f5023f52a000e2cd2338e065d432d413b3f9d8ff90299cdf13b1,0xfffa5090225494e09ea3d3c60c81d436a215a401db9070dfa69fe6fd20b0f4e4b03942b28f31b0103198dd15ad]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound518 : YangTripleTransfer.Bounded 518 :=
  YangTripleTransfer.of_cert (a:=518) (d:=64) (src:=c518) (by decide +kernel)

private def c522 := YangPackets.read [0x8638d88dd070e6b4390d751ef2e53d10a00dbd2a683b5b4810149f0002,0x16effadb7a87b71fd8fda43be739326ff5bb911c6d2a24e794946c0ee0a18c01820df00d8,0xd3fd4be7f6a3ed51ff91bfa67fb98c0455673d862b6b4d5d96184354ebfb3dc810209f036b,0x1c0a08be061b904a3c5cb8410123126a3f62639a87a86e417741a4d6fd8aa6e60181d1f0667,0x20e98092598583b64c8b8d9922ad516eeb3e77d89e38ebb940aab701014df0964,0xee8fa04ed5f4603707a82a963ea41e4924678e92321684d505901818df0ac4,0x19b7dcf29e2ef749055281d04940b4dcd0fb89e6a060bb0bea16f5883f1f3220181d1f0c52,0x20f07bc840182114b7a1b470a02a522efffbd71ca03ede810149f0fd8,0x9be7014cf43b880b9cc6830bfd6d06b6b2221f3a9d1b8d0879e7b01df78c4d4018211f10c4,0x1c6d30a058305402557d83bad3fe812920ac96467846f8f84b91340101cdf1444,0xffd2d1689d3e98d813421f5de87fda7fc0c7bcb8e80181cd415eb]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound522 : YangTripleTransfer.Bounded 522 :=
  YangTripleTransfer.of_cert (a:=522) (d:=8) (src:=c522) (by decide +kernel)

private def c530 := YangPackets.read [0x287562e23dbb0425160bf473444ee2e399dddf87734faa0c83bcf7eacf5020949f0002,0x101149090971611dce79ae2d9131bfff933d9ebf30319abe2c6eb692a5b1848102098df0115,0x14a10a8581845544319c3a1302037204408de1228a7bc91c739494be034e01898df02bf,0x562058d2173860e6f586733b26bac03b731ca77979f2c490b89269a6ce8a60c02098df03db,0x58f02112362152d0ffb45462b3b0d2707e40d98ed55e4cdbde2aa40235106a7ac6dd748a020a11f055f,0x3a105cfce86e0180f99f154e114c2daf142464bcb0a82fa2d648c7203b4e2a0a54460209d1f089e,0x2dbae40a742345a45141a690004ba17e3fddf81b80a81d1ec012b2ad178845020a0df0abe,0x1083caaad689c90a418a289b951f45ca7f68e5fff176dc4a63635023018949f0cc4,0x3a77baa2c231c6378908674311186d7ffac9fdfbf44ee2b868e09818189f0da8,0xe3362555e4735be7d6dc8b00085652a49cccf734ff243707899fd0849b0521620209cdf0e8f,0xf8686080854f900a17715dabde562171bf0de2e42f60c058189aecaec3fb46fc002018211f10bd,0xf40ba788cec3f2c4183920fbc477035f21d87f496dbf297ad27db250f7b1fd0181cdf13b1,0x3ffd68817d5e46806972968cd3294cc3f766b71fc8cd117b3ea040d4d3b1902098dc15cd]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound530 : YangTripleTransfer.Bounded 530 :=
  YangTripleTransfer.of_cert (a:=530) (d:=16) (src:=c530) (by decide +kernel)

private def c578 := YangPackets.read [0x2823d8e31a2df9c5d74441c57ecfb367dad1c2c9b4416119ca7152a818949f0002,0x29fd40be73958bc529dd81c896f9c586041a1071709a0141924d8ed860da9501898df00de,0x2f951a68b83e8852a915c12a844d4d61d030a1012fef748e21fa37235af5eff70209cdf027d,0x2a5ea5081da13fb17490628c18a929c931f8bf37907fe8bb71143a8a890e231018a0df0400,0x1742cdb3856e1bae204c633cb507a53c7f30fa906d24e052860ded50aea8ec402098df0603,0x204adc525f8aa342380f91776acbd82db456878bcc1de0fb1656da5dd809ab08505040209d1f0779,0x1100fc2ca1e096dfac0554d643112625a203020b426c0ec13a5c017492ce2d2586ee0209d1f09aa,0x88895d20e8185038514f23be075d1af4a4584e461b4fc595a1e74004e6fcdfd6902098df0bd2,0x699c2edee028d00713fc74360649b216b000d5b111211b2a6303c1a877deb8120556018a11f0da8,0x58249c582045d258ab41162aa29a6874b7a44577833157dcad4db8d09b644ea000189d1f104e,0x2f8419185398e6b874a6b63199c427e8e731fcf8f4ee4ce1cb634a2324a6424bf78018a0df12c9,0x2a18dc73d32e71e78fe27b07be6831f48f2a84b410b6b908aa02da0a2eb49590d01898df152f,0xdea3141b5a9d5862976202114c916fc]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound578 : YangTripleTransfer.Bounded 578 :=
  YangTripleTransfer.of_cert (a:=578) (d:=16) (src:=c578) (by decide +kernel)

private def c642 := YangPackets.read [0xac22d6c1c596795ef9f3438ba57e555a69cc345f9a655620a818149f0004,0x55fee9cd47f683bea3fdf5295ebcb21fa98c08eabc2618c2190847d8181c9f00c3,0x10238dc482d93093268f3e0f1116c3078207c1df1c89f625ce3fa9d3fa00181cdf0243,0xd9a643fe97734d3178d386d03dcde648584a95fc4d15447f77da28b3364c901020df0420,0x78d89a3c9327c6683c9cfb0020d1f57b6fd824e52785a661b37f10bb92fe01820df0675,0x27bfa4d4d08944abd0833fbc8b802894eb4ed692949c8e071201c0e8ec1ca010211f08e8,0x67aef6020912648a6008a4a7317f851990d77e2651f1f381c8d8d9eb6ba0181d1f0bd2,0xcbeee8de47cabc150bd52117d25d07120bc3f95ed0a38e9b307118824403f542010211f0e29,0x2ce26711c492d58351b00b61fda1e6efd06125b92edb4b803b22a2a43354c932010211f11f7,0x3ffc0083d0a9fa468047092dc2d0cd17efb1a457f10508b322374e9e4a0181d1c1546]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound642 : YangTripleTransfer.Bounded 642 :=
  YangTripleTransfer.of_cert (a:=642) (d:=8) (src:=c642) (by decide +kernel)

private def c770 := YangPackets.read [0xe61f34ea77e783883cb1a2075e7fb757e72441e2f616b95b41e148c9f7d820949f0002,0x573fd69be835ce5f98edb71f6bfba3e28162941a097210a4ca486349d2c0b5a4820209cdf00e8,0x10b8c80543a1821bd45bd5a81082f8850b3206d7f0ac2218fbe249c0a9fd1c0189cdf02a8,0xbc33287ab54be0f92b006a9cdefb0c50ba2078413bd58feacefcafed7046108b01898df0414,0x2d9ab16936a9cfd115d07e3e8ac055231c9f463a36ee7ecea20232d669cb3f444ea3b4020991f05fe,0x2a1203b20a170a571fbc036b890f1e6c94fac12458caa1c88bc0c28603aaf302098df0867,0x420033af8ef9200a33d121166404cede98d9eff828d090602bc0152b6f102098df0971,0x42c8b49c530e08992200c6050ed60fbe6b232b38075c2203cf0125ced31d55cd12d40189d1f0ae0,0xa12f7146a504f429691292da919511ae80d9f762763bd7f1bd20aada320001898df0d56,0x113d0def92b198413aadc61ec3e4603e0e06fe3644e07b1022ef7311da4b4c4353760181d1f0f77,0x1488669d13d83fdd3b118ad8b1d09e78b197bb2dec8e806661f2d8a15136b67470189cdf1265,0x711e93a4498cf8eacf9fecd813d912b2aa00ca70f74ccfa3d52ef4a4c37561741a6528bc0209d1f1457,0x6f268897182110841739]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound770 : YangTripleTransfer.Bounded 770 :=
  YangTripleTransfer.of_cert (a:=770) (d:=16) (src:=c770) (by decide +kernel)

private def c1036 := YangPackets.read [0xbc24ac1285c103d66c1be2904c0d2fd0b1a84b0b0e647845b638f9f1ee8bdd502098df0005,0x17a6bee4d79e0e55380b8a7f60429acad29c483c92076db067d9607fb8460209c9f0164,0x2afca12c4ff177b40c2524e9828c3f61788d3be973e297da288785f05461d139810209cdf02a0,0x139a881f475f8799fbe66404da090bd2dd7468971add332e619baa0eaadc71f9669aca80189d1f04ae,0x2e8a03342a4e928a60780059a30a9f5b5ef08d8d343b456be15e6d1ad619b0902b820209d1f0798,0x5acd32da201187225254a99a81092e4a05f71205df800313fd5ccf2398787c30189cdf09a3,0x59759acc31569cb161862444411b9b054147cbe1f003e2f114480bd818949f0b41,0x74f3e64aa7b4fd6386da24becfcc1de7868782b1158504000291425c0b808901898df0c12,0xe329c9f26d8d4840e1d4c0c2dbcc4eca917dadadccc802200407396be4760181d1f0d99,0x1c30e80872200290f1dd0332be4a439b8d120368689fcd4e90cbe0fdf4407b0189cdf1002,0x12fc8f4669ff345ede1fff41a07def0bd0dac01585ab265815213468b0d8189c9f11b0,0x14a80d5fc63f01bdef593bb50fa473669c29923fc89dd4f758713a8a482910995e018a0df12e9,0x1ffc46c9821590f92f01cc4a6aeb843b10c4748437d4f4d3e005a80358043231d040209d1e1574]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound1036 : YangTripleTransfer.Bounded 1036 :=
  YangTripleTransfer.of_cert (a:=1036) (d:=16) (src:=c1036) (by decide +kernel)

private def c1044 := YangPackets.read [0x7006d00e0497bc958bb681ac7b0cd834ec10744745b70656362d69f4101018df0005,0x188dc46e1f34c8cedfb6c415a1a2b50dd185def46caee49e5810149f0164,0xeb514da25e83e2d20c0e1fb07aa5c5501e179fe62094715c04b48b2fb9601818df0247,0x6db8bb54df785cd3c30e66bb249f7c505363aeb991b3c18d31b746801633f3c0101d1f0405,0x6381c20ec83b350132c9ffc948e2ef9facf353964c1ce9cff4e7f629943d5b01820df0752,0x45817e82cbb31e163b5aeb100ae668054a3ad956ab440fe3e1c964fb00744ff6018211f09d5,0x39824901a414990d0557dc94f506d0d9296b062d003353636ded01018df0d12,0x998f404e820798a6230756928a581f6a084010330cf94e78704c3004a80181d1f0e65,0xd4abbb212092a01c49253a4d56db98b60c48d7832241a62cc69bbc2fd860101d1f10d7,0x9402b6444067325597a4c3e83fe857582882d8154a12e8de03ec59ad2f18aa6010211f138e,0xbab724e50cb14f2601894891714]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound1044 : YangTripleTransfer.Bounded 1044 :=
  YangTripleTransfer.of_cert (a:=1044) (d:=8) (src:=c1044) (by decide +kernel)

private def c1060 := YangPackets.read [0x3a390a86e5b03874b87ae79cc1d90d97c02b303a73c24f296d647c7be4d054b3d6a02098df0005,0x174d91fc1ed9c5cab97b6e44026d4b7551744081316b14c5bca3be79e0189c9f0186,0x4b30d38ba8b0a9268b503f08f51b6205ee05a2924aa77819976f25db0602098df02c1,0x287929c022262dea12afa3b06705bf17e0a4255f61255202c5b38bca0365202098df03fd,0x140f4fe750e53021389d65412047b3c94998c892426246eb65ef0bb347e4bc41602098df055f,0x105118a600bbfb896c6fa7bf33bdcb93f535825ac8b8b6b8ab2c596c3c40524898a06020991f0752,0x20f9e1f7ec377d63efada117286da097f105ce9a73d7fb3cb79d6692607a00613004a0209cdf0987,0x681867c204795a204060d13420e3b3266662ca13acd60b3c2c351c99e86dac9b0140189d1f0bea,0x5bbf2afae044584e4c40757bc1b46144c1f6b91489d1366ae907c1dc4116a855ab8400189d1f0e34,0x17d23449a3081713040acd4aca133eaf73397f83da5a0ff754b9e5fcb32818989f10d7,0x16e1154ab50b51265b6c5093e628b731207f83137581b8337ad5bb098be9950189cdf11e5,0x1235393752d98d3a3f460ec14698613e9a04d4c5731db0312a3ca7adc63573c1a34a00189d1f1379,0x3710a2e293722c1ba8968514c33c021190b1686]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound1060 : YangTripleTransfer.Bounded 1060 :=
  YangTripleTransfer.of_cert (a:=1060) (d:=16) (src:=c1060) (by decide +kernel)

private def c515 := YangPackets.read [0x4610fa8b8e2e5f400418f120ee67d012b907693a399089ab7916c820949f0006,0x5ea75fc5639459624dc22b0c87ff30c834b7d0e7218901f00ae,0x63febf92ff73fcbff9e6a90428909136ae3df51f0a389162c496820985f0103,0x1c3bc4479319e4f51d728b4bc4bf0ebfc86153fa2d4a9f7650b322ffd930526a0018a0df0215,0xda218123cd0980328b6892c1d56c16200866fe6778799cf32f602e97566d7f9a0189cdf0471,0x7964b032051d58a22d054467d3a33a0ec3119a54321712254d11e017ee3be312b240189d1f0672,0x29e06b39d82ce1e19b895f731237c58b144ac04f519708a344d5ff0e5a88209c9f08ab,0x80e1f34dc127609c3d14f17e5fa57dc3cfdac3c3a3f9efe9abb90c79818189f09a7,0x14179fcecc99f72fe689cdf9c79d58f0465125c1880110688a0b8110970189c9f0abc,0x323fdcd002f63da04b45aa90a7a45542955f3ac09d13ccdd5207379cda86110209cdf0c3e,0x877b4f9c20c6d00ad004ea08bb54c3ea6f4df0060b3f5a12d4eafd90cb7468c17dce3320189d1f0dc8,0x82b74f7f23358dc8657dde01cc5d9fa80e24a3cb5768862d654c4a2efd8158d018a0df11ef,0x1aba1ddd07821f58a1b1d6c7f905e6b00d7b90653314e679e13d7b06b65cc6080181d1f148f,0x1ba7813000749a07ab802114c816fa]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound515 : YangTripleTransfer.Bounded 515 :=
  YangTripleTransfer.of_cert (a:=515) (d:=16) (src:=c515) (by decide +kernel)

private def c517 := YangPackets.read [0x82cc38704901678c2e59664fa242367424361a5f796d60c1e036d01018df0013,0x2080ccf8d928f7a086d9852010feee1c63fec7bf87def7818185f014d,0x683d8df1f6ee1ff13fea1febd1a96be56c7300ad4310900181c5f0202,0x1ca0369989059993ca3c781d95e7aaef120a0825761c07f4089cb23602f3d912018211f02ee,0x74fbdf3799c1b42d1becae801ea5ebfdd72716d721b9a62f28e1c280c0101cdf05f9,0x7299a71028a2907465d060e0c85ed00816fd7f47121ee1690c8acda7d01018df081b,0x1ea9b1979f5825b7949820924f449b5172c58439db29ff76f4193fb6760181cdf0994,0x627df5f1d0373fb8f43f51a366cb213202ea4389eae010bb82ba4bc50101cdf0b7b,0x10b2a812c204cb1a988f504dda1d36e408451f82147224d9bab180d1357400010215f0d6f,0x45a8b7a996fecaf00d30bcf50444128107a14508ee2b1b2408117fb01020df1155,0x12432a479b4b16e5fc654980d2597568b80c1e656d4a69c2dfb56c8ffe458c010211f136f,0xbafc55681894831733]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound517 : YangTripleTransfer.Bounded 517 :=
  YangTripleTransfer.of_cert (a:=517) (d:=8) (src:=c517) (by decide +kernel)

private def c521 := YangPackets.read [0x7a4e5baca11e9e4e6fec003dc3d8f65dd082c2e9256a4973b88018189f000d,0x8e2b08faae1dbbd85da1fdcee7516ad574c721acc30e9e515328101c9f0118,0x9258b9b6be9367fa9e475b50a03de98ce3400261a52c12bd5f7f415ec10101cdf023f,0x3663cddb8ff717914f7363a2922e74a3a8409009007b34e9248d68b4fbf4911fc018211f044b,0x18236c04183a895528a16ddff5751cba5fd683ba7cc39aad463f621611d0101cdf076e,0x65e6d3d512721df7e7f63092851ee88b4180c4961939826a3a38f01818df0964,0x2162f1c38a82a05df51cc57438b5090c84c80d28c306906101018df0adf,0x1f0c8512491f6ca3d3753f53f080396eecb5f797a83700024041c5282484380101d1f0c07,0x6441681e7ebaf5b7cde20ba65763f11cb3802180470081b00e04410440101d1f0f78,0x20e356bebfb6d0dc3db1677f787f77dc0983853c62218330b15250cb400101cdf11f8,0xd081ea4295173bb263eec994d254f0c9255391f1282226acb161427a3240181d1f1470,0x1a1904001755]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound521 : YangTripleTransfer.Bounded 521 :=
  YangTripleTransfer.of_cert (a:=521) (d:=8) (src:=c521) (by decide +kernel)

private def c529 := YangPackets.read [0x110ef805cf27126800325a2489704fdcf4ad359c1ed7199f775704c3d01818df0006,0x8260055822276f1ee4f07560d76a3fbb62e4a84fdc101dff43fe8101c9f0180,0x19f0fd8dc7f436f3fa6ad8f6e20042528d826b76c891321c50810189f02cc,0x214387ba6f4c6a9a5a5724f035cd49bcde252a6a0c6c7dd7edafc92e2a5d01818df03ff,0x1a4df25e61eff30b05c31c9ffd90fecafa67cb403549f2086383698840c01020df05f9,0x2495d0b512ba3c56300c0600767761160fe27149063d8c0d5358a0101cdf083c,0x3b2c58c6d67be12a4e6a4008a0304e2703433321d90f3832adda8ce81e7c2a0101d1f09a3,0x5425875f7f0a81378442409038b1401b9c1b1c327aa1696c21a3ea32389f8010211f0c40,0x271ba5da7de346c7a87f8c818991f804800165a90d0460010a280aaee7830010211f0f01,0x36e157efdf88358394a952b0b6054a0a9e7fa0dc5fd669ad853d3490503444344010211f11f0,0xffd2d12f007a36c0b9896ba09dc11b501e7f27b863885a01818da1605]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound529 : YangTripleTransfer.Bounded 529 :=
  YangTripleTransfer.of_cert (a:=529) (d:=8) (src:=c529) (by decide +kernel)

private def c545 := YangPackets.read [0x62c69be05d1087bbbe1a2f90b5b40c537610f677b0e7691dd65818149f0020,0x1c341cfa5a8677dcdaf5420e0081b8113e83de83f6bfa985469a13e590181cdf0121,0x33bb94761b23fee2c8fea4721c6219433681a66a2a99f2bbf4228101c9f02d3,0x61a8c717a0a3464841f52e70abd2e8cfe02094b0002ca3c9ac0008301020df03fd,0xec1896fddf68fe92cfca82a174c36ba96d709000410082622178000181cdf05b7,0xea13014c1bb3576774a1f7fb05683e725c8717b4476962c48c0290b701018df076e,0x6d420a22121b281dbeff79fe829f79fec58708078a36c0730727046c30701018df0945,0x5c573185013ef4c5f6eda444b9d9420001d8109f0d49c4d20c984e0686460101d1f0af2,0x3915413e28336014b404ce8a02efc22d142880d1438100a5a106124d776c1e2b8010215f0d71,0x37ef1d120bdc424ddf474bcdf93b094c824830c1c260742a06e388d101018df1209,0x7ff2b1353f94ac5ceeb39f6cb136b2028104fdd617bd74fc00b6c60181d181446]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound545 : YangTripleTransfer.Bounded 545 :=
  YangTripleTransfer.of_cert (a:=545) (d:=8) (src:=c545) (by decide +kernel)

private def c577 := YangPackets.read [0x18c461c125de0e363c1dbddf41d797d40ee8f47b0fec549721dc63810189f000d,0x3104c2830cc914f02553f69c0f081ba0634515bffdf7ef9c9b5820e40101cdf012d,0x9952829e3d815dcf85d124606ddca00492b022bc0e83646db42e4452639800101d1f02db,0x186043d8390c328ec4e42a39aefe283c99613e04f302018149f0573,0x315eef569ffbae76cf047518ea8138c0817ac7001e9e375c018189f0615,0x19018024de82d143225d115492ac41bc8bb75f9e86c70606cdab6300240181d1f070e,0x68c98179f6dd029bdd63e00c9886457224e47f00c10000303028000744a60101d1f0920,0x28a204e200a27def660ef34c82c963ce10d6e11c17e73e512f889010c8800181d1f0af1,0x430f240244315729b4b54a2f24876d0cfc845280c6f611b017705ce403c8c04c0101d5f0d6d,0xedd40d53b411b69def079f66ee5bad68dfa0b556034908d8e2231d402c29a00101d1f123a,0x6ab75bf73fba9e44528cd1019f7219fbcf4e7284c95a09c01029161575]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound577 : YangTripleTransfer.Bounded 577 :=
  YangTripleTransfer.of_cert (a:=577) (d:=8) (src:=c577) (by decide +kernel)

private def c641 := YangPackets.read [0x32619119084f2ace3a07072146c2dda51d6183334aef931e36201814df0013,0x5b296a7f6dfa80d3c3ed2109662164d9f1b6be4f73ee1c9d1f2ce4272b0101cdf0123,0x3330770e70063e987fee0b52525e1db104d25f5622303ad0319b91909c08086010211f02d2,0xbbc6bd17fbfb7d59ca88fba4b02c0b01ce12c60d30eebf784c8386110181cdf0564,0xed0101e6e7a1f226960c1839290f7e755a0dbd4f17f5a864ea0490820101cdf0782,0x4353c537ec377b1587b5d6ec582457db1747806641c183016a830e801018df091d,0x1c490d235125ed569a9ff51739fea42b3facffbd521178b45ef01bb18181c9f0ac5,0x22ecaee941d90808e91931260128833f6c20e30d098ccc9c82507a14317a41920018215f0c94,0x8b6efccf775f2a7c4e81570ef162a54b0881984f891432674e07b225a851d3c0101d1f10f3,0x3abb2bbcbfdbffef9494a1d3145513e802e3833fc284cc2488b29d7d1c32c7bb4018255a1483]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound641 : YangTripleTransfer.Bounded 641 :=
  YangTripleTransfer.of_cert (a:=641) (d:=8) (src:=c641) (by decide +kernel)

private def c769 := YangPackets.read [0xd7ea78740b120498ae2d074db5d2ba2096ccfd90209450318a401018df0011,0x8a40aacffd0529d1a9c08a99c566232dff05cc8a188f6f7722eda50101cdf01a9,0xc525255448082a30ac06a93571330126a958b3fd4b8fe24b8b27d00820df03e6,0x22204ea0d09ea87210bd81c11150ca214768739622e7acf26704280081d1f0657,0xe0498518848052112103d888366c01c9d2ff5cfe1008189f08a8,0x6ffd1bf987f639fe906a059bf99ff19b7f67fe9601bf6c582841bc78081c5f0972,0x18909100c10c14a2f8ee1bb5dbdc4f287d3d74daf8204e9157e7238f2872ce09c8010215f0c55,0x710a160494e145152831c7113c1b396d60d2ad82c01afd629507c30c04603044010215f126b]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound769 : YangTripleTransfer.Bounded 769 :=
  YangTripleTransfer.of_cert (a:=769) (d:=4) (src:=c769) (by decide +kernel)

private def c1030 := YangPackets.read [0x171d6f67037bd3cb05162b585a7a572d50eca090ce0f4574a21a8caa6b502094df0005,0x18b8460b5fab61d95a7674141f9212a7b9a3fd90b1fa3e14b887a6b7ddc4818989f011c,0x1cbffad2c7c110ad28458e62541f56a197e21d6783e73ce61c9f25e1af8d9dfabb2f5b018a0df0232,0x4e85487a0b3c79b9cced7825852acd2094222b9d7ba2eb6d049882689b0dc721fa5da020991f04ca,0x8c810840021c04000cb7540a3394e3c7c92c1a83d2c59d22475b2a20a651090738361064860211d1f072b,0x16a24ef145d7328e9f4589a011111b0c4d2fb7d19096326f01efd608295aae83e8a0a0209d1f0988,0x668b400cb19a61c6ecfc043c6354191f2207942f847cd59f046943f5838e102098df0bbf,0x12e978c09194850c2a07981f04e0ad9c0c70b2b01068229a5076c66d4d801898df0d39,0x2537f63fe136f18961aa289189ac1050e81e4acec007b314de2826820989f0e4c,0x41de312b0046ee64860935a1099f19747eff7108d031fccb48cb221cfd06fd7e70eb2100209d1f0f59,0xa487fe3647881eff10d732bfd59c45219d45941202e420335612ab589afbf679798020a0df12b3,0x3714b3a492690601d5590902d4a8811c4bff1b744480a0021211215a4]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound1030 : YangTripleTransfer.Bounded 1030 :=
  YangTripleTransfer.of_cert (a:=1030) (d:=16) (src:=c1030) (by decide +kernel)

private def c1034 := YangPackets.read [0x1a7142a91a6096d3c81856350616da5e4b12919939774f3a81696901814df0005,0x3a1cb22d33a611d6939357b63520d16b26cce55d7af6cc14091f8d4e8c889120101d1f011b,0x102d71fecbed7a95f7bf1583fe86b340408d26b8d9a3a7835e1451bfb92de05901020df0366,0x3a1fb52b585e1710da2366649ac6549180649393c0f9cda99cf76738f51d020181d1f0610,0xc022264affd2daadbcdb0985f3c3830ca97404d373e0e6269aed7ef38e0181cdf08ad,0x123585fd1f4373b3ef00801c9f3a224ec8100c596c29a52a0ec548b0101cdf0a6a,0x714cf7f67a4f1a4852d02b95a3dcbd247f35e19499074767412ca283fdb601020df0bf3,0x14c2f800980a12814dd90c706946d2b385011681ac0d2ec0235d274a972010191f0e4d,0xf30ade6648a1008274d7a67d8004532edd352b885e60243f0611806915d08a320018215f10c4,0x7fe2596411e044fe4d178cf088e57ca014ec8a14fc90045322df1d333920181d1d1559]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound1034 : YangTripleTransfer.Bounded 1034 :=
  YangTripleTransfer.of_cert (a:=1034) (d:=8) (src:=c1034) (by decide +kernel)

private def c1042 := YangPackets.read [0x28350659ee7486b0806e1f9fd974c745e8c3c21a1eff7080be0e810149f0005,0x1d11f6f2e2aeff91025d39e4f608fdedeb591c971bc79a72bd24b6a098d01018df00ed,0x71870df0be4d9778206d870350b060a2ba0934d042f29618daa8b2001818df02ca,0x1e985e9dc0bbdb8a63a664e77c4a1872831d5d0c4d78c8f48fd6baec8ccc9c20181d1f0405,0x8cbff7561447df144c2240836022d70eba2fbf3860251d13d94bc0e100df20181d1f06e6,0x854d47e8bae4cc48245c02c6a5546e1404471b15df78a0b47fe80185940120181d1f0961,0x655a38bb769e44c38933d557bbf668b32f6ef07ca8e43f1f387cff018189f0c1a,0x7025145cdc2c8e00b710ffb69fbaa577391ff04781348d5a018101c9f0d58,0x334c0743ff435c7fa82af03ae08520a710cae358da5bdb101c12b480c98cc010211f0e8f,0x705bd983d7bfc9fab124e6e6d3fee5cd2408ebf66c02fdd48ff589e944cd0fc801020df1205,0x2e22c8424390f9995bca720189d091686]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound1042 : YangTripleTransfer.Bounded 1042 :=
  YangTripleTransfer.of_cert (a:=1042) (d:=8) (src:=c1042) (by decide +kernel)

private def c1058 := YangPackets.read [0xcb3622a0f6daa8d50c6add879f93cb571ea851dcc43430e547f010189f000a,0x510c047caebe590619335605650e7327b951b5acfcb01178ccc4a1d939420101d1f0104,0x1d9ad028eec8ac31f6bd14f18cd585c2cf14a0297ca8000712818949f0344,0xfbfd0b7b43f8dc7f63fd53d4f63bc01670c1be1a965211ca010185f03f1,0x28c10fb27b49d83f5c888cf3fb2f79b1bcfa993bc020c23377e7fb0a47a9bf30181cdf0514,0xf3a6674210390468a889283c0c84489d7c673c0b589e3b1d66918befc82020181d1f0793,0xe031c48901e44ce072ed32e956dfd820503220a92d1d44a0290aac9d4dcc6018211f09e3,0xc5175241081dd7830e4cd40f1c33d54af6084688004ece8a9022070880101d1f0d0f,0x175c00668221754a4c1073b69869ef6e1817e6175265576a80568d0eaea3c0101d1f0f46,0x1c0e093c016b22b1b9209752cd323460cd8b066edec1011007b07250c5c4919b88010215f1292,0x5f7fe370ac0f81894461729]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound1058 : YangTripleTransfer.Bounded 1058 :=
  YangTripleTransfer.of_cert (a:=1058) (d:=8) (src:=c1058) (by decide +kernel)

private def c1090 := YangPackets.read [0x392048e9905a3e35b8100150a83e1d1c8b14e0a93cdd36dec32301818df0002,0xc08902cc97e448dba0d52e76a90c4a983b54134893bc01b6d45d87353d2010191f011f,0x9c520c861ff75a1fb63fa0e83ec3b860146d7388144042bffee007d810101cdf0380,0xf1769dd8e1e4a978212c851100ed8f53ade6b77fc9c387898810189f0576,0xf8bb772fd2752011b336401260100c8301eb07d540612c1d4858303c3b030a0181d1f0670,0x12634a8055a593d8355c4bb871277e9fdfae3c7d43c10835eedd07fb454e0181cdf0904,0x69f4e84e0902188a2683c5b555035553471281c8e6757aa3f898ddd10a11322010211f0af2,0x7d44e34db1c73274c80ab4f7bb25da5c420c755a184921ac060123f9fc0101d1f0dc7,0xe8fc6ec9621a980ac63a285a9f98ea3ba26b948af4a5479de99b696d933f35000101d1f10a4,0x34d4798001bf71a0792b93500fcb9c5e33096594e4258642047ae09034a0101d1f14a4,0x2eb9990c38918e2e01890881718]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound1090 : YangTripleTransfer.Bounded 1090 :=
  YangTripleTransfer.of_cert (a:=1090) (d:=8) (src:=c1090) (by decide +kernel)

private def c1154 := YangPackets.read [0xea1b9ef2418de13b0f23ef237e7aa64f17d56830c7dce72c16d5818149f0005,0x217224dea1b2916f49f1f6014473a23c777b93adbaf58d22e155c8ba640080101d1f00ea,0x181d4eaa4185743c7efba8503781e938ac8a086c4013c00b00bd9d1a11900a0101d1f03b0,0xedfb8327d5049c3e596703380e4898369134c173ff76fd8c6f58bc9ef80181cdf0611,0x94b9cc1eca7c44a05a26f3ea3ce0f3961cb93075df16079375e86ea01818df07f9,0x67de64ec95c34f3c4e1e8287a1e0330d9bb37e0df6f4923eac8386acd01018df0964,0x9ac0d3af5ae3f74502484e6c05f6fd25c0e9a0067066072333b1c547a13ac40181d1f0b9e,0x67210441f52dbddb55d99c6a12081a2ea6e8c0e5da8fbf7b8df784c90559540101d1f0e73,0x6ca66cfd92c1076db0d061604233c47a291975d49063d83537d2416800614d980181d1f120b,0x172b95312e048f00781359fe49fe1737e02b4449b07eaaa42018a0d61566]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound1154 : YangTripleTransfer.Bounded 1154 :=
  YangTripleTransfer.of_cert (a:=1154) (d:=8) (src:=c1154) (by decide +kernel)

private def c1282 := YangPackets.read [0xeb3ec029c0f382361f70dce58baf20d5dc45800d5b3286d16810149f000a,0x33723fb99196f3dd06934fde09547fa361c9071664eaa0146a0b300408b0181cdf00ec,0x30e5eb40c330b181795b2f17470fb73fa11e7587b3c9f167fcb71b0181c9f02c7,0x30d2b9a9ad42cb14074bd6151c610d099e7ed8c0d1f70dcb1c3a4230a5f65a0101d1f042a,0x816070fd85e3b928e80c1a45ee3f63f41833bfb920abc7ca5242e3acebf7e1450181cdf0715,0x120ecde53d406c7ed6fe8b88f0b38717423c258162d1d7450c820f8770181cdf092c,0x91389a17f4a81ab7a2026cac83a3660d05d1d5f11acefe85551c4984501020df0ada,0x154bc0cdfdd5db924b156de0f208fc61fff50196ad57fa40c0610a2a90181cdf0d3d,0xd414caccae6444796eb3872e916bcaa7e5883efaef4bf59f917ac8b5e9802ba0101d1f0f8b,0x2164ffc0e27ab7189a56285fbfbb2c8bb9b14a75e8926ae154077d88df3bea1a1a60181d1f1386,0x35c1904011753]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound1282 : YangTripleTransfer.Bounded 1282 :=
  YangTripleTransfer.of_cert (a:=1282) (d:=8) (src:=c1282) (by decide +kernel)

private def c1538 := YangPackets.read [0x11bbfd543180252c3e3fea723de9e44f62cd1dd05e45282fafb018189f0002,0x1f7bec89d830b4de6f245f75f5be95d3e1f2a7452e8074658c8510c0c301818df00ea,0x185eb77f7fb469d920c3ec0a352b1d370a383bbfd9a0426b54d6a317b1c0101cdf02c7,0x1d17a1b3bc3a21c1e0b9d9f7a6c1c447c6cb3db600d42407efd8112cdd4891380181d1f050c,0x2fb48426b90aa0a52cace0076415e9073b5b056c22e886584a4f84e51e92aa640189d1f07a8,0x373300f2317addcd29fd81829998840932c2101af5e58321c0440324bb592018211f0a14,0x583facca2da57b9409243cdcff69d276d012dec84d778df78c2f284efe22501020df0c65,0x97be762d476b923557b99a1f45bed6181990260c5c6820792bd76f530ef6da5a0181d1f0f21,0x66d823094320208add3d307b1de9a0648c4c630def74bcca8d0884b67a900101d1f1355,0x17472624ca0186246b23c993cadfcaafe0189c8f1678]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound1538 : YangTripleTransfer.Bounded 1538 :=
  YangTripleTransfer.of_cert (a:=1538) (d:=8) (src:=c1538) (by decide +kernel)

private def c1027 := YangPackets.read [0x39f0532035381a662a22cfde03d8a02aee31ddec3da345a018149f000c,0x2f12eacb6224dd72d5ce2b5fd52c024010101f00e0,0x520d1c477f69e0ca2defd244f56fb39fef726c901383832120c09248801020df012a,0x1628ed0fdd421fbad040118ccb2c8431398f69de87a49500e429c31986400181d1f02fc,0xe33fa8eb86bb8f91f0a51400b67fe38fec54180cc9c22d4904f43e3040101820df060a,0x200050b0568b40d381208307067112deeead0424e0555a71fcde01018df084a,0x6cd5e6a40802a36ba8adcfb4b387e2f6d034e2c441632ca3002001018df098d,0x35a1040ba32736ea97b87476707907455111cec7537f4bbf28ce5447901020df0add,0x16bbeaa18360b1b7d4f63bdeff252b00bc0100661611a4005b0001018df0d1d,0x311d7650c33a41101fde530da8c3bc12088105427fb07ef04f7f190c8da1f2a13c010251f0f16,0x1ff896313021100c8f8027c9ab5381e97fe81f2ce91432ca7bef1e11132e7ec22c018211e13f6]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound1027 : YangTripleTransfer.Bounded 1027 :=
  YangTripleTransfer.of_cert (a:=1027) (d:=8) (src:=c1027) (by decide +kernel)

private def c1029 := YangPackets.read [0x61090a1510860008127d16966904bd199a65134e041880ba001018df000d,0x5549984c05e9e8a2803006afa0fec23056aa2902296810189f0128,0x818c2f2205662f40886e5bfe0f2402580c2112220e2501240081cdf0202,0x1419ab9de33e46fca650730e7ea905d00e644d85354eb6f6364643484242c0101d1f03ab,0xa682706266231445ca0200b5fb1d182a7fc42258bf9bbdf26ca3f720101cdf0752,0x3cc21120d6dd6d6280fd24aa8ac04840c1022176a6d2fe14c5042c00008211f099f,0xb293e8831445864ca05fc7219fc33270bc604437c31c286290406347e7aaa7845e0008255f0cb6,0x7262d611d1e74b8bf4ae5ff35eeb2d2fe01024cf13ef]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound1029 : YangTripleTransfer.Bounded 1029 :=
  YangTripleTransfer.of_cert (a:=1029) (d:=4) (src:=c1029) (by decide +kernel)

private def c1033 := YangPackets.read [0xc92688410d30c1e064a0d1136c7799a82b138c5d8c1e71034c901014df000a,0x1b308234ffee92ec70b1a3283b665ebb3d55d2ffb907dccd9e614334130101cdf0121,0x393bdded21e8d936b0dfcdd1f27edae6c2bb1d5891e61ffb251d5ecd83d271a401020df02d7,0x34490e9772c2b6a5cb1ef7d4508cbe8492551382a069180a54370001018df0610,0x249919db8d11744580c1068233a7ea38ed6e72f60fec98ff9ac7454e10101cdf07a0,0x18680424e1e266a884437eeb0baa2bac2fc0b7cce24f98110ba3c101818df098f,0x18895472d8a8e83de6d9b2b872758fa0b20180c901c127060cc101018df0af9,0x16a19afffd146c347f297f438090402464abffac4f70d1e8c1d1241b23418601820df0c24,0x14f77009ea0cd511fbf9a7fb15cff2b7f61b56ec402e3600884e4b00dc53601020df0f20,0x53a8bbac8bd42279cc49e04e1c1bea0a286c552a38a08df2904b14b45d8aa17070010215f1253,0x2f47213862a124e4ef818904b1729]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound1033 : YangTripleTransfer.Bounded 1033 :=
  YangTripleTransfer.of_cert (a:=1033) (d:=8) (src:=c1033) (by decide +kernel)

private def c1041 := YangPackets.read [0x50129800a6022a1eebbfdeff6510cf4066defed827e875afbc810189f000e,0x8f03ac0c0e83725d93444403b08c50302143feeb59c8dde8340101cdf0133,0x103c9b0ae4f9be80fe9110628643320641221092a669403410101020df02cc,0x2af3ba1dd3a5af3cca44039ae338ca2aa9a6122601641214c8c07a940081d1f04aa,0x5ffe0658b4851642c6f08489cc410aa5fd5d8ee440699d0b7fe0266e01020df0789,0x2bd42a554112b5e64801681984244c8006247ef39db0b427b59044900081d1f0af5,0x3454900884c867f4001a75159aa7e083160e1c1000028239809292d9431d90008255f0db6,0xe10c40448401c44a09c36e329aeacf784543bf84922949f801025551286]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound1041 : YangTripleTransfer.Bounded 1041 :=
  YangTripleTransfer.of_cert (a:=1041) (d:=4) (src:=c1041) (by decide +kernel)

private def c1089 := YangPackets.read [0x15acf3fa8e1c5080c7112402435ac4bbdea6e889b5bb59073e4501018df0013,0x2fd7ff888b4598c4c5e2169185401f47cdb389a42a014e8a5ad5100081cdf01df,0x3240cad92f943f2421a0182a481e75fc113f9372fa371ff407957f0081c9f03fd,0xbe2fbe7f03c7f33b8b65630044225141220c0701681c90245500818df05d9,0x1002423424062a00424243c5a19355d8e9c7f67d8cfed342382870001020df076d,0x1ae0c40899cb1e648cae9ba1d030248f9894331f5da1ffb25802800812008211f098e,0x440c604207c3062f084c3007e3b05619fd666802008b059e233de1b7e9839258008255f0cab,0xf40c44711f1722fd23189cf87f4cdb1b55529868010255112b4]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound1089 : YangTripleTransfer.Bounded 1089 :=
  YangTripleTransfer.of_cert (a:=1089) (d:=4) (src:=c1089) (by decide +kernel)

private def c1153 := YangPackets.read [0x1a240214c71c52421edb31abfb1ed5f8fe56777dce22868a1d9010189f000c,0x1dff425a8a367212f3fa0e7d87bd02a34d0d87f120a4b365bdf8fee4e9f178d90181cdf0122,0x3ea405d28245d8dd006b8745c903e7b2543dd4ffd16b9e2ed086c4bd3b108d826010211f033d,0x20ed4facee0dae3e800e8e0f6a0c59e0358a897da00acda03bfff7af501818df0663,0x383f24fc906dc884cc05107f34b33e7dbec983e92b200769adca7a9b01818df0808,0x2da00f66486f9ecafe8f05f7b85f156500daa3074e0032b64f10b0c030181cdf094e,0x5f990efbe061a3b3053a206d81699fd9f27c1b080fde3b8682594061f10101cdf0aee,0x169f6e1095c611993181de81aca9241842412a289aacd9bed736c63ab3a93550f200101d5f0ce2,0x23c7a17d93acd8127317e83ddde81c8271f5cd9d92fe919b13611a1134c9cae2cce010211f1218,0x1ff938481668f47824f3f499278be8afe01820cf1613]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound1153 : YangTripleTransfer.Bounded 1153 :=
  YangTripleTransfer.of_cert (a:=1153) (d:=8) (src:=c1153) (by decide +kernel)

private def c1281 := YangPackets.read [0x16101c0b90744e1bd1e46486635e7350640a40c03e62c0c9501018df0004,0x2109f1313fb5c896014ca622072689c283d4735e81fdce24c6200081cdf0122,0x5940a1200674301635c0d0bfc619632a420236a7c21067881433a6968008211f02ee,0xd8878318121c86107adca4be304934c4420e6a40434e121c61ca80101d1f05d1,0x3132aea0b410c4667769f805387e1ddf81312dbfe53fd5e0a0081c9f0806,0x32ff8051e07281fd1f426a2afeaaa3fe317f492006da000348824810249f097a,0x95188cf829c44d9d140d400195f1c97619fd666800009a2595625016e09a33db0010255f0d55,0x38800a3008923232fd52fe84a4aa78dc010250f14be]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound1281 : YangTripleTransfer.Bounded 1281 :=
  YangTripleTransfer.of_cert (a:=1281) (d:=4) (src:=c1281) (by decide +kernel)

private def c1537 := YangPackets.read [0x119440106b89446100537dd8353ba3c0c320c9090148a001018df0012,0x95011e454aa7f07a8115d4586e2b947fb5fa9861241821110050081cdf0122,0x24b089c28442e02436020b24bf951002b52440dcec512044b44488708008211f02ee,0x23186b34f38fe4c9f75fed44035d534472171887382164068fc1920101cdf0598,0x28c004a2a58858a8008402e636eeae82ba962cef66c8841e0f41fe0101cdf07b8,0x7cd29f5937d42460db0af73bf03b9a05223803b4980ac7add1010be828380081d1f099b,0x169f739f21d37a46cc05328e8051a5631a6f952c3f505d987e80df2020c6487eb8d0008215f0d58,0x1c248182223113021e78b873dd70c0af8c59dd70010215314eb]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound1537 : YangTripleTransfer.Bounded 1537 :=
  YangTripleTransfer.of_cert (a:=1537) (d:=4) (src:=c1537) (by decide +kernel)

private def c2054 := YangPackets.read [0x734a03501110cc4df023b106921606c2502132840be6946901018df0005,0x32aef4974e81a3c20f7f4d582a8b025856605500042008149f0113,0x9dcaff0aaba0c12c61064b09c80c2d5ae9879728a45a4aff78011326ec2010211f01e9,0x359cbf5a22e74e99df2694b0a44715b01fc0b90380a50d0094d401d2e62010211f057e,0x643999486fabb73f5544a0a7109886d732a607e808f0413d84b7cee80260101d1f08ca,0x3327b5528c0f11b920f9919bf66e44da953450e4294f3fc57bea480081cdf0c5e,0x7a94f5eff865a4661117265ed230345321ce331b2101546010c9077a676445f9fc60008255f0ec2,0x1c8c9e247236eb75b7f2a34010210a15da]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound2054 : YangTripleTransfer.Bounded 2054 :=
  YangTripleTransfer.of_cert (a:=2054) (d:=4) (src:=c2054) (by decide +kernel)

private def c2058 := YangPackets.read [0x303e5667017e5fa032e970d9db12451d928ed0ba520ca810149f000e,0xa7fd7ff980cb3113c9a5decd53d2f92c01102428a311622444280081cdf0112,0xcbf10862431b0522a2ffa17b643285403261c0091e2bb6aac85243860008211f032c,0x4407f40da42c16e54b9f3b7c9a2223952c78859cfaedf71370120c889d22008211f05f5,0x10c1221024049250152555222184cacf556bf9d7f6bc122d73f20a0101cdf0957,0x9a6a0bc0c1134c7bf4225ffcd129a882450f5f3624e294980837b4052158af0008255f0b29,0x191c394448270528216a8428d7eb39825f35b29a1c3a092766e0111648042020008215f10b5,0x72012041191c36fff6dc010210915ee]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound2058 : YangTripleTransfer.Bounded 2058 :=
  YangTripleTransfer.of_cert (a:=2058) (d:=4) (src:=c2058) (by decide +kernel)

private def c2066 := YangPackets.read [0x31ca52aa6ca8f67839fe847ee68237b1a63e8b2805e9a326010189f000e,0x432c408aa48764134dddec50feb7a1bb06227924bc80987145190081cdf0129,0x706b4b901877080ab30b963936111e250719c2498849f040ad0c580101d1f02fa,0xe32c78c37499861c9535fbf897bdeca494e42cc4ced8a21137308700081d1f050d,0x3108a0102c1825da4a2d8daf03a1c40a009d6008f85c4606d30e0865dc0101d1f0860,0xed57355c60149011533208d1542729ff4ae5df12900431abfe84fe00820df0b21,0x15eb11075b2f7d2512e9c31ea092461865c3a80c04a004a894e3a00b17550008215f0def,0x388c111c4741218aba4f0042b9d28e0a3279328407ba9c82e83948010215912ad]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound2066 : YangTripleTransfer.Bounded 2066 :=
  YangTripleTransfer.of_cert (a:=2066) (d:=4) (src:=c2066) (by decide +kernel)

private def c2082 := YangPackets.read [0x351115672eee5e5bdd0aa7d92b3d8183d165194b6c1aae010149f000a,0x1dae66e6eb9aac2ff3205f2588b3d0ac1fd4bca218a34449230049501020df0115,0x663d20276857dd077cbb90eb9d25ee21bc114e052189810149f033d,0x152995c05c309a9e275202ed73251122684ed52d26b7b4d420020508a00081d1f0414,0x2494a3ee7ad0a8b80b1aef391f11036a859c5010e69a3fea331450542ad6ba008211f06fb,0x8b839cf31331558ce01b003a265549e6d520992df739d70608940101510970a00101d5f0ad2,0x18223889cb1d3fd63d87353961142a63f2da0e5007e4960c6627b0008375eaceba9870010215f0fc9,0xa1084001755]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound2082 : YangTripleTransfer.Bounded 2082 :=
  YangTripleTransfer.of_cert (a:=2082) (d:=4) (src:=c2082) (by decide +kernel)

private def c2051 := YangPackets.read [0x2001037cb40c324d19bf2b14b0d1ff0a0702f4e52c30008189f0013,0xd5ee158f85a1698a8bf9092033c036d6e37ea2200020c10220a00218008211f011b,0x9b9cec0b081828a089a613598cf02512c23d922102847550de60608041810008215f0421,0x9b087a97fb928000c19038630c7aef7f42804700d7494d833a900200008211f08c9,0x210c01108dd38e3c009bbfae74e910f017927892a6104d28b27845f94d020000060008299c0c59]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound2051 : YangTripleTransfer.Bounded 2051 :=
  YangTripleTransfer.of_cert (a:=2051) (d:=2) (src:=c2051) (by decide +kernel)

private def c2053 := YangPackets.read [0x294486f520fec82fff0dc95886317b1ff4403004d933f0416810189f0026,0x12aeb3a3851a410d5f7745d806e15954884a0a56294e010149f0122,0x4fbbdac8cee3283afe8dfc06dee2a401092250a30b580d0082890081cdf01e7,0xcdaa30e3910daafc6e570a80428a4cb9628cb46771484dab02fe57b62baac010251f03cd,0x1304b10636458f2a87feb16243632450cc11ea272911800d67541a1f1a52010211f07ea,0x3138a03c6fcae27c4f75ff6164a7f3b30848986d86275a89f318594ac2c82e8008211f0b01,0x102211bc0234165e42ba481416b36f24b401159fb082c46700000727c0ed3c61e008010259f0fc9,0x78e26e8101084173c]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound2053 : YangTripleTransfer.Bounded 2053 :=
  YangTripleTransfer.of_cert (a:=2053) (d:=4) (src:=c2053) (by decide +kernel)

private def c2057 := YangPackets.read [0xa2c921a6280024b2884361281313bc9ddd5a0053dc69ce2c00818df001c,0xa419eec9fee7103550521224a314ac8a551b4342f54e8e0f812920081cdf0142,0x22c22046e33cff45ba32774256e9fd55208c737ca19a4f132104cc0a20ec0081d1f02fd,0xa10c32c27e44a118106b3eeb38c77e98898314308abb4f6fe6209626e20101d1f0661,0x1d610624084069a710201a79feec8fbfc17bfd2a90eec5b14e514e01018df0985,0xee36b10b76cff603f90d00defe15254c004530039039710d729294276472008211f0b66,0x30d5117e8085d7d56f3fe68f497e2b9a58088021c3a831de78f0cfdb46040868b088008215f0f84,0x396a1f884899410104a1733]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound2057 : YangTripleTransfer.Bounded 2057 :=
  YangTripleTransfer.of_cert (a:=2057) (d:=4) (src:=c2057) (by decide +kernel)

private def c2065 := YangPackets.read [0x6a857c9788838900ca50492c82483fd017dafa097910d0d4a02710081cdf0027,0x2194260510d3493d8084b16256ab83dc023a431aa375bcde00818df019e,0x45b2dddc881d58e7fbbf221320ce97f73fe857421875456a32885c0101cdf02f5,0x56aeb511555b4f7f36ff71200a4d9cc8f8a8e4debbc57208461871000820df054b,0x9f37f43f38421c1841b5498459accf28440d203810023e845467563c010211f07f1,0x23419031dc60b198200190110c7058f4c78c04083224f4e7900c52e4198240008215f0b03,0x34c97a80968a0e7d16d803006132f0c4e3c5a63f00b82550afc2330252282850008215f0f92,0x1c40c08a0a0411c47e3a75ef8e14dd913cf2ca24010215314e6]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound2065 : YangTripleTransfer.Bounded 2065 :=
  YangTripleTransfer.of_cert (a:=2065) (d:=4) (src:=c2065) (by decide +kernel)

private def c2081 := YangPackets.read [0xe3868d9c24e4a3086d00083970ddc1717147896bd9346df600690b01018df0020,0x38e081dadf47812ee7dd3464c6fa02290716f27c1758bab52f9441c701018df013a,0x2d68f626d72527603edc5fdf7ddef0ff53a70c8c4209c39cde927010189f0314,0x2677b32c0cedef0ae18c8befa5fffe960e2f4ba162bd233b3193072130701818df0426,0x2944581ab07f12bdf1920e40acaef9341f38d90a5051aac3e6334c20101cdf05dd,0x680a558193830b34f7122bdb963b4460dbec15f68d5066e13efd27de7701018df07b9,0x436732c55cb52769220713e5468ebc87444642445b3e19d72b04295312018191f0993,0x187ed06223e1ce0da810214972641381e82177b8688cf8af4ad2000010e224c9754010215f0bcc,0x6711464846b6e0aebc259089b9f5a2ddd8bdfe665dbba1cb652401018df10d2,0xf11f88fc7b7cd5634538729585476f242ab6fa80c22a01263cd1d86107cb2a82b4018215f1287,0x1726d517e14189046173b]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound2081 : YangTripleTransfer.Bounded 2081 :=
  YangTripleTransfer.of_cert (a:=2081) (d:=8) (src:=c2081) (by decide +kernel)

private def c2113 := YangPackets.read [0x3c3920653b34220c24b4cc495c0d2007da1b9a9b86bf7db67070bc701018df0020,0x632965d5a4a424a7816f213e46da9dc257c2133d1eebda7d72bf9374410101cdf0141,0x18805093004228518026937b17a0fbacee019d14711e08a289f6c93b88e860101d1f0346,0x1955aea0700bba6318d1d023ba4324e6b46d745008a3f270810149f0580,0x9222ead449f42b7ef6370fed7e5b6d3c03486b08b88bc623b82018189f0630,0x3366a197404012072248749141e071ba2c37ac2908e377cda888f881272e018191f0744,0x4c9341042a1de8f3d4700e72dd0cc481af010f40808d1ffd73232311cd0400010211f0984,0x60858c9e4308ff0117149fc8ae100208a8d108d36a0ca95b0113dd4200ac5200018215f0c5e,0x34305da1bfa6ced508e0648e884a98e9c4d0a21080383898d4e374af2f6100010211f10d9,0x6668b1022723e47530a5119bf43f40f2a23bf2c01dd2facee2e907fc2cee93461a018211f13b1,0x1a1904001755]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound2113 : YangTripleTransfer.Bounded 2113 :=
  YangTripleTransfer.of_cert (a:=2113) (d:=8) (src:=c2113) (by decide +kernel)

private def c2177 := YangPackets.read [0x20d208022311600908538f5020f8369e258079018b5a9308501018df0020,0x558050f6033dc8d74200ea371b9af3286feb6001bbadafabe4fc99101020df0142,0x668ccee53062985e833688e3f748428bfc96afe231993fb1a354aba20101cdf03f3,0x5a7188112a43acbc4a3047910450c8507a63208879c08dbb1d97feb8010211f0667,0x1c7f49df239a97a9ffdc460844984200dac091a362a383dd171020081cdf08ca,0x1f7ea5cd978488621504401208bde52155de6b61c560860088a316cca0081d1f0aab,0x2052e2ea128003ae8fe88139e004060ea0923c63c1596f24bc442425977effaec60008215f0d69,0x1c440281223888c33848075edb7968e58e04f801021511438]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound2177 : YangTripleTransfer.Bounded 2177 :=
  YangTripleTransfer.of_cert (a:=2177) (d:=4) (src:=c2177) (by decide +kernel)

private def c2305 := YangPackets.read [0x1c403880006688e03480ba3c1f458d665bd206a71380038c500818df0013,0x103fd22651520213931d5490190335d00aba902aa71a5f54503229eb4c008211f0158,0xca09299505a2092d21553d143f17164b1eee8f67ecbbff321ac2f0120081cdf03f2,0xe49ca6717357ca009a90286af9e398dd1171e99a44c30c6b29e8dfe82010211f0670,0x3e1dfef77fa25c52d081d220960cd817a50082829e010209f0937,0x6b48b2a913fe88a5f72d11bdff4459c0cc17000031066aa6945eba80080022028f0008255f0adc,0x62250ef34f2858414b94c7ae2b5119c48edfe9310b1dc434c452e0c5505a400494010215f11ba,0xece5ffe2a1010061739]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound2305 : YangTripleTransfer.Bounded 2305 :=
  YangTripleTransfer.of_cert (a:=2305) (d:=4) (src:=c2305) (by decide +kernel)

private def c2561 := YangPackets.read [0x6263fa90830481084650002349b0ce4fab26af47818b446c800820df0010,0x7349053ff4d4214048acf7fc609468a4023be711a9d490e0c00433444008211f0204,0x7ddb58c2e7601d803314b50ad6e952f11e08c0106a8701851fb0e14e40081d1f0542,0x1663e27def28021002c6dbcc4fe50040c927f5a40061491dc68010e1fd07900008251f08aa,0x580202020d6f2f5af40c2053ce224bc14edc78cbc1192d86502000825960ec0]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound2561 : YangTripleTransfer.Bounded 2561 :=
  YangTripleTransfer.of_cert (a:=2561) (d:=2) (src:=c2561) (by decide +kernel)

private def c3073 := YangPackets.read [0x260d00952c044401f87a8ff46f2fcb90ff04d0a28258320081c9f0011,0x2821950e484a8bf8d090204f4073fea483043860a1107099cb750a54c008211f0158,0x1530f9d0009521d392de01224ce78a7130100163d0d41ee06453e3d5063c80008215f0439,0xa5a7d07ecb49fbae5b68a9f08e134fe08a024000636c72ff04201200821c120cb010008255f0944,0x4200290020888aa7f3833efb4a7f90341ba6f94641b401930008255611dd]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound3073 : YangTripleTransfer.Bounded 3073 :=
  YangTripleTransfer.of_cert (a:=3073) (d:=2) (src:=c3073) (by decide +kernel)

private def c4099 := YangPackets.read [0x11120bee774f6ffd00ba6c7bf834b80136d83153ca850008189f0004,0x33ec0900200673ca5ba1b1a8400238556cae00d280ef30128a08000081d1f0122,0x160ee4b889a4c5a9ad39290089a43e0070c9886a6443993264b30828502718008215f03be,0x1d5047f08b365fa09601f383b042bcf3ef80481890ff00e060608100160461a379c10008295f08ab,0x180042000922329fe99f709ea9ff649b8031d32a65c70008255411f6]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound4099 : YangTripleTransfer.Bounded 4099 :=
  YangTripleTransfer.of_cert (a:=4099) (d:=2) (src:=c4099) (by decide +kernel)

private def c4101 := YangPackets.read [0xa300440300265d06877ea500a00b3790d80c28856740200818df0005,0x343900004341037ec1087a7d9109656eccdfd32a412a008189f0136,0x3a415b1fa8f1fdb24711f63f12708b268cb08309b128681f63482080081d1f0230,0x249fd22e0c00a041ce21350130449b77101ac604907b03d093c1964b6789108008255f0596,0x20004a911c8600f5ebfcac7f46bfc2601897f618c867d8805f840400c000829590af7]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound4101 : YangTripleTransfer.Bounded 4101 :=
  YangTripleTransfer.of_cert (a:=4101) (d:=2) (src:=c4101) (by decide +kernel)

private def c4105 := YangPackets.read [0x1108e43530a276a3fe8f2f2edf87a3f428b62c90aa726ea3008189f0005,0x59797ee2d9ff04da045d945fdc0feda313fb2a40411150109848101c9f0128,0xd177ac526287b5e91fc5b2d6c0280240449c470ca44040fe95c03d0101cdf02a6,0x6fd6f08a88c9d303220be91af328000aa881047447ee59120c725bc600101d1f0472,0x3d437b712b0258460444030f5fcefa264222e67eb603948420c782d021c0101d1f0734,0x413a77fc49b1fc059b0480274628602cae531a45695ef18631336b41741c008251f0a5f,0xd46381d947ab153f6541562e1830995c024003384d3e51084d0b2a4314090698084000010259f0ec8,0x49878e22c1010471736]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound4105 : YangTripleTransfer.Bounded 4105 :=
  YangTripleTransfer.of_cert (a:=4105) (d:=4) (src:=c4105) (by decide +kernel)

private def c4113 := YangPackets.read [0x251211100089d6ee3717c8e4c4f368380a08026524e6566100818df0005,0x21d8e0196eb12b000b32b2bb375e6b9080c861de3f8102510801018df0133,0x60317a23cf1dec03ab01f04593e80073082be86ce0c77010149f0293,0xbb4518548b82b4001d380e37802195029c26504d15a0b0132fa5e840081d1f036e,0x4a8218001d3fed324308aec3f28eb0d6aa016f33956046c4600598c32c008211f0632,0x1d30f74a1898ac722efaa4287540e46157cffb6008240048418020f29a6e842820010215f09a3,0x12f02fa2bd05604c68870d0605380d1800010703049738c200b3d72608781c1c784e0008259f0eed,0x6010c576445e7f810144c1719]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound4113 : YangTripleTransfer.Bounded 4113 :=
  YangTripleTransfer.of_cert (a:=4113) (d:=4) (src:=c4113) (by decide +kernel)

private def c4129 := YangPackets.read [0x1c7a6b6293280295ac43122088210000621b667a8142d8407cb20840081d1f000e,0x14c1fb1c4c006424661852c90bf73b02b4e9ed5da1b3e4510821a801018df0218,0x2353c8800b0575aa9710b3d0b042230509251ad80039a2a201018df03c1,0x75db89200ddf709e856511f73fe932622459a0839d4af702db10ae0101cdf04fe,0x8e4b00e00c003cd9abfd2918efe6f160ab418a1c54104541c4150fe01020df071c,0x1978414b9425bf25e535dc24a007088b915f820c8902428a002220044488f86988008215f09ea,0x90379af86d3bbec714f4280019c08302040c92c8e04541975e3be648f2ef8c6d8008215f0fa9,0x5122bd1e3e7fe42fe81020881608]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound4129 : YangTripleTransfer.Bounded 4129 :=
  YangTripleTransfer.of_cert (a:=4129) (d:=4) (src:=c4129) (by decide +kernel)

private def c7 := YangPackets.read [0x107b376d47f2fb0036ecd8079355c104d91161b53042008189f000e,0x1b4e1e105434fcb04800200002232104201202008149f0118,0xc2dd27a20450011016c52ca7b8de40013cf1401518200009c600081d1f01c7,0x81259fd983040c0010ad168a7f35ca38cf7c604088a28628d9710d3a0f44206064008255f041c,0x140e729fda436141f0809672690d348ce2a206045e6000829d20afa]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound7 : YangTripleTransfer.Bounded 7 :=
  YangTripleTransfer.of_cert (a:=7) (d:=2) (src:=c7) (by decide +kernel)

private def c14 := YangPackets.read [0x2028521802109011b1455a48b8b82223bb1521ef010a52600818df0014,0x109dfc4810806011912300b88c4e036276cc48e492a00040081cdf0143,0x14dee77184b14c7f08c1924b99ed4efd69407b580e982b20451e944607db4008211f02a0,0x8201020cca2384d84644002000002533f9c0da2dc630079e9c3052323ba95c0008255f06d3,0x3036a0138bbca8ac0e1b0f8909db02308c81a888bd7c830000829d30c5f]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound14 : YangTripleTransfer.Bounded 14 :=
  YangTripleTransfer.of_cert (a:=14) (d:=2) (src:=c14) (by decide +kernel)

private def c28 := YangPackets.read [0x12e91004e0264345e063f52ad60421d0cb9967e0159064c5d0ae00818df0027,0x12267e4f8204105a900d1eac1d2d0b91f1710940008461788400818df0204,0x2408f48610b6cb25e53f48001709bc2d54e004d22a42078c2e711010160850008215f03ad,0x31408180105fe03180181494fc2042012fbaaacbe5c1030e040882cfcc7a0ae8008255f091f,0x3760d40f3ce355850441fd886978590ce8080089502000829920f5f]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound28 : YangTripleTransfer.Bounded 28 :=
  YangTripleTransfer.of_cert (a:=28) (d:=2) (src:=c28) (by decide +kernel)

private def c56 := YangPackets.read [0x40f997889820976c11108f5065c76cc962840022288a5f9561868a2a00081d1f0045,0xc827dfd8f7ffa11504071132a8875c89514787bbda49cbe810149f02a8,0x9b2224b333740516a6a763293009100caa6798f4342da10901018df03ab,0x62c0083884918268956cc0d5f3b54269919d68082cd405221cb24262737120d80081d5f04e3,0x98b020b4e3a80ee100641debd340060811182064676dd3b9724e8f840640220008215f0923,0x1cdca29180340494d0f89e96640010fb888210ca0d4cf78c688ea391f3bc0081d1f0da9,0xb4e6feb30145f71ce41433ada2209945c1a02d1f8e30800187cb00895a420008215d1188]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound56 : YangTripleTransfer.Bounded 56 :=
  YangTripleTransfer.of_cert (a:=56) (d:=4) (src:=c56) (by decide +kernel)

private def c112 := YangPackets.read [0x448a10a03c179010473168628cb1e644f28084458c07a256ce13700081d1f004a,0x64d82888ffaafe8a7c19b807de7f464a301231207a4be5008189f02f6,0x51401481883d9cc2074028cb5c020652a1447c8c089328b12840081d1f0448,0x14b6fa4c3df45ff53a4154e150fc2d0909542824a70c83072518420485c008211f0673,0x25ec583601e11d01b2c926f6e3e5eee4a96ce9a8a614d458f85d2a9866c19620008259b0aff]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound112 : YangTripleTransfer.Bounded 112 :=
  YangTripleTransfer.of_cert (a:=112) (d:=2) (src:=c112) (by decide +kernel)

private def c224 := YangPackets.read [0x204da61454091e7badb6124a2aac2b907c05541a01c048c515e02070ab40081d1f0031,0x10a63bb94a4a46c1d0e62cc149ef3fa0514448ab827d10010189f030c,0x74040c5ce62220801410431dd055350a3290023bce828113266ce0008191f0403,0x412ee908174a440d43ad01015727aca34142904113886c490d01018df05fe,0x20cceffbd7f0015e0733e85c0f36837033a22f1255b124c04b6a894e0101cdf0752,0x8c487cb81d34a0202f104795eca925e8212af0d5200d85350f9b1d3564db840db546b40008259f099f,0x44d7411d464b7a55c045c80b51246cd1c1193043d14235cfa63a47587888008215f1289]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound224 : YangTripleTransfer.Bounded 224 :=
  YangTripleTransfer.of_cert (a:=224) (d:=4) (src:=c224) (by decide +kernel)

private def c21 := YangPackets.read [0x11048880bedfb7fecd00a05ec7ffa134b04a78211b7843008189f0005,0x30026d94b8127e889f8170a1070697d11d3f47cb024008149f0133,0x35811040f5fced1bfd2ade73832572230873d338c24201095506f08000008211f023a,0x282929f8200106231fdf4702d0ffe3b45b8258200b16961c060867863c93900cb2c34008255f05cc,0x201143bda92a6381a7ee0664000750100800e6440a2000825d30d6f]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound21 : YangTripleTransfer.Bounded 21 :=
  YangTripleTransfer.of_cert (a:=21) (d:=2) (src:=c21) (by decide +kernel)

private def c42 := YangPackets.read [0x300489204c1c9a5b608ff870ec04937b421e49678587f008189f0014,0x7184482a56ed947a0d831114ff898a3fd2fb3f3bfe01090200040081cdf0136,0x5cfbfc02244837c9ebdfec810675d1354b0621448818a700fbf90000820df034d,0x80001044283fc610e192fa9198b1f58d648ff5b139023db9dc437bf01033c008251f0612,0x20c3bfad768c8b0a127ce7cf869ba4fe0c88c8f04000829900b05]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound42 : YangTripleTransfer.Bounded 42 :=
  YangTripleTransfer.of_cert (a:=42) (d:=2) (src:=c42) (by decide +kernel)

private def c84 := YangPackets.read [0x13be69a4c04664e0800a5005a307cc069ebf801cc4f3601038a00818df0027,0x9c8bbf27baa27049815fb34b06ef40ba40008822005daab88000818df01e6,0x596a928029d1199f2820802124801987bb0f5fff9432a39b34f2dc0081d1f03e0,0x8b6d2a9af5306a201299fc1421c41cf366080307b4ea040e75d004687b184030008255f065c,0x73cef59715630ddd20530ec70b26dbb730812242b4e04000821940c59]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound84 : YangTripleTransfer.Bounded 84 :=
  YangTripleTransfer.of_cert (a:=84) (d:=2) (src:=c84) (by decide +kernel)

private def c168 := YangPackets.read [0x43e72584131080b4e3d39c4b45629143090ab28c2c46a20425295c0081d1f0014,0x8c6732ab1d27dc0240227d00f000c02115774757560e00600818df0296,0x22040404011a63a1e94fea21d45835f4062d70b088610f18afb0b6e740008211f0427,0x108d47d7628d6b3dd2bffc3042020300dd537b6b8d80001718c106ac0e6f050e8008255f07b9,0x1809bb70f66c91ab95237730c605aa0b2601819d5302000825930f5f]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound168 : YangTripleTransfer.Bounded 168 :=
  YangTripleTransfer.of_cert (a:=168) (d:=2) (src:=c168) (by decide +kernel)

private def c336 := YangPackets.read [0x42735f2773bd0856cd8c80df538112345dd887513e4a9bbc86e00818df002e,0x3a7ffd5203904a5cfec332c35ca141909c0ec1c9e8c9980e9800081cdf0243,0x804e08c2a4c52aa225192e50c118528300804304a11d2ef9fda580081d1f043a,0xa0a75f09612803314384e44304014fbd6bd8cc02615deba3b756a07c0081d1f066f,0xf89a9d9e53d3811d4e2cacc277c5981116c7c36f111eb020180c000829d509a3]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound336 : YangTripleTransfer.Bounded 336 :=
  YangTripleTransfer.of_cert (a:=336) (d:=2) (src:=c336) (by decide +kernel)

private def c73 := YangPackets.read [0x19a44404de14eeb243f6f78fe99706e041f4000d24dc3008189f0005,0x16e718a10f3df210290306194f99a08027c240e3bca1b280ec7086100081d1f013c,0x601c6bc5141002540451111e284024749a958c900f90497f03c8f70008211f042b,0x1843041866aff397f1001afb610f62e7bdfb94bf0244000ace2b2a52d28008211f06e6,0x47829f16240034fcfb8e056a02914a945ac9f261a32e9c3f8603013152abd0008299a0b08]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound73 : YangTripleTransfer.Bounded 73 :=
  YangTripleTransfer.of_cert (a:=73) (d:=2) (src:=c73) (by decide +kernel)

private def c146 := YangPackets.read [0xec9a17f6080a53086138191829347d501819819317655438a0081cdf000a,0x15fa9aa327e847aa0826d980dc1f91541bc1ab04000108447cdc800818df01e6,0x1800104400c301100023d72ee3036d1eaeae06085cc1c68418879a103830008215f041c,0x117e28a450ace7968ac51404289577ef218916ca4026c30e9000f0d2c21d8480008215f07ac,0x18102be713e8c70ebf4c90bc2b8071c2400f020cf0254856850a000825960d67]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound146 : YangTripleTransfer.Bounded 146 :=
  YangTripleTransfer.of_cert (a:=146) (d:=2) (src:=c146) (by decide +kernel)

private def c292 := YangPackets.read [0x2011207309dd1c4017e012800a09402b7fc5e8eeea4d5b801360081cdf0013,0xc7b9980421018a27a1764f069091b27f60902018047710880081cdf0203,0xd88e6e7e531c4f8deb42204b14b5af24512bfc2282396940110045370008211f03a6,0x8a47f2830032fc571418304004935f36ae8004f000218319761c604106150008255f0775,0x460dc6fe540ca8e5c131a7ce102c709ca040885c8dfa27c5a70c1f04000825980c59]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound292 : YangTripleTransfer.Bounded 292 :=
  YangTripleTransfer.of_cert (a:=292) (d:=2) (src:=c292) (by decide +kernel)

private def c584 := YangPackets.read [0x8a468bfd1fb00a3444990b51145340c0707b986e0dc077a3160081cdf000e,0x18fccf953941a219100a133e15202839ef2011d84f0db500608cd4280081d1f0204,0x40c1c01cc50e86a7c67862a8086501a04a0049c671a4641423057c0081d1f0515,0x4cbbfe81edfccf8011030050c3297fdcde453b000d8b96a21dd4a932239d0c008251f07b8,0x200220a3eb86b45448a0ccc5f1e9b2f63912187c8a7df39c7df27500000008259a0d6d]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound584 : YangTripleTransfer.Bounded 584 :=
  YangTripleTransfer.of_cert (a:=584) (d:=2) (src:=c584) (by decide +kernel)

private def c273 := YangPackets.read [0x184508c81180613333b479324916cf128d74900109b40200818df0005,0x14dc201b77123833191a313289fc0003886679390ded402e4c80081cdf0183,0x2064bc6de54850b0130470508820e32e78191ea7c67a9788109e819100081d1f034b,0x1824f0fe630a8ff782503f8cc683c530db62c5488e443043b38c6fe277bca4fe54008251f0669,0x80c021411151d9c7cd226c4a92778d1a50100108000829d10e7b]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound273 : YangTripleTransfer.Bounded 273 :=
  YangTripleTransfer.of_cert (a:=273) (d:=2) (src:=c273) (by decide +kernel)

private def c546 := YangPackets.read [0x8c0110c6308c8a42cd01bd5c9c4e430900bb2045c0d400818df000e,0x36ad3a004300211033bdc577e23496018125ea624aca182202082100081d1f0133,0x1167276c654af84519084216fa843ff7360819240c88131502dc10008211f03a1,0x4097931fe50810ca07f5006badd4f80d4070ec91fe86211b4c3590062094dc008251f06d7,0x4306e8ad0e2183062f316da2578003da83010b064000829d20d3c]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound546 : YangTripleTransfer.Bounded 546 :=
  YangTripleTransfer.of_cert (a:=546) (d:=2) (src:=c546) (by decide +kernel)

private def c1092 := YangPackets.read [0x332722806884a8908e6d683c5b200737a81804076289935000818df0005,0x2212314893052ff81bdfcc6c9600c456a8002370109b8d911e0081cdf018c,0xb3d01011460a2222cc2f8400571a69d0fd8f49a59a79cac82142d2c0081d1f0382,0x40c2084fbf98110f2820dadf5395f28b5fe24c51e28e002c2fc4d27b1300008251f066f,0x48041451f2ef78ba614bdb352290b8c192a05e39e49f1af02283af000825960b2c]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound1092 : YangTripleTransfer.Bounded 1092 :=
  YangTripleTransfer.of_cert (a:=1092) (d:=2) (src:=c1092) (by decide +kernel)

private def c1057 := YangPackets.read [0x188900c404415934decf310801665308660d924424024e00818df0005,0x31e20010020020cb2433db902c556935c24087a41865c85e900f280081d1f013c,0x83702e740cfd2210420b80638f303b553d000240601a985505125780081d1f03a3,0x8bedde40612ef3f24180080490c5958550e787a7f2c3192a5069f242170a6c70008215f0661,0x307014123d0633f7a042ce1a395a412026385b75d21a9a000100c000829d60c55]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound1057 : YangTripleTransfer.Bounded 1057 :=
  YangTripleTransfer.of_cert (a:=1057) (d:=2) (src:=c1057) (by decide +kernel)

private def c2114 := YangPackets.read [0x5508856632e727b155ffa1aa32e1d1ea6277bbe8675d4ee0101c9f000a,0x6840d95ee180100c91c392b699a5b447c0648b79c5c9d6ba951722080081d1f0141,0x140f65cbf66cb2c6f2c7ffa02160b68d6ffb33fb21bff859092ac20101c9f041c,0x1393d91763ab8ad759aeb084e500b2006010590604c19026c01018df0640,0x2e182657bf2bd8fc618280e2c7f94238106b2e53ef381e98ac61082901480010211f0775,0x8957cf4948314568bc4540a8a11c06098c8b82b6fb32034cbf42002040e693fc0250010255f0afb,0x4200b43929f1c70c43a0129e30ca0b4ef6c11a3a8a69e984deba392a022249f0008215f123a]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound2114 : YangTripleTransfer.Bounded 2114 :=
  YangTripleTransfer.of_cert (a:=2114) (d:=4) (src:=c2114) (by decide +kernel)

private def c4161 := YangPackets.read [0x2600821bf07bbc8e8bd02001d0322040050c213002b200818df0004,0x1c8c524818200435bd3084126c3c1bdc204d04bc029419ef61a280081d1f012d,0x3086c221110223589205700e0020b4be3703316a843c802221d6002a0081d1f03c1,0x11a9bfda30410003c72fea7098e47a2fb56083203851437ee63527b6c64838008251f0663,0xb028081981abb5433ea9f864e012e1cdb34d8b405e66e8500001af02000825980c5c]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound4161 : YangTripleTransfer.Bounded 4161 :=
  YangTripleTransfer.of_cert (a:=4161) (d:=2) (src:=c4161) (by decide +kernel)

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem escapeCases (a : ℕ) (h : a∈YangPairEscape.escapes) : YangPairTransfer.MaskBound a := by
  change a∈[17,18,20,24,48,65,66,68,72,96,144,272] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact bound17
  · exact bound18
  · exact bound20
  · exact bound24
  · exact bound48
  · exact bound65
  · exact bound66
  · exact bound68
  · exact bound72
  · exact bound96
  · exact bound144
  · exact bound272


set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem bound80 : YangPairTransfer.MaskBound 80 := YangPairEscape.close escapeCases

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem pairCases (a : ℕ) (h : a∈YangPairTransfer.representatives) : YangPairTransfer.MaskBound a := by
  change a∈[3,5,6,9,10,12,17,18,20,24,33,34,36,40,48,65,66,68,72,80,96,129,130,132,136,144,160,257,258,260,264,272,513,514,516,520,1025,1026,1028,2049,2050,4097] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact bound3
  · exact bound5
  · exact bound6
  · exact bound9
  · exact bound10
  · exact bound12
  · exact bound17
  · exact bound18
  · exact bound20
  · exact bound24
  · exact bound33
  · exact bound34
  · exact bound36
  · exact bound40
  · exact bound48
  · exact bound65
  · exact bound66
  · exact bound68
  · exact bound72
  · exact bound80
  · exact bound96
  · exact bound129
  · exact bound130
  · exact bound132
  · exact bound136
  · exact bound144
  · exact bound160
  · exact bound257
  · exact bound258
  · exact bound260
  · exact bound264
  · exact bound272
  · exact bound513
  · exact bound514
  · exact bound516
  · exact bound520
  · exact bound1025
  · exact bound1026
  · exact bound1028
  · exact bound2049
  · exact bound2050
  · exact bound4097


set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem tripleCases (a : ℕ) (h : a∈YangTripleRegions.first) : YangTripleTransfer.Bounded a := by
  change a∈[11,13,22,26,44,52,88,104,176,208,19,25,38,50,76,100,152,200,304,35,37,41,49,70,74,82,98,140,148,164,196,280,296,328,392,67,69,81,97,134,138,162,194,268,276,324,388,536,552,131,133,137,145,161,193,262,266,274,290,322,386,524,532,548,580,644,772,259,261,265,289,321,385,518,522,530,578,642,770,1036,1044,1060,515,517,521,529,545,577,641,769,1030,1034,1042,1058,1090,1154,1282,1538,1027,1029,1033,1041,1089,1153,1281,1537,2054,2058,2066,2082,2051,2053,2057,2065,2081,2113,2177,2305,2561,3073,4099,4101,4105,4113,4129,7,14,28,56,112,224,21,42,84,168,336,73,146,292,584,273,546,1092,1057,2114,4161] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact bound11
  · exact bound13
  · exact bound22
  · exact bound26
  · exact bound44
  · exact bound52
  · exact bound88
  · exact bound104
  · exact bound176
  · exact bound208
  · exact bound19
  · exact bound25
  · exact bound38
  · exact bound50
  · exact bound76
  · exact bound100
  · exact bound152
  · exact bound200
  · exact bound304
  · exact bound35
  · exact bound37
  · exact bound41
  · exact bound49
  · exact bound70
  · exact bound74
  · exact bound82
  · exact bound98
  · exact bound140
  · exact bound148
  · exact bound164
  · exact bound196
  · exact bound280
  · exact bound296
  · exact bound328
  · exact bound392
  · exact bound67
  · exact bound69
  · exact bound81
  · exact bound97
  · exact bound134
  · exact bound138
  · exact bound162
  · exact bound194
  · exact bound268
  · exact bound276
  · exact bound324
  · exact bound388
  · exact bound536
  · exact bound552
  · exact bound131
  · exact bound133
  · exact bound137
  · exact bound145
  · exact bound161
  · exact bound193
  · exact bound262
  · exact bound266
  · exact bound274
  · exact bound290
  · exact bound322
  · exact bound386
  · exact bound524
  · exact bound532
  · exact bound548
  · exact bound580
  · exact bound644
  · exact bound772
  · exact bound259
  · exact bound261
  · exact bound265
  · exact bound289
  · exact bound321
  · exact bound385
  · exact bound518
  · exact bound522
  · exact bound530
  · exact bound578
  · exact bound642
  · exact bound770
  · exact bound1036
  · exact bound1044
  · exact bound1060
  · exact bound515
  · exact bound517
  · exact bound521
  · exact bound529
  · exact bound545
  · exact bound577
  · exact bound641
  · exact bound769
  · exact bound1030
  · exact bound1034
  · exact bound1042
  · exact bound1058
  · exact bound1090
  · exact bound1154
  · exact bound1282
  · exact bound1538
  · exact bound1027
  · exact bound1029
  · exact bound1033
  · exact bound1041
  · exact bound1089
  · exact bound1153
  · exact bound1281
  · exact bound1537
  · exact bound2054
  · exact bound2058
  · exact bound2066
  · exact bound2082
  · exact bound2051
  · exact bound2053
  · exact bound2057
  · exact bound2065
  · exact bound2081
  · exact bound2113
  · exact bound2177
  · exact bound2305
  · exact bound2561
  · exact bound3073
  · exact bound4099
  · exact bound4101
  · exact bound4105
  · exact bound4113
  · exact bound4129
  · exact bound7
  · exact bound14
  · exact bound28
  · exact bound56
  · exact bound112
  · exact bound224
  · exact bound21
  · exact bound42
  · exact bound84
  · exact bound168
  · exact bound336
  · exact bound73
  · exact bound146
  · exact bound292
  · exact bound584
  · exact bound273
  · exact bound546
  · exact bound1092
  · exact bound1057
  · exact bound2114
  · exact bound4161


set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem complete : OMA.R_arxiv_2607_23004_R1_H4_R1.H2 :=
  YangRankedThirteen.original pairCases tripleCases

end Cases
end YangThirteenHost

theorem OMA.solution : OMA.R_arxiv_2607_23004_R1_H4_R1.H2 := YangThirteenHost.Cases.complete
