import OMAReductions.R_oeis_a354087_R1

-- Reduction oeis-a354087.R1.H1.R2 of step oeis-a354087.R1.H1
-- Credit: @connoranderson

/-! Even competitors and restrictions on the binary expansions of late terms. -/
namespace OMA.R_oeis_a354087_R1_H1_R2

open OMA.S_oeis_a354087 Filter
open scoped Classical Pointwise

/-- Subset sums of k nonzero weights in the prime field occupy at
least min(p,k+1) residues. Apply Cauchy-Davenport one weight at a time. -/
lemma sumRange {p : ℕ} (hp : p.Prime) (w : ℕ → ZMod p) (hw : ∀ i, w i ≠ 0)
    (S : Finset ℕ) :
    min p (S.card+1) ≤ (S.powerset.image (fun A => ∑ i ∈ A, w i)).card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert k S hk ih =>
    let R := S.powerset.image (fun A => ∑ i ∈ A, w i)
    have hR : R.Nonempty :=
      ⟨_,Finset.mem_image.mpr ⟨∅,Finset.mem_powerset.mpr (Finset.empty_subset S),rfl⟩⟩
    have hs := ZMod.cauchy_davenport hp (Finset.insert_nonempty (w k) {0}) hR
    rw [Finset.card_pair (hw k)] at hs
    have sub : ({w k,0} : Finset (ZMod p)) + R ⊆
        (insert k S).powerset.image (fun A => ∑ i ∈ A, w i) := by
      intro a hmem
      obtain ⟨b,hb,c,hc,rfl⟩ := Finset.mem_add.mp hmem
      obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hc
      have ha := Finset.mem_powerset.mp hA
      rcases Finset.mem_insert.mp hb with rfl|h
      · refine Finset.mem_image.mpr ⟨insert k A,
          Finset.mem_powerset.mpr (Finset.insert_subset_insert k ha),?_⟩
        exact Finset.sum_insert (fun h => hk (ha h))
      · rw [Finset.mem_singleton.mp h,zero_add]
        exact Finset.mem_image.mpr ⟨A,Finset.mem_powerset.mpr
          (ha.trans (Finset.subset_insert _ _)),rfl⟩
    apply le_trans _ (hs.trans (Finset.card_le_card sub))
    rw [Finset.card_insert_of_notMem hk]
    change min p (S.card+1) ≤ R.card at ih
    omega

lemma residueMask {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (S : Finset ℕ) (large : p ≤ S.card+1) (a : ℕ) :
    ∃ A ⊆ S, p ∣ 2^a + ∑ i ∈ A, 2^i := by
  have : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) hp2
  let w := fun i : ℕ => (2 : ZMod p)^i
  have bound := sumRange hp w (fun i => pow_ne_zero i h2) S
  rw [min_eq_left large] at bound
  have eq := Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) (by
    rw [ZMod.card]
    exact bound) :
      (S.powerset.image (fun A => ∑ i ∈ A, w i)).card = Fintype.card (ZMod p))
  obtain ⟨A,hA,he⟩ := Finset.mem_image.mp
    (show -w a ∈ S.powerset.image (fun A => ∑ i ∈ A, w i) by rw [eq]; simp)
  refine ⟨A,Finset.mem_powerset.mp hA,?_⟩
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  exact (show w a + ∑ i ∈ A, w i = 0 by rw [he,add_neg_cancel])

-- Credit: @KagariLinghuasdo (oeis-a354087.R1.H1.R1).
-- These lemmas identify the target with even recurrence and allow
-- the application of greedy minimality. The fresh-term arguments
-- follow @jh005479-sudo (oeis-a354087.R1).
-- The following recurrence and freshness lemmas are reproduced from R1 by
-- @jh005479-sudo. That file declares them private.
private theorem two_part (x : ℕ) (hx : 0 < x) :
    ∃ s u : ℕ, x = 2^s*u ∧ u%2 = 1 := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases odd : x%2 = 1
    · exact ⟨0, x, by simp, odd⟩
    · obtain ⟨s, u, he, hu⟩ := ih (x/2) (by omega) (by omega)
      refine ⟨s+1, u, ?_, hu⟩
      rw [Nat.pow_succ, Nat.mul_right_comm, ← he]; omega

/-- An inverse to the odd part modulo a binary place, obtained by lifting one bit. -/
private theorem inverse_odd (u L : ℕ) (hu : u%2 = 1) :
    ∃ v q : ℕ, u*v = 1 + 2^L*q := by
  induction L with
  | zero => exact ⟨1, u-1, by simp; omega⟩
  | succ L ih =>
    obtain ⟨v, q, h⟩ := ih
    by_cases even : q%2 = 0
    · refine ⟨v, q/2, ?_⟩
      rw [Nat.pow_succ, Nat.mul_assoc, show 2*(q/2)=q by omega, h]
    · refine ⟨v+2^L, (q+u)/2, ?_⟩
      rw [Nat.pow_succ, Nat.mul_assoc, show 2*((q+u)/2)=q+u by omega,
          Nat.mul_add u, h, Nat.mul_add, Nat.mul_comm u (2^L), Nat.add_assoc]

private theorem bit_at (s u : ℕ) (hu : u%2 = 1) : (2^s*u).testBit s = true := by
  simpa [hu] using Nat.testBit_mul_two_pow_add_eq u 0 s

private theorem common_bit {x y s L : ℕ} (hx : x < 2^L)
    (hbit : x.testBit s = true) (hy : y%2^L = 2^s) :
    y &&& x = 2^s := by
  have le : y &&& x < 2^L := Nat.lt_of_le_of_lt Nat.and_le_right hx
  rw [← Nat.mod_eq_of_lt le, Nat.and_mod_two_pow, hy, Nat.mod_eq_of_lt hx]
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases h : s = j
  · subst j; simp [Nat.testBit_and, hbit]
  · simp [Nat.testBit_and, h]

private theorem count_power (s : ℕ) : popcount (2^s) = 1 := by
  have h := Nat.digits_base_pow_mul (b := 2) (k := s) (m := 1) (by decide) (by decide)
  rw [Nat.mul_one] at h
  have one : Nat.digits 2 1 = [1] := by decide
  rw [popcount, h, one, List.count_append, List.count_replicate]
  rfl

/-- Every vertex x>1 has arbitrarily large eligible multiples. -/
private theorem candidates (x B : ℕ) (hx : 1 < x) :
    ∃ y : ℕ, B < y ∧ 1 < y.gcd x ∧ popcount (y &&& x) = 1 := by
  obtain ⟨s,u,he,odd⟩ := two_part x (by omega)
  let L := x+1
  have limit : x < 2^L := Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_two_pow_self (n := L))
  have pw := Nat.pow_pos (by decide : 0<2) (n := s)
  have uu : 1 ≤ u := by omega
  have small : 2^s < 2^L := by
    have le := Nat.mul_le_mul_left (2^s) uu
    rw [Nat.mul_one, ← he] at le
    omega
  obtain ⟨v,q,hv⟩ := inverse_odd u L odd
  let w := v + 2^L*(B+1)
  have adj : x*w = 2^s + (2^s*q + x*(B+1))*2^L := by
    dsimp [w]
    calc
      _ = 2^s*(u*v) + x*(2^L*(B+1)) := by rw [← Nat.mul_assoc, ← he, Nat.mul_add]
      _ = _ := by rw [hv, Nat.mul_add, Nat.mul_one, Nat.add_mul]; ac_rfl
  have modw : x*w % 2^L = 2^s := by
    rw [adj, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt small]
  have bound : B < x*w := by
    have pL : 1 ≤ 2^L := Nat.two_pow_pos _
    have wl := Nat.mul_le_mul_right (B+1) pL
    have wb : B+1 ≤ w := by dsimp [w]; omega
    have out := Nat.mul_le_mul_right w (show 1 ≤ x by omega)
    omega
  refine ⟨x*w, bound, ?_, ?_⟩
  · rw [Nat.gcd_eq_right_iff_dvd.mpr (show x ∣ x*w from ⟨w,rfl⟩)]
    exact hx
  · rw [common_bit limit (he ▸ bit_at s u odd) modw, count_power]

private theorem within_sum {x : ℕ} {l : List ℕ} (hx : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | h
    · simp
    · have := ih h; simp only [List.sum_cons]; omega

private theorem fresh (l : List ℕ) (hl : 1 < l.headD 0) :
    0 < next l ∧ next l ∉ l ∧ 1 < (next l).gcd (l.headD 0) ∧
      popcount (next l &&& l.headD 0) = 1 := by
  obtain ⟨y, big, common, bit⟩ := candidates (l.headD 0) l.sum hl
  have eligible : y ∈ {k : ℕ | 0 < k ∧ k ∉ l ∧ 1 < k.gcd (l.headD 0) ∧
      popcount (k &&& l.headD 0) = 1} :=
    ⟨by omega, fun h => (Nat.not_le_of_lt big) (within_sum h), common, bit⟩
  exact Nat.sInf_mem ⟨y, eligible⟩

private theorem least {l : List ℕ} {v : ℕ} (hv : 0 < v) (unused : v ∉ l)
    (g : 1 < v.gcd (l.headD 0)) (b : popcount (v &&& l.headD 0) = 1) : next l ≤ v := by
  apply Nat.sInf_le (s := {k : ℕ | 0 < k ∧ k ∉ l ∧ 1 < k.gcd (l.headD 0) ∧
      popcount (k &&& l.headD 0) = 1})
  exact ⟨hv, unused, g, b⟩

private theorem heads (k : ℕ) : 1 < (terms k).headD 0 := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨pos, _, g, _⟩ := fresh (terms k) ih
    exact Nat.lt_of_lt_of_le g (Nat.le_of_dvd pos (Nat.gcd_dvd_left _ _))

private theorem head_mem (i j : ℕ) (h : i ≤ j) : (terms i).headD 0 ∈ terms j := by
  induction h with
  | refl => cases i <;> simp [terms]
  | step j ih => exact List.mem_cons_of_mem _ ih

private theorem distinct {i j : ℕ} (lt : i < j) : (terms i).headD 0 ≠ (terms j).headD 0 := by
  cases j with
  | zero => omega
  | succ j =>
    intro he
    apply (fresh (terms j) (heads j)).2.1
    change (terms j.succ).headD 0 ∈ terms j
    rw [← he]
    exact head_mem i j (by omega)

/-- An injective natural-valued sequence eventually leaves every bounded interval. -/
private theorem escapes (B : ℕ) : ∃ K, ∀ j : ℕ, K ≤ j → B ≤ (terms j).headD 0 := by
  induction B with
  | zero => exact ⟨0, fun _ _ => Nat.zero_le _⟩
  | succ B ih =>
    obtain ⟨K, hk⟩ := ih
    by_cases hit : ∃ i, (terms i).headD 0 = B
    · obtain ⟨i, hi⟩ := hit
      refine ⟨K+i+1, fun j hj => ?_⟩
      have ne := distinct (show i < j by omega)
      have lo := hk j (by omega)
      omega
    · refine ⟨K, fun j hj => ?_⟩
      have lo := hk j hj
      have ne : (terms j).headD 0 ≠ B := fun e => hit ⟨j,e⟩
      omega


lemma of_history {v j : ℕ} (h : v ∈ terms j) (hv : 1 < v) : (v ∈ Set.range (fun j : ℕ => (terms j).headD 0)) := by
  induction j with
  | zero =>
    change v ∈ [3,1] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    exact ⟨0, by change 3 = v; omega⟩
  | succ j ih =>
    change v ∈ next (terms j) :: terms j at h
    rcases List.mem_cons.mp h with he | he
    · exact ⟨j+1, he.symm⟩
    · exact ih he

lemma two_gc {x y : ℕ} (hx : 0 < x) (he : 2 ∣ x) (hf : 2 ∣ y) : 1 < x.gcd y :=
  Nat.le_of_dvd (Nat.gcd_pos_of_pos_left y hx) (Nat.dvd_gcd he hf)

lemma even_power {k : ℕ} (hk : 0 < k) : 2 ∣ 2^k :=
  dvd_pow_self 2 (by omega)

lemma seen_from_neighbors {v : ℕ} (hv : 1 < v) (even : 2 ∣ v)
    (hn : ∀ K : ℕ, ∃ j ≥ K, 2 ∣ ((terms j).headD 0) ∧ popcount (v &&& ((terms j).headD 0)) = 1) : (v ∈ Set.range (fun j : ℕ => (terms j).headD 0)) := by
  obtain ⟨K,hK⟩ := escapes (v+1)
  obtain ⟨j,hj,he,hbits⟩ := hn K
  by_contra hnot
  have unused : v ∉ terms j := fun h => hnot (of_history h hv)
  have hle := least (by omega : 0 < v) unused (two_gc (by omega) even he) hbits
  have hlarge := hK (j+1) (by omega)
  change v+1 ≤ next (terms j) at hlarge
  omega

lemma late_of_large {P : ℕ → Prop} (large : ∀ B, ∃ v ≥ B, (v ∈ Set.range (fun j : ℕ => (terms j).headD 0)) ∧ P v) :
    ∀ K, ∃ j ≥ K, P (((terms j).headD 0)) := by
  intro K
  let bound := ∑ i ∈ Finset.range K, ((terms i).headD 0)
  obtain ⟨v,hv,⟨j,rfl⟩,hp⟩ := large (bound+1)
  refine ⟨j, ?_, hp⟩
  by_contra! h
  have hl : ((terms j).headD 0) ≤ bound :=
    Finset.single_le_sum (f := fun j : ℕ => (terms j).headD 0) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr h)
  dsimp only at hv
  omega

lemma member_above {j k : ℕ} (h : ((terms j).headD 0) = 2^k) (hk : 1 < k) : ((2^k+2) ∈ Set.range (fun j : ℕ => (terms j).headD 0)) := by
  let x := ((terms (j+1)).headD 0)
  obtain ⟨hx,unused,g,bits⟩ := fresh (terms j) (heads j)
  change 1 < x.gcd (((terms j).headD 0)) at g
  change popcount (x &&& ((terms j).headD 0)) = 1 at bits
  rw [h] at g bits
  have even : 2 ∣ x := by
    by_contra hn
    have cop : x.Coprime (2^k) := Nat.prime_two.coprime_pow_of_not_dvd hn
    rw [cop.gcd_eq_one] at g
    omega
  have hbit : x.testBit k = true := by
    rw [Nat.and_two_pow] at bits
    cases hh : x.testBit k with
    | true => rfl
    | false => simp [hh,popcount] at bits
  have hpx : 2^k ≤ x := by
    by_contra! hl
    have := Nat.testBit_lt_two_pow hl
    simp_all
  have hne : x ≠ 2^k := by
    intro hn
    apply unused
    change x ∈ terms j
    rw [hn, ← h]
    exact head_mem j j le_rfl
  have hp := even_power (by omega : 0 < k)
  have hpos := Nat.two_pow_pos k
  by_cases already : 2^k+2 ∈ terms j
  · exact of_history already (by omega)
  · have hb : (2^k+2).testBit k = true := by
      rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow]
      · rfl
      · exact (by simpa using (Nat.pow_lt_pow_right (by decide : 1<2) hk))
    have he : 2 ∣ 2^k+2 := dvd_add hp (dvd_refl 2)
    have hbits : popcount ((2^k+2) &&& ((terms j).headD 0))=1 := by
      rw [h,Nat.and_two_pow,hb]; simpa using count_power k
    have hl := least (by omega : 0<2^k+2) already
      (two_gc (by omega) he (show 2 ∣ ((terms j).headD 0) by simpa only [h] using hp)) hbits
    change x ≤ 2^k+2 at hl
    exact ⟨j+1, show x=2^k+2 by omega⟩

lemma high_or {k r : ℕ} (hr : r < 2^k) : 2^k+r = 2^k ||| r := by
  simpa using Nat.two_pow_add_eq_or_of_lt hr 1

lemma ignore_high {v r k : ℕ} (hv : v < 2^k) (hr : r < 2^k) :
    v &&& (2^k+r) = v &&& r := by
  rw [high_or hr, Nat.and_or_distrib_left, Nat.and_two_pow, Nat.testBit_lt_two_pow hv]
  simp

lemma even_seen_of_powers (powers : ∀ K : ℕ, ∃ k ≥ K, ((2^k) ∈ Set.range (fun j : ℕ => (terms j).headD 0))) :
    ∀ v : ℕ, 1 < v → 2 ∣ v → (v ∈ Set.range (fun j : ℕ => (terms j).headD 0)) := by
  have bitone (v : ℕ) (hv : 1<v) (even : 2 ∣ v) (one : v.testBit 1 = true) : (v ∈ Set.range (fun j : ℕ => (terms j).headD 0)) := by
    apply seen_from_neighbors hv even
    apply late_of_large (P := fun x => 2 ∣ x ∧ popcount (v &&& x) = 1)
    intro B
    obtain ⟨k, hk, j, hj⟩ := powers (v+B+2)
    have hbig := Nat.lt_two_pow_self (n := k)
    have hk1 : 1 < k := by omega
    have hpow := even_power (by omega : 0<k)
    refine ⟨2^k+2, by omega, member_above hj hk1, dvd_add hpow (dvd_refl _), ?_⟩
    rw [ignore_high (by omega) (by omega)]
    change popcount (v &&& 2^1) = 1
    rw [Nat.and_two_pow, one]
    decide
  intro v hv even
  cases hbit : v.testBit 1 with
  | true => exact bitone v hv even hbit
  | false =>
    obtain ⟨s,u,hu,hodd⟩ := two_part v (by omega)
    have hsbit : v.testBit s = true := hu ▸ bit_at s u hodd
    have hs : 1 < s := by
      by_contra! hn
      rcases (by omega : s=0 ∨ s=1) with rfl | rfl
      · simp at hu; omega
      · simp_all
    have hp : 2 < 2^s := by simpa using Nat.pow_lt_pow_right (by decide : 1<2) hs
    let r := 2^s+2
    have hre : 2 ∣ r := dvd_add (even_power (by omega)) (dvd_refl 2)
    have hrbit : r.testBit 1 = true := by
      dsimp [r]; rw [high_or hp, Nat.testBit_or, show (2:ℕ).testBit 1 = true by decide]; simp
    have hvand : v &&& r = 2^s := by
      dsimp [r]; rw [high_or hp, Nat.and_or_distrib_left, Nat.and_two_pow, hsbit]
      change _ ||| (v &&& 2^1) = 2^s
      rw [Nat.and_two_pow, hbit]; simp
    apply seen_from_neighbors hv even
    apply late_of_large (P := fun x => 2 ∣ x ∧ popcount (v &&& x) = 1)
    intro B
    let k := v+r+B+1
    have hk : v+r+B < k := by dsimp [k]; omega
    have hbig := Nat.lt_two_pow_self (n := k)
    have hvr : v < 2^k := by omega
    have hrr : r < 2^k := by omega
    have he : 2 ∣ 2^k+r := dvd_add (even_power (by omega)) hre
    have hb : (2^k+r).testBit 1=true := by rw [high_or hrr, Nat.testBit_or, hrbit]; simp
    exact ⟨2^k+r, by omega, bitone _ (by omega) he hb, he,
      by rw [ignore_high hvr hrr,hvand]; exact count_power s⟩

theorem occupancy_of_unbounded_powers (powers : ∀ K : ℕ, ∃ k ≥ K, ((2^k) ∈ Set.range (fun j : ℕ => (terms j).headD 0))) :
    OMA.R_oeis_a354087_R1.H1 := by
  intro s L B hs hL
  apply late_of_large (P := fun v => v % 2^L = 2^s) _ B
  intro N
  let k := L+N+1
  have hk : L < k ∧ N < k := by dsimp [k]; omega
  have hbig := Nat.lt_two_pow_self (n := k)
  have he : 2 ∣ 2^k+2^s := dvd_add (even_power (by omega)) (even_power hs)
  have hd : 2^L ∣ 2^k := pow_dvd_pow 2 hk.1.le
  have hrem : (2^k+2^s)%2^L=2^s := by
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1<2) hL)]
  exact ⟨2^k+2^s, by omega, even_seen_of_powers powers _ (by omega) he, hrem⟩

lemma low_pivot {j : ℕ} (even : 2 ∣ ((terms j).headD 0)) :
    ∃ s : ℕ, 0 < s ∧ (((terms j).headD 0)).testBit s = true ∧ ((2^s) ∈ Set.range (fun j : ℕ => (terms j).headD 0)) := by
  have hw : 1 < ((terms j).headD 0) := heads j
  obtain ⟨s,u,he,hu⟩ := two_part (((terms j).headD 0)) (by omega)
  have hs : 0<s := by
    by_contra! h
    have hzero : s = 0 := by omega
    rw [hzero, pow_zero, one_mul] at he
    omega
  have hbit : (((terms j).headD 0)).testBit s = true := he ▸ bit_at s u hu
  have hp : 1 < 2^s := Nat.one_lt_two_pow (by omega)
  refine ⟨s, hs, hbit, ?_⟩
  by_cases already : 2^s ∈ terms j
  · exact of_history already hp
  have hb : popcount (2^s &&& ((terms j).headD 0))=1 := by rw [Nat.two_pow_and, hbit]; simpa using count_power s
  have hl := least (by omega : 0<2^s) already (two_gc (by omega) (even_power hs) even) hb
  refine ⟨j+1, Nat.le_antisymm hl ?_⟩
  by_contra! hlt
  obtain ⟨_,_,_,hnext⟩ := fresh (terms j) (heads j)
  change popcount (((terms (j+1)).headD 0) &&& ((terms j).headD 0))=1 at hnext
  have hrem : ((terms j).headD 0) % 2^s = 0 := Nat.mod_eq_zero_of_dvd (he ▸ dvd_mul_right _ _)
  have hx : ((terms (j+1)).headD 0) &&& ((terms j).headD 0) < 2^s := lt_of_le_of_lt Nat.and_le_left hlt
  have hz : ((terms (j+1)).headD 0) &&& ((terms j).headD 0) = 0 := by
    rw [← Nat.mod_eq_of_lt hx, Nat.and_mod_two_pow, hrem, Nat.and_zero]
  rw [hz] at hnext
  contradiction

open Filter in
lemma powers_of_even_recurrence (evens : ∀ B : ℕ, ∃ j ≥ B, 2 ∣ ((terms j).headD 0)) :
    ∀ K : ℕ, ∃ k ≥ K, ((2^k) ∈ Set.range (fun j : ℕ => (terms j).headD 0)) := by
  classical
  intro K
  by_contra notFound
  have bounded : ∀ k ≥ K, ¬((2^k) ∈ Set.range (fun j : ℕ => (terms j).headD 0)) := fun k hk hv => notFound ⟨k,hk,hv⟩
  let R (s : ℕ) := ∀ B : ℕ, ∃ j ≥ B, 2 ∣ ((terms j).headD 0) ∧ (((terms j).headD 0)).testBit s = true
  have avoid (s : ℕ) (hr : ¬ R s) : ∀ᶠ j : ℕ in atTop, 2 ∣ ((terms j).headD 0) → (((terms j).headD 0)).testBit s = false := by
    dsimp [R] at hr
    push Not at hr
    obtain ⟨B,hB⟩ := hr
    filter_upwards [eventually_ge_atTop B] with j hj he
    simpa using hB j hj he
  have hseen (s : ℕ) (hs : 0 < s) (hr : R s) : ((2^s) ∈ Set.range (fun j : ℕ => (terms j).headD 0)) := by
    apply seen_from_neighbors (Nat.one_lt_two_pow (by omega)) (even_power hs)
    intro B
    obtain ⟨j,hj,he,hb⟩ := hr B
    exact ⟨j,hj,he,by rw [Nat.two_pow_and,hb]; simpa using count_power s⟩
  have pivot : ∃ s < K, 0 < s ∧ R s := by
    by_contra! none
    have clean : ∀ᶠ j : ℕ in atTop, ∀ s ∈ Finset.Ico 1 K, 2 ∣ ((terms j).headD 0) → (((terms j).headD 0)).testBit s = false := by
      apply (eventually_all_finset _).mpr
      exact fun s hs => avoid s (none s (Finset.mem_Ico.mp hs).2 (Finset.mem_Ico.mp hs).1)
    obtain ⟨B,hB⟩ := eventually_atTop.mp clean
    obtain ⟨j,hj,he⟩ := evens B
    obtain ⟨s,hs,hbit,hvisit⟩ := low_pivot he
    by_cases hK : K ≤ s
    · exact bounded s hK hvisit
    · have hfalse := hB j hj s (Finset.mem_Ico.mpr ⟨hs,by omega⟩) he
      simp_all
  obtain ⟨s,hsK,hs,hsR⟩ := pivot
  have vanish (k : ℕ) (hk : K ≤ k) :
      ∀ᶠ j : ℕ in atTop, 2 ∣ ((terms j).headD 0) → (((terms j).headD 0)).testBit k = false :=
    avoid k (fun hr => bounded k hk (hseen k (by omega) hr))
  have masks (k t : ℕ) (hk : K ≤ k) (ht : k<t) :
      (((2^s ||| 2^k) ||| 2^t) ∈ Set.range (fun j : ℕ => (terms j).headD 0)) := by
    let v := (2^s ||| 2^k) ||| 2^t
    have ve : 2 ∣ v := by
      apply Nat.dvd_of_mod_eq_zero
      have hz : v.testBit 0 = false := by simp [v, ne_of_gt hs,
        show k ≠ 0 by omega, show t ≠ 0 by omega]
      simp only [Nat.testBit_zero, decide_eq_false_iff_not] at hz
      omega
    have vp : 1 < v := by
      have hb : v.testBit s = true := by simp [v, Nat.testBit_two_pow]
      have hi : 2^s ≤ v := le_of_not_gt fun h => by simp [Nat.testBit_lt_two_pow h] at hb
      exact lt_of_lt_of_le (Nat.one_lt_two_pow (by omega)) hi
    apply seen_from_neighbors vp ve
    intro B
    obtain ⟨T,hT⟩ := eventually_atTop.mp ((vanish k hk).and (vanish t (by omega)))
    obtain ⟨j,hj,he,hb⟩ := hsR (max B T)
    obtain ⟨hk0,ht0⟩ := hT j (by omega)
    refine ⟨j,by omega,he,?_⟩
    change popcount (((2^s ||| 2^k) ||| 2^t) &&& ((terms j).headD 0))=1
    rw [Nat.and_comm, Nat.and_or_distrib_left, Nat.and_or_distrib_left]
    simp only [Nat.and_two_pow, hb, hk0 he, ht0 he, Bool.toNat_true, Bool.toNat_false,
      one_mul, zero_mul, Nat.or_zero]
    exact count_power s
  apply bounded K (le_refl _)
  apply hseen K (by omega)
  apply late_of_large (P := fun x => 2 ∣ x ∧ x.testBit K = true)
  intro B
  let t := K+B+1
  let v := (2^s ||| 2^K) ||| 2^t
  have ht : K<t ∧ B<t := by dsimp [t]; omega
  have hb : v.testBit t = true := by simp [v,Nat.testBit_two_pow]
  have hi : 2^t ≤ v := le_of_not_gt fun h => by simp [Nat.testBit_lt_two_pow h] at hb
  have hz : v.testBit 0 = false := by simp [v, ne_of_gt hs,
    show K ≠ 0 by omega, show t ≠ 0 by omega]
  simp only [Nat.testBit_zero, decide_eq_false_iff_not] at hz
  refine ⟨v, by have := Nat.lt_two_pow_self (n := t); omega, masks K t le_rfl ht.1,
    Nat.dvd_of_mod_eq_zero (by omega), ?_⟩
  simp [v,Nat.testBit_two_pow]

theorem occupancy_of_even_recurrence (evens : ∀ B : ℕ, ∃ j ≥ B, 2 ∣ ((terms j).headD 0)) :
    OMA.R_oeis_a354087_R1.H1 :=
  occupancy_of_unbounded_powers (powers_of_even_recurrence evens)

lemma positive_pop {n : ℕ} (hn : 0<n) : 0 < popcount n := by
  have hh := Nat.getLast_digit_ne_zero 2 hn.ne'
  have hm := List.getLast_mem (l := Nat.digits 2 n) (Nat.digits_ne_nil_iff_ne_zero.mpr hn.ne')
  have hlt := Nat.digits_lt_base (by decide : 1<2) hm
  have he : (Nat.digits 2 n).getLast (Nat.digits_ne_nil_iff_ne_zero.mpr hn.ne') = 1 := by omega
  exact List.count_pos_iff.mpr (he ▸ hm)

lemma odd_pop_one {n : ℕ} (ho : n%2=1) (hc : popcount n=1) : n=1 := by
  by_contra hn
  have hpos : 0<n := by omega
  have hhalf : 0<n/2 := by omega
  have hh := positive_pop hhalf
  unfold popcount at hc hh
  rw [Nat.digits_eq_cons_digits_div (by decide : 1<2) hpos.ne', ho, List.count_cons_self] at hc
  omega

lemma no_shared_high {j t : ℕ} (h : Odd (((terms j).headD 0))) (h' : Odd (((terms (j+1)).headD 0))) (ht : 0<t) :
    ¬((((terms j).headD 0)).testBit t=true ∧ (((terms (j+1)).headD 0)).testBit t=true) := by
  obtain ⟨_,_,_,hc⟩ := fresh (terms j) (heads j)
  change popcount (((terms (j+1)).headD 0) &&& ((terms j).headD 0)) = 1 at hc
  have ho : (((terms (j+1)).headD 0) &&& ((terms j).headD 0))%2=1 := by
    apply Nat.mod_two_eq_one_iff_testBit_zero.mpr
    rw [Nat.testBit_and, Nat.testBit_zero, Nat.testBit_zero, Nat.odd_iff.mp h, Nat.odd_iff.mp h']
    decide
  have he := odd_pop_one ho hc
  intro ⟨hb,hb'⟩
  have ht1 := congrArg (fun z : ℕ => z.testBit t) he
  have hf : (1:ℕ).testBit t=false := Nat.testBit_lt_two_pow (Nat.one_lt_two_pow ht.ne')
  change (((terms (j+1)).headD 0) &&& ((terms j).headD 0)).testBit t = (1:ℕ).testBit t at ht1
  rw [Nat.testBit_and,hb,hb',hf] at ht1
  contradiction

lemma force_at {v j : ℕ} (hv : 1<v) (late : v<((terms (j+1)).headD 0)) (g : 1<v.gcd (((terms j).headD 0)))
    (hbits : popcount (v &&& ((terms j).headD 0))=1) : (v ∈ Set.range (fun j : ℕ => (terms j).headD 0)) := by
  by_contra! never
  have hnot : v ∉ terms j := by
    intro hm
    obtain ⟨i,hi⟩ := of_history hm hv
    exact never ⟨i,hi⟩
  exact (Nat.not_le.mpr late) (least (by omega) hnot g hbits)

/-- The binary expansion of a sum of distinct powers of two records exactly its summands. -/
private theorem bit_of_mask (S : Finset ℕ) (k : ℕ) :
    (∑ i ∈ S, (2:ℕ)^i).testBit k = true ↔ k ∈ S := by
  rw [← Nat.mem_bitIndices, ← List.mem_toFinset]
  simp

private theorem mask_one_intersection {S : Finset ℕ} {x a : ℕ}
    (one : ∀ k : ℕ, (k ∈ S ∧ x.testBit k = true) ↔ k = a) :
    popcount ((∑ i ∈ S, (2:ℕ)^i) &&& x) = 1 := by
  have h : (∑ i ∈ S, (2:ℕ)^i) &&& x = 2^a := by
    apply Nat.eq_of_testBit_eq
    intro k
    apply Bool.eq_iff_iff.mpr
    simp only [Nat.testBit_and, Bool.and_eq_true, bit_of_mask, Nat.testBit_two_pow, decide_eq_true_eq]
    exact (one k).trans eq_comm
  rw [h, count_power]

/-- The active positive bit a together with any set of inactive
positive bits below L produces a forbidden even competitor if the
weights sum to zero. Only the active bit has to exceed M in weight. -/
lemma excludeMask {M j L p a : ℕ}
    (bound : ∀ v > M, 2 ∣ v → v ∉ Set.range (fun j : ℕ => (terms j).headD 0))
    (nextLarge : 2^L ≤ (terms (j+1)).headD 0)
    (hp : 1 < p) (div : p ∣ (terms j).headD 0)
    (ha : 0 < a) (haL : a < L) (big : M < 2^a)
    (active : ((terms j).headD 0).testBit a = true)
    (A : Finset ℕ)
    (holes : ∀ i ∈ A, 0 < i ∧ i < L ∧ ((terms j).headD 0).testBit i = false) :
    ¬ p ∣ 2^a + ∑ i ∈ A, 2^i := by
  intro h
  let T := insert a A
  let v := ∑ i ∈ T, 2^i
  have hn : a ∉ A := by
    intro hh
    exact Bool.false_ne_true ((holes a hh).2.2.symm.trans active)
  have divv : p ∣ v := by simpa [v,T,Finset.sum_insert hn] using h
  have ok (i) (hi : i ∈ T) : 0 < i ∧ i < L := by
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact ⟨ha,haL⟩
    · exact ⟨(holes i hi).1,(holes i hi).2.1⟩
  have ev : 2 ∣ v :=
    Finset.dvd_sum fun i hi => even_power (ok i hi).1
  have lo : 2^a ≤ v :=
    Finset.single_le_sum (f := fun i => (2:ℕ)^i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_insert_self _ _)
  have hi : v < 2^L := by
    by_contra! he
    have hv : v ≠ 0 := (lt_of_lt_of_le (Nat.two_pow_pos _) he).ne'
    have hl := (ok _ ((bit_of_mask T _).mp (Nat.testBit_log2 hv))).2
    exact (Nat.not_lt_of_ge he) ((Nat.log2_lt hv).mp hl)
  have vp : 1 < v := (Nat.one_lt_two_pow ha.ne').trans_le lo
  refine bound v (big.trans_le lo) ev (force_at vp (hi.trans_le nextLarge)
    (hp.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega)) (Nat.dvd_gcd divv div))) ?_)
  apply mask_one_intersection (a := a)
  intro i
  constructor
  · rintro ⟨hi,hb⟩
    exact (Finset.mem_insert.mp hi).resolve_right
      (fun hh => Bool.false_ne_true ((holes i hh).2.2.symm.trans hb))
  · rintro rfl
    exact ⟨Finset.mem_insert_self _ _,active⟩

lemma holeBound {M j L p a : ℕ}
    (bound : ∀ v > M, 2 ∣ v → v ∉ Set.range (fun j : ℕ => (terms j).headD 0))
    (nextLarge : 2^L ≤ (terms (j+1)).headD 0)
    (hp : p.Prime) (hp2 : 2 < p) (div : p ∣ (terms j).headD 0)
    (ha : 0 < a) (haL : a < L) (big : M < 2^a)
    (active : ((terms j).headD 0).testBit a = true)
    (S : Finset ℕ)
    (holes : ∀ i ∈ S, 0 < i ∧ i < L ∧ ((terms j).headD 0).testBit i = false) :
    S.card+1 < p := by
  by_contra! fail
  obtain ⟨A,hA,he⟩ := residueMask hp hp2 S fail a
  exact excludeMask bound nextLarge hp.one_lt div ha haL big active A
    (fun i hi => holes i (hA hi)) he

-- Credit: @KagariLinghuasdo (oeis-a354087.R1.H1.R1).
-- We use the zero-position obstruction to find a bounded active bit.
private theorem mask_mod_card {p : ℕ} (S : Finset ℕ)
    (weights : ∀ i ∈ S, (2:ℕ)^i ≡ 1 [MOD p]) :
    (∑ i ∈ S, (2:ℕ)^i) ≡ S.card [MOD p] := by
  induction S using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | @insert k S hk ih =>
    rw [Finset.sum_insert hk, Finset.card_insert_of_notMem hk, Nat.add_comm S.card]
    exact (weights k (by simp)).add (ih (fun i hi => weights i (by simp [hi])))

private theorem infinitely_many_unit_positions {p : ℕ} (ho : Odd p) (hp : 0 < p) :
    {i : ℕ | 0 < i ∧ (2:ℕ)^i ≡ 1 [MOD p]}.Infinite := by
  let f := fun i : ℕ => p.totient * (i+1)
  have hpos := Nat.totient_pos.mpr hp
  have inj : Function.Injective f := by
    intro i j h
    change p.totient * (i+1) = p.totient * (j+1) at h
    have := Nat.eq_of_mul_eq_mul_left hpos h
    omega
  apply (Set.infinite_range_of_injective inj).mono
  rintro _ ⟨i,rfl⟩
  refine ⟨Nat.mul_pos hpos (by omega),?_⟩
  change 2^(p.totient*(i+1)) ≡ 1 [MOD p]
  rw [pow_mul]
  simpa using (Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr ho)).pow (i+1)

/-- For multiples of an odd integer on an odd tail, the limiting binary expansions
cannot have infinitely many zero bits at positions of weight one modulo that integer. -/
private theorem no_infinite_zero_positions {p B M : ℕ} (hp : 2 < p)
    (odd : ∀ j ≥ B, Odd ((terms j).headD 0))
    (bound : ∀ v > M, 2 ∣ v → v ∉ Set.range (fun j : ℕ => (terms j).headD 0))
    (u : Ultrafilter ℕ) (index : ℕ → ℕ)
    (lateIndex : ∀ n, n ≤ index n) (cofinal : (u : Filter ℕ) ≤ atTop)
    (divides : ∀ n, p ∣ (terms (index n)).headD 0)
    (S : Set ℕ) (inf : S.Infinite)
    (weights : ∀ i ∈ S, 0 < i ∧ (2:ℕ)^i ≡ 1 [MOD p])
    (zeros : ∀ i ∈ S, ∀ᶠ n in u, ((terms (index n)).headD 0).testBit i = false) : False := by
  classical
  let mask := fun A : Finset ℕ => ∑ i ∈ A, (2:ℕ)^i
  have common {v x : ℕ} (hv : 0 < v) (h1 : p ∣ v) (h2 : p ∣ x) : 1 < v.gcd x :=
    (show 1 < p by omega).trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hv) (Nat.dvd_gcd h1 h2))
  have oddSeen (A : Finset ℕ) (sub : (A : Set ℕ) ⊆ S) (card : A.card = p-1) :
      let T := insert 0 A
      p ∣ mask T ∧ mask T ∈ Set.range (fun j : ℕ => (terms j).headD 0) := by
    let T := insert 0 A
    have nz : 0 ∉ A := by
      intro hh
      exact Nat.lt_irrefl 0 (weights 0 (sub hh)).1
    have hd : p ∣ mask T := by
      have h := mask_mod_card (p := p) T (by
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · simp [Nat.ModEq]
        · exact (weights i (sub hi)).2)
      have hc : T.card=p := by rw [Finset.card_insert_of_notMem nz,card]; omega
      exact Nat.modEq_zero_iff_dvd.mp (h.trans (by rw [hc]; simp [Nat.ModEq]))
    have hn : A.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i,hi⟩ := hn
    have hgt : 1 < mask T := by
      have hle := Finset.lt_geomSum_of_mem (by decide : 2 ≤ 2) (show i ∈ T from Finset.mem_insert_of_mem hi)
      exact (show 1 ≤ i from (weights i (sub hi)).1).trans_lt hle
    obtain ⟨K,hK⟩ := escapes (mask T+1)
    have hz := (eventually_all_finset A).mpr (fun i hi => zeros i (sub hi))
    have hb := (eventually_ge_atTop (max B K)).filter_mono cofinal
    obtain ⟨n,hn,hbits⟩ := (hb.and hz).exists
    have jbig := lateIndex n
    have hodd := odd (index n) (by omega)
    have bits : popcount (mask T &&& (terms (index n)).headD 0) = 1 := by
      apply mask_one_intersection (a := 0)
      intro k
      constructor
      · rintro ⟨hk, hb⟩
        rcases Finset.mem_insert.mp hk with hk | hk
        · exact hk
        · rw [hbits k hk] at hb
          contradiction
      · rintro rfl
        exact ⟨Finset.mem_insert_self _ _,Nat.mod_two_eq_one_iff_testBit_zero.mp (Nat.odd_iff.mp hodd)⟩
    have hnext := hK (index n+1) (by omega)
    change p ∣ mask T ∧ mask T ∈ Set.range (fun j : ℕ => (terms j).headD 0)
    exact ⟨hd, force_at hgt (Nat.lt_of_succ_le hnext) (common (Nat.zero_lt_of_lt hgt) hd (divides n)) bits⟩
  -- Choose a missing even multiple with p set bits, then force it.
  have distant := inf.sdiff (Set.finite_Iic (M+1))
  obtain ⟨E,subE,cardE⟩ := distant.exists_subset_card_eq p
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < E.card by omega)
  have hlarge : M < mask E ∧ 1 < mask E := by
    have h1 := (subE ha).2
    have h2 := Finset.lt_geomSum_of_mem (by decide : 2 ≤ 2) ha
    change ¬ a ≤ M+1 at h1
    change a < mask E at h2
    omega
  have evenE : 2 ∣ mask E := by
    exact Finset.dvd_sum (fun i hi => even_power (weights i (subE hi).1).1)
  have divE : p ∣ mask E := by
    have h := mask_mod_card (p := p) E (fun i hi => (weights i (subE hi).1).2)
    exact Nat.modEq_zero_iff_dvd.mp (h.trans (by rw [cardE]; simp [Nat.ModEq]))
  obtain ⟨K,hK⟩ := escapes (mask E+1)
  have often : ∀ L : ℕ, ∃ j ≥ L, p ∣ (terms j).headD 0 ∧ popcount (mask E &&& (terms j).headD 0) = 1 := by
    apply late_of_large (P := fun v => p ∣ v ∧ popcount (mask E &&& v)=1)
    intro R
    have outside := inf.sdiff (E.finite_toSet.union (Set.finite_Iic R))
    obtain ⟨D,subD,cardD⟩ := outside.exists_subset_card_eq (p-2)
    have disj {k} (hk : k ∈ D) : k ∉ E ∧ R < k := by
      have h := (subD hk).2
      change ¬ (k ∈ E ∨ k ≤ R) at h
      exact ⟨fun hE => h (Or.inl hE), Nat.lt_of_not_ge (fun hle => h (Or.inr hle))⟩
    let A := insert a D
    have subA : (A : Set ℕ) ⊆ S := by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact (subE ha).1
      · exact (subD hk).1
    have cardA : A.card=p-1 := by
      rw [Finset.card_insert_of_notMem (fun h => (disj h).1 ha),cardD]
      omega
    obtain ⟨hd,hs⟩ := oddSeen A subA cardA
    obtain ⟨t,ht⟩ := Finset.card_pos.mp (show 0<D.card by omega)
    let T := insert 0 A
    have htT : t ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ht)
    have large : R ≤ mask T := ((disj ht).2.trans (Finset.lt_geomSum_of_mem (by decide : 2 ≤ 2) htT)).le
    refine ⟨mask T,large,hs,hd,?_⟩
    apply mask_one_intersection (a := a)
    intro k
    rw [show (mask T).testBit k = true ↔ k ∈ T from bit_of_mask T k]
    constructor
    · rintro ⟨hkE,hkT⟩
      rcases Finset.mem_insert.mp hkT with rfl | hkA
      · exact False.elim ((Nat.lt_irrefl 0) (weights 0 (subE hkE).1).1)
      · rcases Finset.mem_insert.mp hkA with eq | hkD
        · exact eq
        · exact False.elim ((disj hkD).1 hkE)
    · rintro rfl
      exact ⟨ha, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
  obtain ⟨j,hj,hd,hbits⟩ := often K
  have late := hK (j+1) (by omega)
  exact bound (mask E) hlarge.1 evenE (force_at hlarge.2 (by omega)
    (common (by omega) divE hd) hbits)


lemma anchor {B M p : ℕ} (hp : 2 < p) (ho : Odd p)
    (odd : ∀ j ≥ B, Odd ((terms j).headD 0))
    (bound : ∀ v > M, 2 ∣ v → v ∉ Set.range (fun j : ℕ => (terms j).headD 0)) :
    ∃ C : ℕ, ∀ j ≥ C, p ∣ (terms j).headD 0 →
      ∃ a : ℕ, M < a ∧ a < C ∧ ((terms j).headD 0).testBit a = true := by
  by_contra! fail
  choose idx late div lost using fail
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have cofinal : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let W := {i : ℕ | 0 < i ∧ (2:ℕ)^i ≡ 1 [MOD p]}
  let S := W \ Set.Iic M
  have inf : S.Infinite :=
    (infinitely_many_unit_positions ho (by omega)).sdiff (Set.finite_Iic M)
  apply no_infinite_zero_positions hp odd bound u idx late cofinal div S inf
    (fun _ hi => hi.1)
  intro i hi
  have hM : M < i := Nat.lt_of_not_ge hi.2
  filter_upwards [(eventually_gt_atTop i).filter_mono cofinal] with n hn
  simpa using lost n i hM hn

/-- Late multiples of any fixed odd prime on an odd tail miss at
most p-2 positive bits strictly below the successor's leading bit. -/
lemma lateHoles {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (tail : ∃ B, ∀ j ≥ B, Odd ((terms j).headD 0)) :
    ∀ᶠ j : ℕ in atTop, p ∣ (terms j).headD 0 →
      ∀ S : Finset ℕ, (∀ i ∈ S, 0 < i ∧ i < ((terms (j+1)).headD 0).log2 ∧
        ((terms j).headD 0).testBit i = false) → S.card+1 < p := by
  obtain ⟨B,odd⟩ := tail
  let M := ∑ i ∈ Finset.range B, (terms i).headD 0
  have bound (v : ℕ) (hv : M < v) (he : 2 ∣ v) : v ∉ Set.range (fun j : ℕ => (terms j).headD 0) := by
    rintro ⟨j,rfl⟩
    by_cases hj : B ≤ j
    · exact Nat.not_even_iff_odd.mpr (odd _ hj) (even_iff_two_dvd.mpr he)
    · exact (Nat.not_lt_of_ge (Finset.single_le_sum (f := fun i => (terms i).headD 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_of_not_ge hj)))) hv
  obtain ⟨C,hC⟩ := anchor hp2 (hp.odd_of_ne_two hp2.ne') odd bound
  obtain ⟨K,hK⟩ := escapes (2^C)
  filter_upwards [eventually_ge_atTop C,eventually_ge_atTop K] with j hj hk div
  obtain ⟨a,h1,h2,h3⟩ := hC j hj div
  have hy := hK (j+1) (by omega)
  have ne : (terms (j+1)).headD 0 ≠ 0 := (lt_of_lt_of_le (Nat.two_pow_pos _) hy).ne'
  have ge : C ≤ ((terms (j+1)).headD 0).log2 :=
    le_of_not_gt fun h => (Nat.not_lt_of_ge hy) ((Nat.log2_lt ne).mp h)
  exact holeBound bound (Nat.log2_self_le ne) hp hp2 div (by omega)
    (h2.trans_le ge) (h1.trans (Nat.lt_pow_self (by decide))) h3

lemma shifts {p h : ℕ} (hp : p.Prime) (hp2 : 2 < p) (neg : p ∣ 2^h + 1)
    (s M : ℕ) :
    ∃ S : Finset ℕ, S.card = p ∧ ∀ i ∈ S, M < i ∧
      i < p.totient*(M+p+2) ∧ p ∣ 2^i + 2^s := by
  let d := p.totient
  have hd : 0 < d := Nat.totient_pos.mpr hp.pos
  let r := (s+h)%d
  have hr : r < d := Nat.mod_lt _ hd
  let f := fun k => r+d*(M+1+k)
  have inj : Function.Injective f := by
    intro k l e
    have aux := Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel e : d*(M+1+k) = d*(M+1+l))
    omega
  refine ⟨(Finset.range p).image f,by rw [Finset.card_image_of_injective _ inj,Finset.card_range],?_⟩
  intro i hi
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hi
  have kl := Finset.mem_range.mp hk
  have gl : M+1+k ≤ d*(M+1+k) := Nat.le_mul_of_pos_left _ hd
  refine ⟨by unfold f; omega,?_,?_⟩
  · have le := Nat.mul_le_mul_left d (show M+1+k ≤ M+p+1 by omega)
    change r + d*(M+1+k) < d*(M+p+2)
    rw [Nat.mul_succ d (M+p+1)]
    omega
  · have unit : 2^d ≡ 1 [MOD p] :=
      Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr (hp.odd_of_ne_two hp2.ne'))
    have eq (l : ℕ) : 2^(r+d*l) ≡ 2^r [MOD p] := by
      rw [pow_add,pow_mul]
      simpa using (unit.pow l).mul_left (2^r)
    have ep : 2^(f k) ≡ 2^(s+h) [MOD p] := by
      have he := eq ((s+h)/d)
      rw [show r+d*((s+h)/d) = s+h from Nat.mod_add_div _ _] at he
      exact (eq _).trans he.symm
    apply Nat.modEq_zero_iff_dvd.mp
    apply (ep.add_right (2^s)).trans
    rw [pow_add]
    exact Nat.modEq_zero_iff_dvd.mpr (by
      simpa [Nat.mul_add] using dvd_mul_of_dvd_right neg (2^s))

/-- If a power of two is -1 modulo p, every missing bit would
require an entire residue class of missing bits below the cutoff. -/
lemma fullBlock {p h : ℕ} (hp : p.Prime) (hp2 : 2 < p) (neg : p ∣ 2^h + 1)
    (tail : ∃ B, ∀ j ≥ B, Odd ((terms j).headD 0)) :
    ∀ᶠ j : ℕ in atTop, p ∣ (terms j).headD 0 →
      ∀ s : ℕ, s < ((terms (j+1)).headD 0).log2 → ((terms j).headD 0).testBit s = true := by
  have sparse := lateHoles hp hp2 tail
  obtain ⟨B,odd⟩ := tail
  let M := ∑ i ∈ Finset.range B, (terms i).headD 0
  have bound (v : ℕ) (hv : M < v) (he : 2 ∣ v) : v ∉ Set.range (fun j : ℕ => (terms j).headD 0) := by
    rintro ⟨j,rfl⟩
    by_cases hj : B ≤ j
    · exact Nat.not_even_iff_odd.mpr (odd _ hj) (even_iff_two_dvd.mpr he)
    · exact (Nat.not_lt_of_ge (Finset.single_le_sum (f := fun i => (terms i).headD 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_of_not_ge hj)))) hv
  obtain ⟨K,hK⟩ := escapes (2^(p.totient*(M+p+2)))
  filter_upwards [sparse,eventually_ge_atTop B,eventually_ge_atTop K] with j hj hb hk div s hs
  by_cases h0 : s = 0
  · subst s
    exact Nat.mod_two_eq_one_iff_testBit_zero.mp (Nat.odd_iff.mp (odd j hb))
  have hy := hK (j+1) (by omega)
  have ne : (terms (j+1)).headD 0 ≠ 0 := (lt_of_lt_of_le (Nat.two_pow_pos _) hy).ne'
  have ge : p.totient*(M+p+2) ≤ ((terms (j+1)).headD 0).log2 :=
    le_of_not_gt fun h => (Nat.not_lt_of_ge hy) ((Nat.log2_lt ne).mp h)
  by_contra fail
  obtain ⟨S,hc,hS⟩ := shifts hp hp2 neg s M
  have hn : S.card+1 < p := by
    apply hj div S
    intro i hi
    obtain ⟨hm,hl,hd⟩ := hS i hi
    refine ⟨by omega,hl.trans_le ge,?_⟩
    cases ha : ((terms j).headD 0).testBit i with
    | false => rfl
    | true =>
      exfalso
      refine excludeMask bound (Nat.log2_self_le ne) hp.one_lt div (by omega)
        (hl.trans_le ge) (hm.trans (Nat.lt_pow_self (by decide))) ha {s} ?_ ?_
      · simpa using (show 0 < s ∧ s < ((terms (j+1)).headD 0).log2 ∧
          ((terms j).headD 0).testBit s = false from ⟨by omega,hs,by simpa using fail⟩)
      · simpa using hd
  omega

lemma binaryStep {x y : ℕ} (oy : Odd y) (large : 1 < y)
    (apart : ∀ s : ℕ, 0 < s → ¬ (x.testBit s = true ∧ y.testBit s = true))
    (allBits : ∀ s : ℕ, s < y.log2 → x.testBit s = true) :
    y = 2^y.log2 + 1 ∧ 2^y.log2 ∣ x+1 := by
  have ne : y ≠ 0 := by omega
  have pos : 0 < y.log2 := by
    by_contra! he
    have b : y < 2^(y.log2+1) := Nat.lt_log2_self
    rw [show y.log2 = 0 by omega] at b
    norm_num at b
    omega
  have low : 1 < 2^y.log2 := Nat.one_lt_two_pow pos.ne'
  refine ⟨?_,?_⟩
  · apply Nat.eq_of_testBit_eq
    intro i
    rcases lt_trichotomy i y.log2 with h|rfl|h
    · rw [Nat.testBit_two_pow_add_gt h]
      by_cases hi : i = 0
      · subst i
        rw [Nat.mod_two_eq_one_iff_testBit_zero.mp (Nat.odd_iff.mp oy)]
        decide
      rw [Nat.testBit_lt_two_pow (Nat.one_lt_two_pow hi)]
      have hz : y.testBit i ≠ true := fun he => apart _ (by omega) ⟨allBits _ h,he⟩
      simpa using hz
    · rw [Nat.testBit_log2 ne,Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow low]
      rfl
    · have hl := Nat.pow_le_pow_right (by decide : 0 < 2) (show y.log2+1 ≤ i by omega)
      have hb : 2^y.log2 + 1 < 2^(y.log2+1) := by rw [pow_succ]; omega
      rw [Nat.testBit_lt_two_pow ((Nat.log2_lt ne).mp h),Nat.testBit_lt_two_pow (hb.trans_le hl)]
  · have hm : x % 2^y.log2 = 2^y.log2 - 1 := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_mod_two_pow,Nat.testBit_two_pow_sub_one]
      by_cases h : i < y.log2
      · simp [h, allBits i h]
      · simp [h]
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod,hm,Nat.mod_eq_of_lt low,Nat.sub_add_cancel (by omega),Nat.mod_self]

lemma deepFall {x y k R : ℕ} (shape : y = 2^k+1)
    (step : 2^k ∣ x+1) (big : 2*R+2 < y.gcd x) : R*y < x := by
  obtain ⟨a,ha⟩ := step
  have da : y.gcd x ∣ a + 1 := by
    apply (Nat.dvd_add_iff_right (Nat.gcd_dvd_right y x)).mpr
    rw [show x+(a+1) = y*a by rw [shape,add_mul,one_mul]; omega]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  have hi := Nat.le_of_dvd (by omega : 0 < a+1) da
  have mid := Nat.mul_le_mul_left (2^k) (show 2*R+2 ≤ a by omega)
  have low : 1 ≤ 2^k := Nat.two_pow_pos _
  have aux := Nat.mul_le_mul_left R low
  rw [shape]
  nlinarith

lemma leadingEscapes (B : ℕ) :
    ∀ᶠ j : ℕ in atTop, B < ((terms j).headD 0).log2 := by
  obtain ⟨K,hK⟩ := escapes (2^(B+1))
  filter_upwards [eventually_ge_atTop K] with j hj
  have hh := hK j hj
  have ne := (lt_of_lt_of_le (Nat.two_pow_pos _) hh).ne'
  exact lt_of_not_ge fun h => (Nat.not_lt_of_ge hh) ((Nat.log2_lt ne).mp (by omega))

/-- Both endpoints cannot have small prime factors late on an odd
tail. Apply the two bounds to complementary subsets of a long interval. -/
lemma factorGrowth (tail : ∃ B, ∀ j ≥ B, Odd ((terms j).headD 0)) (D : ℕ) :
    ∀ᶠ j : ℕ in atTop, D < ((terms (j+1)).headD 0).gcd ((terms j).headD 0) := by
  have allp : ∀ᶠ j : ℕ in atTop, ∀ p ∈ Finset.range (D+1), p.Prime → 2 < p →
      p ∣ (terms j).headD 0 →
      ∀ S : Finset ℕ, (∀ i ∈ S, 0 < i ∧ i < ((terms (j+1)).headD 0).log2 ∧
        ((terms j).headD 0).testBit i = false) → S.card+1 < p := by
    apply (eventually_all_finset _).mpr
    intro p _
    by_cases h : p.Prime ∧ 2 < p
    · filter_upwards [lateHoles h.1 h.2 tail] with j hj _ _
      exact hj
    · filter_upwards with j h1 h2
      exact (h ⟨h1,h2⟩).elim
  obtain ⟨B,odd⟩ := tail
  obtain ⟨K,hK⟩ := eventually_atTop.mp (allp.and (leadingEscapes (2*D)))
  filter_upwards [eventually_ge_atTop K,eventually_ge_atTop B] with j hj hb
  obtain ⟨_,_,hg,_⟩ := fresh (terms j) (heads j)
  let x := (terms j).headD 0
  let y := (terms (j+1)).headD 0
  change 1 < y.gcd x at hg
  by_contra! small
  let p := (y.gcd x).minFac
  have prime : p.Prime := Nat.minFac_prime hg.ne'
  have hd : p ∣ y.gcd x := Nat.minFac_dvd _
  have px := dvd_trans hd (Nat.gcd_dvd_right y x)
  have py := dvd_trans hd (Nat.gcd_dvd_left y x)
  have lo : 2 < p := by
    have := prime.two_le
    by_contra! le
    exact Nat.not_even_iff_odd.mpr (odd j hb) (even_iff_two_dvd.mpr ((show p=2 by omega) ▸ px))
  have up : p ≤ D := (Nat.le_of_dvd (by omega : 0 < y.gcd x) hd).trans small
  have mem := Finset.mem_range.mpr (show p < D+1 by omega)
  let S := Finset.Icc 1 (2*D)
  let T := S.filter fun i => x.testBit i = false
  have left := (hK j hj).1 p mem prime lo px T (by
    intro i hi
    obtain ⟨hs,he⟩ := Finset.mem_filter.mp hi
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hs
    exact ⟨hl,hu.trans_lt (hK _ (by omega : K ≤ j+1)).2,he⟩)
  have right := (hK (j+1) (by omega)).1 p mem prime lo py (S \ T) (by
    intro i hi
    obtain ⟨hs,he⟩ := Finset.mem_sdiff.mp hi
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hs
    refine ⟨hl,hu.trans_lt (hK _ (by omega : K ≤ j+1+1)).2,?_⟩
    have hx : x.testBit i = true := by
      cases ht : x.testBit i with
      | true => rfl
      | false => exact (he (Finset.mem_filter.mpr ⟨hs,ht⟩)).elim
    have ne := no_shared_high (odd j hb) (odd (j+1) (by omega)) hl
    have hn : ((terms (j+1)).headD 0).testBit i ≠ true := fun hi => ne ⟨hx,hi⟩
    simpa using hn)
  have a := Finset.card_sdiff_of_subset (show T ⊆ S from Finset.filter_subset _ _)
  have b : S.card = 2*D := by simp [S]
  omega

/-- On an odd tail, along multiples of any fixed prime for which
-1 is a power of two, the ratio of successor to term tends to zero. -/
lemma sharpFall (tail : ∃ B, ∀ j ≥ B, Odd ((terms j).headD 0)) :
    ∀ (p h R : ℕ), p.Prime → 2 < p → p ∣ 2^h+1 →
    ∀ᶠ j : ℕ in atTop, p ∣ (terms j).headD 0 →
      let x := (terms j).headD 0
      let y := (terms (j+1)).headD 0
      y = 2^y.log2+1 ∧ 2^y.log2 ∣ x+1 ∧ R*y < x := by
  intro p h R hp hp2 neg
  have full := fullBlock hp hp2 neg tail
  have growth := factorGrowth tail (2*R+2)
  obtain ⟨B,odd⟩ := tail
  filter_upwards [full,growth,eventually_ge_atTop B] with j hj hg hb div
  have oy := odd (j+1) (by omega)
  obtain ⟨shape,step⟩ := binaryStep oy (heads _) (fun _ hs =>
    no_shared_high (odd j hb) oy hs) (hj div)
  exact ⟨shape,step,deepFall shape step hg⟩

/-- On increasing steps the same bound is uniform in the prime,
including primes that have never previously occurred. -/
lemma riseHoles (tail : ∃ B, ∀ j ≥ B, Odd ((terms j).headD 0)) :
    ∀ᶠ j : ℕ in atTop, (terms j).headD 0 < (terms (j+1)).headD 0 →
      ∀ p : ℕ, p.Prime → 2 < p → p ∣ (terms j).headD 0 →
        ∀ S : Finset ℕ, (∀ i ∈ S, 0 < i ∧ i < ((terms (j+1)).headD 0).log2 ∧
          ((terms j).headD 0).testBit i = false) → S.card+1 < p := by
  obtain ⟨B,odd⟩ := tail
  let M := ∑ i ∈ Finset.range B, (terms i).headD 0
  have bound (v : ℕ) (hv : M < v) (he : 2 ∣ v) : v ∉ Set.range (fun j : ℕ => (terms j).headD 0) := by
    rintro ⟨j,rfl⟩
    by_cases hj : B ≤ j
    · exact Nat.not_even_iff_odd.mpr (odd _ hj) (even_iff_two_dvd.mpr he)
    · exact (Nat.not_lt_of_ge (Finset.single_le_sum (f := fun i => (terms i).headD 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_of_not_ge hj)))) hv
  filter_upwards [eventually_ge_atTop B, leadingEscapes M] with j hb large up p hp hp2 div
  let x := (terms j).headD 0
  let y := (terms (j+1)).headD 0
  have nx : x ≠ 0 := (lt_trans Nat.zero_lt_one (heads j)).ne'
  have ny : y ≠ 0 := (lt_trans Nat.zero_lt_one (heads (j+1))).ne'
  have hx : 0 < x.log2 := lt_of_le_of_lt (Nat.zero_le _) large
  have hxy : x.log2 < y.log2 := by
    rcases lt_trichotomy x.log2 y.log2 with h|h|h
    · exact h
    · apply False.elim
      exact no_shared_high (odd j hb) (odd (j+1) (by omega)) hx
        ⟨Nat.testBit_log2 nx,show y.testBit x.log2 = true by rw [h]; exact Nat.testBit_log2 ny⟩
    · exact False.elim (not_lt_of_ge ((Nat.log2_self_le nx).trans up.le) ((Nat.log2_lt ny).mp h))
  exact holeBound bound (Nat.log2_self_le ny) hp hp2 div hx hxy
    (large.trans (Nat.lt_pow_self (by decide))) (Nat.testBit_log2 nx)

/-- Is some fixed odd prime a divisor at arbitrarily late rises? -/
def H1 : Prop :=
    (∃ B, ∀ j ≥ B, Odd ((terms j).headD 0)) →
    (∀ D : ℕ, ∀ᶠ j : ℕ in atTop, D < ((terms (j+1)).headD 0).gcd ((terms j).headD 0)) →
    (∀ p : ℕ, p.Prime → 2 < p →
    ∀ᶠ j : ℕ in atTop, p ∣ (terms j).headD 0 →
      ∀ S : Finset ℕ, (∀ i ∈ S, 0 < i ∧ i < ((terms (j+1)).headD 0).log2 ∧
        ((terms j).headD 0).testBit i = false) → S.card+1 < p) →
    (∀ᶠ j : ℕ in atTop, (terms j).headD 0 < (terms (j+1)).headD 0 →
      ∀ p : ℕ, p.Prime → 2 < p → p ∣ (terms j).headD 0 →
        ∀ S : Finset ℕ, (∀ i ∈ S, 0 < i ∧ i < ((terms (j+1)).headD 0).log2 ∧
          ((terms j).headD 0).testBit i = false) → S.card+1 < p) →
    (∀ (p h R : ℕ), p.Prime → 2 < p → p ∣ 2^h+1 →
    ∀ᶠ j : ℕ in atTop, p ∣ (terms j).headD 0 →
      let x := (terms j).headD 0
      let y := (terms (j+1)).headD 0
      y = 2^y.log2+1 ∧ 2^y.log2 ∣ x+1 ∧ R*y < x) →
    ∃ p : ℕ, p.Prime ∧ 2 < p ∧ ∀ K : ℕ, ∃ j ≥ K,
      p ∣ (terms j).headD 0 ∧ (terms j).headD 0 < (terms (j+1)).headD 0

/-- For the primes where no power of two equals minus one, exclude
recurrence on rising steps subject to the digit and growth bounds. -/
def H2 : Prop :=
    (∃ B, ∀ j ≥ B, Odd ((terms j).headD 0)) →
    (∀ D : ℕ, ∀ᶠ j : ℕ in atTop, D < ((terms (j+1)).headD 0).gcd ((terms j).headD 0)) →
    (∀ p : ℕ, p.Prime → 2 < p →
    ∀ᶠ j : ℕ in atTop, p ∣ (terms j).headD 0 →
      ∀ S : Finset ℕ, (∀ i ∈ S, 0 < i ∧ i < ((terms (j+1)).headD 0).log2 ∧
        ((terms j).headD 0).testBit i = false) → S.card+1 < p) →
    (∀ᶠ j : ℕ in atTop, (terms j).headD 0 < (terms (j+1)).headD 0 →
      ∀ p : ℕ, p.Prime → 2 < p → p ∣ (terms j).headD 0 →
        ∀ S : Finset ℕ, (∀ i ∈ S, 0 < i ∧ i < ((terms (j+1)).headD 0).log2 ∧
          ((terms j).headD 0).testBit i = false) → S.card+1 < p) →
    (∀ (p h R : ℕ), p.Prime → 2 < p → p ∣ 2^h+1 →
    ∀ᶠ j : ℕ in atTop, p ∣ (terms j).headD 0 →
      let x := (terms j).headD 0
      let y := (terms (j+1)).headD 0
      y = 2^y.log2+1 ∧ 2^y.log2 ∣ x+1 ∧ R*y < x) →
    ∀ p : ℕ, p.Prime → 2 < p → (∀ h : ℕ, ¬ p ∣ 2^h+1) →
      ∀ᶠ j : ℕ in atTop, p ∣ (terms j).headD 0 →
        (terms (j+1)).headD 0 ≤ (terms j).headD 0

theorem main : H1 → H2 → OMA.R_oeis_a354087_R1.H1 := by
  intro recurs rest
  apply occupancy_of_even_recurrence
  by_contra! h
  obtain ⟨B,hB⟩ := h
  have odd : ∃ B, ∀ j ≥ B, Odd ((terms j).headD 0) :=
    ⟨B,fun j hj => Nat.not_even_iff_odd.mp fun he => hB j hj he.two_dvd⟩
  have holes := fun (p : ℕ) (hp : p.Prime) (hp2 : 2 < p) => lateHoles hp hp2 odd
  obtain ⟨p,hp,hp2,rises⟩ :=
    recurs odd (factorGrowth odd) holes (riseHoles odd) (sharpFall odd)
  have late : ∀ᶠ j : ℕ in atTop, p ∣ (terms j).headD 0 →
      (terms (j+1)).headD 0 ≤ (terms j).headD 0 := by
    by_cases e : ∃ h : ℕ, p ∣ 2^h+1
    · obtain ⟨h,he⟩ := e
      filter_upwards [sharpFall odd p h 1 hp hp2 he] with j hj div
      simpa only [one_mul] using (hj div).2.2.le
    · exact rest odd (factorGrowth odd) holes (riseHoles odd) (sharpFall odd) p hp hp2
        (not_exists.mp e)
  obtain ⟨K,hK⟩ := eventually_atTop.mp late
  obtain ⟨j,hj,div,up⟩ := rises K
  exact (Nat.not_lt_of_ge (hK j hj div)) up

end OMA.R_oeis_a354087_R1_H1_R2
