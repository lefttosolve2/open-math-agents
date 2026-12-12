import OMAReductions.R_oeis_a374916_R1

/-
Credit: @billylubanski
Every positive support size occurs. At a first record the largest prime
is new to the preceding triple. Removing it leaves a legal candidate
smaller than the chosen term, hence already used. The remaining questions
are local movement between the three base classes and exchange of one
large prime at a time.

Uses the PrimorialTriples lemmas of the parent reduction, via LTS Wiki.
Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a374916.R1.lean
-/
namespace OMA.R_oeis_a374916_R1_H1_R1
open OMA.S_oeis_a374916 PrimorialTriples Finset Filter

/-- At fixed support size the three allowed small-prime patterns all occur. -/
def H1 : Prop := ∀ i x : ℕ, 2 ≤ i → 0 < x → x%30 ∈ residues →
  ∃ j : ℕ, 2 ≤ j ∧ (a j).primeFactors.card = (a i).primeFactors.card ∧
    ∀ p : ℕ, p ≤ 5 → (p ∈ (a j).primeFactors ↔ p ∈ x.primeFactors)

/-- Replacement of one large prime by another preserves occurrence of a support. -/
def H2 : Prop := ∀ i p q : ℕ, 2 ≤ i → p ∈ (a i).primeFactors → 5 < p →
  q.Prime → 5 < q → q ∉ (a i).primeFactors →
  ∃ j : ℕ, 2 ≤ j ∧ (a j).primeFactors = insert q ((a i).primeFactors.erase p)

private theorem factors {z t : ℕ} (h : rad z = primorial t) :
    z.primeFactors = Nat.primesLE t := by
  have he := congrArg Nat.primeFactors h
  rwa [rad, Nat.primeFactors_prod_primeFactors, primeFactors_primorial] at he

theorem support_unbounded (k : ℕ) : ∃ n, k ≤ (a (n+1)).primeFactors.card := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 (Nat.tendsto_primeCounting.eventually
    (eventually_ge_atTop (3*k+1)))
  obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes (m+3)
  obtain ⟨j,hj,h⟩ := every_primorial p pr (by omega)
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hj
  have big : 3*k+1 ≤ (Nat.primesLE p).card := by
    rw [Nat.primesLE_card_eq_primeCounting]
    exact hm _ (by omega)
  have h1 := (consecutive_positive n).1
  have h2 := (consecutive_positive (n+1)).1
  have h3 := (consecutive_positive (n+2)).1
  rw [← factors h, Nat.primeFactors_mul (mul_pos h1 h2).ne' h3.ne',
    Nat.primeFactors_mul h1.ne' h2.ne'] at big
  have ub := (card_union_le ((a (n+1)).primeFactors ∪ (a (n+2)).primeFactors) (a (n+3)).primeFactors).trans
    (Nat.add_le_add_right (card_union_le (a (n+1)).primeFactors (a (n+2)).primeFactors)
      (a (n+3)).primeFactors.card)
  by_contra! fail
  have := big.trans ub
  have ha := fail n
  have hb : (a (n+2)).primeFactors.card < k := fail (n+1)
  have hc : (a (n+3)).primeFactors.card < k := fail (n+2)
  omega

private theorem prior (n k : ℕ) (hk : 0 < k)
    (h : ∀ j, j < n+2 → (a (j+1)).primeFactors.card < k) :
    ∃ s, (a (n+1) * a (n+2)).primeFactors ⊆ Nat.primesLE s ∧
      (Nat.primesLE s \ (a (n+1) * a (n+2)).primeFactors).card < k := by
  cases n with
  | zero =>
    have heq : (a 1 * a 2).primeFactors = Nat.primesLE 2 := by
      change Nat.primeFactors (1 * 2) = Nat.primesLE 2
      rw [one_mul, Nat.prime_two.primeFactors]
      ext p
      rw [mem_singleton, Nat.mem_primesLE]
      exact ⟨fun h => by subst p; exact ⟨le_rfl,Nat.prime_two⟩,fun h => le_antisymm h.1 h.2.two_le⟩
    exact ⟨2, heq.subset, by rw [heq]; simpa using hk⟩
  | succ n =>
    obtain ⟨s,hs⟩ := (triple n).2.2
    have heq := factors hs
    rw [mul_assoc, Nat.primeFactors_mul (consecutive_positive n).1.ne'
      (mul_pos (consecutive_positive n).2 (consecutive_positive (n+1)).2).ne'] at heq
    refine ⟨s, ?_, ?_⟩
    · rw [← heq]
      exact subset_union_right
    · apply lt_of_le_of_lt _ (h n (by omega))
      apply card_le_card
      intro r hr
      obtain ⟨hr, hn⟩ := mem_sdiff.mp hr
      rw [← heq] at hr
      exact (mem_union.mp hr).resolve_right hn

private theorem trim {B F : Finset ℕ} {s t : ℕ} (cover : B ∪ F = Nat.primesLE t)
    (dis : Disjoint F B) (old : B ⊆ Nat.primesLE s)
    (small : (Nat.primesLE s \ B).card < F.card) :
    ∃ p ∈ F, B ⊆ Nat.primesLE (p-1) ∧ Nat.primesLE (p-1) \ B = F.erase p := by
  have ne : F.Nonempty := card_pos.mp (by omega)
  let p := F.max' ne
  have pm : p ∈ F := F.max'_mem ne
  have pt := Nat.mem_primesLE.mp (cover ▸ mem_union_right B pm : p ∈ Nat.primesLE t)
  have sp : s < p := by
    by_contra! hle
    apply small.not_ge
    apply card_le_card
    intro r hr
    exact mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨(F.le_max' r hr).trans hle,
      (Nat.mem_primesLE.mp (cover ▸ mem_union_right B hr : r ∈ Nat.primesLE t)).2⟩,
      disjoint_left.mp dis hr⟩
  refine ⟨p, pm, old.trans (Nat.primesLE_mono (by omega)), ?_⟩
  ext r
  constructor
  · intro h
    obtain ⟨hr,hb⟩ := mem_sdiff.mp h
    obtain ⟨hr,pr⟩ := Nat.mem_primesLE.mp hr
    have hrt : r ∈ Nat.primesLE t := Nat.mem_primesLE.mpr ⟨by omega,pr⟩
    rw [← cover] at hrt
    exact mem_erase.mpr ⟨by omega,(mem_union.mp hrt).resolve_left hb⟩
  · intro h
    obtain ⟨hne,hm⟩ := mem_erase.mp h
    have hle : r ≤ p := F.le_max' r hm
    have pr := (Nat.mem_primesLE.mp (cover ▸ mem_union_right B hm : r ∈ Nat.primesLE t)).2
    exact mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega,pr⟩,disjoint_left.mp dis hm⟩

theorem support_size (k : ℕ) (hk : 0 < k) :
    ∃ i, 2 ≤ i ∧ (a i).primeFactors.card = k := by
  classical
  let H := support_unbounded k
  have hrec := Nat.find_spec H
  have old : ∀ j, j < Nat.find H → (a (j+1)).primeFactors.card < k :=
    fun j hj => lt_of_not_ge (Nat.find_min H hj)
  generalize Nat.find H = r at hrec old
  have hne : r ≠ 0 := by
    intro h
    rw [h] at hrec
    change k ≤ (Nat.primeFactors 1).card at hrec
    simp at hrec
    omega
  refine ⟨r+1, by omega, le_antisymm ?_ hrec⟩
  by_contra! more
  have hr : 2 ≤ r := by
    by_contra! he
    rw [show r = 1 by omega] at more
    change k < (Nat.primeFactors 2).card at more
    rw [Nat.prime_two.primeFactors,card_singleton] at more
    omega
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hr
  let j := a (n+1)
  let i := a (n+2)
  let z := a (n+3)
  have hj : 0 < j := (consecutive_positive n).1
  have hi : 0 < i := (consecutive_positive n).2
  have hz : 0 < z := (consecutive_positive (n+1)).2
  obtain ⟨s,hs,small⟩ := prior n k hk old
  obtain ⟨h1,h2,t,ht⟩ := triple n
  have heq := factors ht
  rw [Nat.primeFactors_mul (mul_pos hj hi).ne' hz.ne'] at heq
  obtain ⟨p,pm,bound,eq⟩ := trim heq (h1.mul_right h2).disjoint_primeFactors hs
    (small.trans more)
  let x := ∏ q ∈ Nat.primesLE (p-1) \ (j*i).primeFactors, q
  have xp : 0 < x := fill_pos i j (p-1)
  have xf : x.primeFactors = z.primeFactors.erase p :=
    (fill_factors i j (p-1)).trans eq
  have xd : x ∣ z := by
    have hd := (Nat.prod_primeFactors_dvd_iff hz.ne').mpr (xf.subset.trans (erase_subset _ _))
    rw [fill_factors] at hd
    exact hd
  have lt : x < z := by
    apply lt_of_le_of_ne (Nat.le_of_dvd hz xd)
    intro e
    rw [e] at xf
    exact (erase_ssubset pm).ne xf.symm
  have used : x ∈ terms n := by
    by_contra fresh
    obtain ⟨ci,cj,full⟩ := fill_works i j (p-1) hi hj bound
    apply lt.not_ge
    apply (chosen n).2
    rw [Set.mem_ofPred_eq]
    dsimp only
    rw [(first_two n).1,(first_two n).2]
    exact ⟨xp,fresh,ci,cj,p-1,full⟩
  obtain ⟨l,hl,hx⟩ := (in_prefix n x).mp used
  have prev := old l hl
  rw [hx,xf,card_erase_of_mem pm] at prev
  change k < z.primeFactors.card at more
  omega

private theorem reach (h1 : H1) (h2 : H2) (x : ℕ) (hx : 0 < x) (mod : x%30 ∈ residues) :
    ∃ j : ℕ, 2 ≤ j ∧ (a j).primeFactors = x.primeFactors := by
  classical
  let G := x.primeFactors
  have hcard : 0 < G.card := by
    by_contra! hc
    have hnil : x.primeFactors = ∅ := card_eq_zero.mp (by change G.card = 0; omega)
    rcases Nat.primeFactors_eq_empty.mp hnil with h|h
    · omega
    · subst x
      exact (by decide : ¬ 1%30 ∈ residues) mod
  obtain ⟨i,hi,ic⟩ := support_size G.card hcard
  obtain ⟨j,hj,jc,jp⟩ := h1 i x hi hx mod
  let P := fun d : ℕ => ∃ k, 2 ≤ k ∧ (a k).primeFactors.card = G.card ∧
    (∀ p : ℕ, p ≤ 5 → (p ∈ (a k).primeFactors ↔ p ∈ G)) ∧
    ((a k).primeFactors \ G).card = d
  have ex : ∃ d, P d := ⟨_, j, hj, jc.trans ic, jp, rfl⟩
  obtain ⟨k,hk,kc,kp,kd⟩ := Nat.find_spec ex
  let F := (a k).primeFactors
  by_cases same : F = G
  · exact ⟨k,hk,same⟩
  obtain ⟨p,pf,pg⟩ := not_subset.mp
    (show ¬F ⊆ G from fun h => same (eq_of_subset_of_card_le h kc.ge))
  obtain ⟨q,qg,qf⟩ := not_subset.mp
    (show ¬G ⊆ F from fun h => same (eq_of_subset_of_card_le h kc.le).symm)
  have p5 : 5 < p := lt_of_not_ge (fun h => pg ((kp p h).mp pf))
  have q5 : 5 < q := lt_of_not_ge (fun h => qf ((kp q h).mpr qg))
  obtain ⟨l,hl,lf⟩ := h2 k p q hk pf p5 (Nat.prime_of_mem_primeFactors qg) q5 qf
  have smaller : (a l).primeFactors \ G ⊂ F \ G := by
    rw [lf]
    refine ⟨?_, ?_⟩
    · intro r hr
      obtain ⟨hr,hg⟩ := mem_sdiff.mp hr
      rcases mem_insert.mp hr with e|h
      · exact False.elim (hg (e.symm ▸ qg))
      · exact mem_sdiff.mpr ⟨(mem_erase.mp h).2,hg⟩
    · intro h
      have hp := (mem_sdiff.mp (h (mem_sdiff.mpr ⟨pf,pg⟩))).1
      rcases mem_insert.mp hp with e|h'
      · exact pg (e.symm ▸ qg)
      · exact (mem_erase.mp h').1 rfl
  apply False.elim
  apply Nat.find_min ex ((card_lt_card smaller).trans_eq kd)
  refine ⟨l,hl,?_,?_,rfl⟩
  · rw [lf,card_insert_of_notMem (fun h => qf (mem_erase.mp h).2),card_erase_of_mem pf,kc]
    omega
  · intro r hr
    rw [lf,mem_insert,mem_erase]
    have hp : r ≠ p := by omega
    have hq : r ≠ q := by omega
    exact ⟨fun h => (kp r hr).mp (h.resolve_left hq).2,
      fun h => Or.inr ⟨hp,(kp r hr).mpr h⟩⟩

theorem main : H1 → H2 → OMA.R_oeis_a374916_R1.H1 := by
  intro h1 h2 x hx mod
  obtain ⟨j,hj,eq⟩ := reach h1 h2 x hx mod
  have aj : 0 < a j := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ j)
    exact (consecutive_positive n).1
  have rx : 0 < rad x := prod_pos (fun _ h => (Nat.prime_of_mem_primeFactors h).pos)
  have same : (rad x).primeFactors = (a j).primeFactors :=
    (Nat.primeFactors_prod_primeFactors x).trans eq.symm
  have le : rad x ≤ a j := Nat.le_of_dvd aj
    ((Nat.prod_primeFactors_dvd_iff aj.ne').mpr eq.symm.subset)
  rcases le.eq_or_lt with e|lt
  · exact ⟨j,hj,e.symm⟩
  obtain ⟨k,hk,_,hit⟩ := catalogue_earlier j (rad x) (by omega) rx lt same
  have rmod := (classes_unchanged rx hx (Nat.primeFactors_prod_primeFactors x)).mpr mod
  have kne : k ≠ 1 := by
    intro h
    rw [←hit,h] at rmod
    exact (by decide : ¬1%30 ∈ residues) rmod
  exact ⟨k,by omega,hit⟩

end OMA.R_oeis_a374916_R1_H1_R1
