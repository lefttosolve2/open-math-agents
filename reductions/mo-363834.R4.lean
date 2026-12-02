import OMAStatements.S_mo_363834

/-!
# Common fibers and odd cyclic gaps for Sun's adjacent-sum conjecture

Zhi-Wei Sun posed the conjecture in "Some new problems in additive combinatorics"
(https://arxiv.org/abs/1309.1679) and in https://mathoverflow.net/questions/363834.
Beals, Gallian, Headley, and Jungreis use the row order for whole direct-product
groups in "Harmonious groups" (1991), Theorem 4.1; Corollary 4.3 covers whole
abelian groups of odd order, and Section 5 treats whole-group extensions.
See https://doi.org/10.1016/0097-3165(91)90034-E.
@marbin2050 gave the lexicographic traversal for full fibers of a prime-order
subgroup in note 522659 at https://lefttosolve.com/api/desk/board?problem=mo-363834.
Here both the quotient subset and the common fiber can be proper subsets,
and the argument works for any choice of the lifts in a nonsplit extension.

Write the fiber order as c_i and the quotient order as b_j, with lifts s(b_j).
Traverse s(b_j) + c_i with j varying first. Inner edges in column j project to
b_j + b_(j+1), and their lifts differ by 2*c_i, which is injective in odd order.
The row-boundary edges all project to the closing edge of the quotient order.
Their lifts differ by c_i + c_(i+1), including the final wrap. The cycle property
on each factor gives a cycle on the product. The reductions apply this construction
by induction on the ambient group order.

For example, take A = {0,1,2,3}^2 in (Z/5)^2, with the vertical axis as the
subgroup. Both factors have the order 0,1,3,2, with sum colors 1,4,0,2.
The example has 16 points, no nonzero translation period (all nonzero
translations have orbit length five), and is too large to be a single
arithmetic progression. Every edge x,y has another disjoint edge of the same
sum: A intersect (x+y-A) has at least seven points and discarding x,y and the
unique possible half-sum leaves a pair. An injective rational labeling
preserving equal sums of disjoint pairs is likewise impossible. Rectangle
comparisons force the label difference between rows 0 and 1 to be independent
of the first coordinate. With u_x the label at (x,0), lift the relations
0+2=1+1, 0+3=1+2, and 3+3=0+1 modulo five across those rows. They imply
u_2=2*u_1-u_0, u_3=3*u_1-2*u_0, and 2*u_3=u_0+u_1, hence u_1=u_0.

The additional odd-gap construction uses a homomorphism to an odd cyclic group.
When one cyclic ordering of the projected vertices has only odd positive gaps,
the increasing lifts give pairwise different odd edge sums below twice the
modulus. OMA PR 157851 previously handled arithmetic progressions and the more
general condition of a labeling by consecutive integers that preserves equal
pair sums. The present ordered representatives may have unequal cyclic gaps.

Credit: @thesky1231
-/

namespace OMA.R_mo_363834_R4

namespace SunOddGap

private def following {n : ℕ} (N : ℕ) (x : Fin n → ℕ) (i : Fin n) : ℕ :=
  if h : i.val+1 < n then x ⟨i.val+1,h⟩ else N

private theorem rotate_residue {n : ℕ} (i : Fin n) :
    (finRotate n i).val = (i.val+1)%n := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    rw [coe_finRotate]
    split
    · rename_i hi; simp [hi]
    · rename_i hi
      exact (Nat.mod_eq_of_lt (Nat.succ_lt_succ (Fin.val_lt_last hi))).symm

private theorem single_subtraction {a N : ℕ} (ha : a < 2*N) :
    a % N = if a < N then a else a-N := by
  by_cases h : a < N
  · rw [if_pos h,Nat.mod_eq_of_lt h]
  · rw [if_neg h,Nat.mod_eq_sub_mod (by omega : N ≤ a),Nat.mod_eq_of_lt (by omega)]

/-- Among the integers below twice an odd modulus, no two odd representatives are congruent. -/
private theorem odd_cast_inj {N a b : ℕ} (hN : Odd N) (ha : Odd a) (hb : Odd b)
    (hla : a < 2*N) (hlb : b < 2*N) (e : (a : ZMod N) = (b : ZMod N)) : a = b := by
  have h := (ZMod.natCast_eq_natCast_iff' a b N).mp e
  rw [single_subtraction hla,single_subtraction hlb] at h
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hb
  obtain ⟨w,hw⟩ := hN
  split at h <;> split at h <;> omega

/-- A translated ordering in an odd cyclic image, starting at coordinate zero.
All cyclic gaps are odd, including the last gap back to the first vertex. -/
private abbrev HasOddGaps {G : Type*} [AddCommGroup G] (A : Finset G) : Prop :=
  ∃ (N : ℕ) (_ : Odd N) (π : G →+ ZMod N) (c : ZMod N) (f : Fin A.card ≃ A) (x : Fin A.card → ℕ),
    StrictMono x ∧ (∀ i, x i < N) ∧ (∀ i, i.val = 0 → x i = 0) ∧
    (∀ i, π (f i : G) = (x i : ZMod N) + c) ∧
    (∀ i, Odd ((if h : i.val+1 < A.card then x ⟨i.val+1,h⟩ else N)-x i))

/-- The increasingly ordered representatives themselves have distinct cyclic adjacent sums. -/
theorem oddGap_cycle {G : Type*} [AddCommGroup G] (A : Finset G) (H : HasOddGaps A) :
    ∃ f : Fin A.card ≃ A, Function.Injective (fun i => (f i : G) + (f (finRotate _ i) : G)) := by
  obtain ⟨N,hN,π,c,f,x,hx,hb,hzero,hc,hg⟩ := H
  have next_mono : StrictMono (following N x) := by
    intro i j hij
    have he : i.val < j.val := hij
    have hi : i.val+1 < A.card := by omega
    dsimp only [following]
    rw [dif_pos hi]
    split
    · apply hx
      exact Nat.succ_lt_succ he
    · exact hb _
  have step (i) : x i < following N x i := by
    dsimp only [following]
    split
    · apply hx; exact Nat.lt_succ_self _
    · exact hb _
  have follow_bound (i) : following N x i ≤ N := by
    dsimp only [following]; split
    · exact (hb _).le
    · exact le_rfl
  have coords (i) : π (f (finRotate _ i) : G) = (following N x i : ZMod N) + c := by
    rw [hc]
    dsimp only [following]
    split
    · rename_i hi
      have hr : finRotate A.card i = ⟨i.val+1,hi⟩ :=
        Fin.ext ((rotate_residue i).trans (Nat.mod_eq_of_lt hi))
      rw [hr]
    · rename_i hi
      have hl : i.val+1 = A.card := by omega
      have hr : (finRotate A.card i).val = 0 := by rw [rotate_residue,hl,Nat.mod_self]
      rw [hzero _ hr,Nat.cast_zero,ZMod.natCast_self]
  let edge (i : Fin A.card) := x i + following N x i
  have lift_edge (i) : (edge i : ZMod N) + (c+c) = π ((f i : G) + (f (finRotate _ i) : G)) := by
    rw [map_add,hc,coords]
    simp only [edge,Nat.cast_add]
    abel
  have odd_edge (i) : Odd (edge i) := by
    have hs := step i
    have hg_i_value : Odd (following N x i-x i) := hg i
    obtain ⟨v,hv⟩ := hg_i_value
    exact ⟨x i+v,by dsimp only [edge]; omega⟩
  have bound (i) : edge i < 2*N := by dsimp only [edge]; have := hb i; have := follow_bound i; omega
  have emono : StrictMono edge := fun _ _ hij => Nat.add_lt_add (hx hij) (next_mono hij)
  refine ⟨f, fun i j e => emono.injective ?_⟩
  apply odd_cast_inj hN (odd_edge i) (odd_edge j) (bound i) (bound j)
  exact add_right_cancel ((lift_edge i).trans ((congrArg π e).trans (lift_edge j).symm))

end SunOddGap

private theorem val_rotate_mod {t : ℕ} (i : Fin t) :
    (finRotate t i).val = (i.val+1)%t := by
  rcases t with _ | t
  · exact i.elim0
  · rw [coe_finRotate]
    split
    · rename_i hi
      simp [hi]
    · rename_i hi
      exact (Nat.mod_eq_of_lt (Nat.succ_lt_succ (Fin.val_lt_last hi))).symm

private theorem rotate_coords {m n : ℕ} (i : Fin (m+1)) (j : Fin (n+1)) :
    finRotate ((m+1)*(n+1)) (finProdFinEquiv (i,j)) =
      finProdFinEquiv (if j.val < n then (i, finRotate _ j) else (finRotate _ i, 0)) := by
  have hmul : (n+1)*i.val+(n+1) ≤ (m+1)*(n+1) := by
    rw [← Nat.mul_succ, Nat.mul_comm (n+1) (i.val+1)]
    exact Nat.mul_le_mul_right _ i.isLt
  have hprod : 0 < (m+1)*(n+1) := by positivity
  by_cases hj : j.val < n
  · rw [if_pos hj]
    apply Fin.ext
    rw [val_rotate_mod]
    change (j.val + (n+1)*i.val + 1) % ((m+1)*(n+1)) = (finRotate _ j).val + (n+1)*i.val
    rw [val_rotate_mod, Nat.mod_eq_of_lt (show j.val+1<n+1 by omega), Nat.mod_eq_of_lt]
    all_goals omega
  · rw [if_neg hj]
    have hjl : j.val = n := by omega
    apply Fin.ext
    rw [val_rotate_mod]
    change (j.val + (n+1)*i.val + 1) % ((m+1)*(n+1)) = 0 + (n+1)*(finRotate _ i).val
    rw [val_rotate_mod, zero_add, hjl]
    have hstep : n+(n+1)*i.val+1 = (n+1)*(i.val+1) := by ring
    rw [hstep]
    by_cases hi : i.val < m
    · have ht : (n+1)*(i.val+1)<(m+1)*(n+1) := by
        rw [Nat.mul_comm (n+1) (i.val+1)]
        exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      rw [Nat.mod_eq_of_lt (show i.val + 1 < m + 1 by omega), Nat.mod_eq_of_lt ht]
    · have hv : i.val=m := by omega
      rw [hv, Nat.mod_self, Nat.mul_comm (n + 1) (m + 1), Nat.mod_self, Nat.mul_zero]

variable {G Q : Type*} [AddCommGroup G] [AddCommGroup Q]

/-- A lexicographic cyclic traversal lifts a quotient cycle through a kernel cycle. -/
theorem rectangular {m n : ℕ} (π : G →+ Q) (a : Fin (n+1) → G) (h : Fin (m+1) → G)
    (hh : ∀ i, π (h i) = 0)
    (hd : Function.Injective fun i => h i + h i)
    (ha : Function.Injective fun j => π (a j) + π (a (finRotate _ j)))
    (hc : Function.Injective fun i => h i + h (finRotate _ i)) :
    Function.Injective (fun t : Fin ((m+1)*(n+1)) =>
      let p := finProdFinEquiv.symm t
      let q := finProdFinEquiv.symm (finRotate _ t)
      (a p.2 + h p.1) + (a q.2 + h q.1)) := by
  intro x y heq
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨k,l⟩,rfl⟩ := finProdFinEquiv.surjective y
  dsimp only at heq
  rw [rotate_coords i j, rotate_coords k l] at heq
  simp only [Equiv.symm_apply_apply] at heq
  have unif (v : Fin (m+1)) (u : Fin (n+1)) :
      π ((a u + h v) +
        (a (if u.val < n then (v, finRotate _ u) else (finRotate _ v, 0)).2 +
         h (if u.val < n then (v, finRotate _ u) else (finRotate _ v, 0)).1)) =
        π (a u) + π (a (finRotate _ u)) := by
    by_cases hu : u.val < n
    · simp [if_pos hu, hh]
    · have hu' : u = Fin.last n := Fin.ext (by simp only [Fin.val_last]; omega)
      simp [hh, hu']
  have hjl : j = l := ha ((unif i j).symm.trans ((congrArg π heq).trans (unif k l)))
  subst l
  have hik : i = k := by
    by_cases hj : j.val < n
    · simp only [if_pos hj] at heq
      apply hd
      apply add_left_cancel (a := a j + a (finRotate _ j))
      calc
        a j + a (finRotate _ j) + (h i + h i) = _ := by abel
        _ = _ := heq
        _ = _ := by ac_rfl
    · simp only [if_neg hj] at heq
      apply hc
      apply add_left_cancel (a := a j + a 0)
      calc
        a j + a 0 + (h i + h (finRotate _ i)) = _ := by abel
        _ = _ := heq
        _ = _ := by ac_rfl
  subst k
  rfl

/-- Transfer the rectangular construction to the cyclic arrangement of a finite subset. -/
theorem rectangular_finset {m n : ℕ} (π : G →+ Q) (A : Finset G)
    (a : Fin (n+1) → G) (h : Fin (m+1) → G)
    (e : Fin (m+1) × Fin (n+1) ≃ A)
    (he : ∀ i j, (e (i,j) : G) = a j + h i)
    (hh : ∀ i, π (h i) = 0)
    (hd : Function.Injective fun i => h i + h i)
    (ha : Function.Injective fun j => π (a j) + π (a (finRotate _ j)))
    (hc : Function.Injective fun i => h i + h (finRotate _ i)) :
    ∃ f : Fin A.card ≃ A, Function.Injective (fun i => (f i : G) + (f (finRotate _ i) : G)) := by
  have hcard : (m+1)*(n+1) = A.card := by simpa using Fintype.card_congr e
  let f := (finCongr hcard.symm).trans (finProdFinEquiv.symm.trans e)
  refine ⟨f, ?_⟩
  have hrot (i : Fin A.card) :
      Fin.cast hcard.symm (finRotate _ i) = finRotate _ (Fin.cast hcard.symm i) := by
    apply Fin.ext
    change (finRotate _ i).val = (finRotate _ (Fin.cast hcard.symm i)).val
    rw [val_rotate_mod, val_rotate_mod]
    simp [hcard]
  have hf (i : Fin A.card) :
      (f i : G) = a (finProdFinEquiv.symm (Fin.cast hcard.symm i)).2 +
        h (finProdFinEquiv.symm (Fin.cast hcard.symm i)).1 := by
    unfold f
    exact he _ _
  intro i j hij
  apply Fin.ext
  have hij' : Fin.cast hcard.symm i = Fin.cast hcard.symm j := by
    apply rectangular π a h hh hd ha hc
    simpa only [hf, hrot] using hij
  exact congrArg (fun x : Fin ((m+1)*(n+1)) => x.val) hij'

/-- Doubling is injective on an odd-order finite additive group. -/
theorem odd_double_injective [Fintype G] (hG : Odd (Fintype.card G)) :
    Function.Injective fun x : G => x + x := by
  intro x y hxy
  have h2 : 2 • (x - y) = 0 := by calc
    _ = (x + x) - (y + y) := by rw [two_nsmul]; abel
    _ = 0 := sub_eq_zero.mpr hxy
  obtain ⟨k, hk⟩ := hG
  have hzero : Fintype.card G • (x - y) = 0 := card_nsmul_eq_zero
  rw [hk, add_nsmul, mul_nsmul, one_nsmul, h2, smul_zero, zero_add] at hzero
  exact sub_eq_zero.mp hzero

/-- A finite subset has an ordering with distinct neighboring sums. -/
private abbrev HasCycle (A : Finset G) : Prop :=
  ∃ f : Fin A.card ≃ A, Function.Injective (fun i => (f i : G) + (f (finRotate _ i) : G))

/-- Lift the traversal of a finite subset in a quotient through a traversal of its kernel fibers. -/
theorem lift_finsets [Fintype G] (hG : Odd (Fintype.card G))
    {K : Type*} [AddCommGroup K] (ι : K →+ G) (hi : Function.Injective ι)
    (π : G →+ Q) (hk : ∀ x, π (ι x) = 0)
    (A : Finset G) (B : Finset Q) (C : Finset K)
    (e : C × B ≃ A) (a : B → G) (ha : ∀ b, π (a b) = (b : Q))
    (he : ∀ c b, (e (c,b) : G) = a b + ι (c : K))
    (hB : 0 < B.card) (hC : 0 < C.card) (hb : HasCycle B) (hc : HasCycle C) :
    HasCycle A := by
  obtain ⟨b, hb⟩ := hb
  obtain ⟨c, hc⟩ := hc
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hB.ne'
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hC.ne'
  have hrot {t s : ℕ} (h : t = s) (x : Fin t) :
      (finCongr h) (finRotate _ x) = finRotate _ ((finCongr h) x) := by subst s; rfl
  let f := (finCongr hn.symm).trans b
  let g := (finCongr hm.symm).trans c
  apply rectangular_finset π A (a ∘ f) (ι ∘ Subtype.val ∘ g) ((g.prodCongr f).trans e)
  · exact fun i j => he (g i) (f j)
  · exact fun i => hk (g i)
  · intro i j hij
    apply g.injective
    apply Subtype.ext
    exact hi (odd_double_injective hG hij)
  · intro i j hij
    apply (finCongr hn.symm).injective
    apply hb
    simpa only [Function.comp_apply, ha, f, Equiv.trans_apply, hrot] using hij
  · intro i j hij
    apply (finCongr hm.symm).injective
    apply hc
    apply hi
    simpa only [Function.comp_apply, g, Equiv.trans_apply, hrot, map_add] using hij

/-- A quotient subset and a common subset of one subgroup give a rectangular
description of A. The common subset need not be the entire subgroup. -/
private abbrev HasRectangularDecomposition (A : Finset G) : Prop :=
  ∃ (K : AddSubgroup G) (B : Finset (G ⧸ K)) (C : Finset K)
    (s : B → G) (e : C × B ≃ A),
    2 < B.card ∧ 2 < C.card ∧
    (∀ b, QuotientAddGroup.mk' K (s b) = (b : G ⧸ K)) ∧
    (∀ c b, (e (c,b) : G) = s b + (c.val : G))

/-- A counterexample of minimum ambient group order cannot have a
rectangular decomposition with both sides of size at least three. -/
theorem reduce_rectangular
    (base : ∀ (G : Type) [AddCommGroup G] [Fintype G], Odd (Fintype.card G) →
      ∀ A : Finset G, 2 < A.card → ¬ HasRectangularDecomposition A → HasCycle A) :
    ∀ (G : Type) [AddCommGroup G] [Fintype G], Odd (Fintype.card G) →
      ∀ A : Finset G, 2 < A.card → HasCycle A := by
  classical
  suffices all : ∀ q : ℕ, ∀ (G : Type) [AddCommGroup G] [Fintype G], Nat.card G = q →
      Odd (Fintype.card G) → ∀ A : Finset G, 2 < A.card → HasCycle A by
    exact fun G _ _ hG A hA => all _ G rfl hG A hA
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro G _ _ hcard hG A hA
    by_cases hper : HasRectangularDecomposition A
    · obtain ⟨K, B, C, s, e, hB, hC, hs, he⟩ := hper
      let := Fintype.ofFinite K
      let := Fintype.ofFinite (G ⧸ K)
      have hprod : Nat.card K * Nat.card (G ⧸ K) = Nat.card G := K.card_mul_index
      have hodd : Odd (Nat.card K) ∧ Odd (Nat.card (G ⧸ K)) := by
        apply Nat.odd_mul.mp
        rwa [hprod, Nat.card_eq_fintype_card]
      have hBcard : 2 < Nat.card (G ⧸ K) := by
        rw [Nat.card_eq_fintype_card]
        exact hB.trans_le B.card_le_univ
      have hCcard : 2 < Nat.card K := by
        rw [Nat.card_eq_fintype_card]
        exact hC.trans_le C.card_le_univ
      have hsmallK : Nat.card K < q := by rw [← hcard, ← hprod]; nlinarith
      have hsmallQ : Nat.card (G ⧸ K) < q := by rw [← hcard, ← hprod]; nlinarith
      have hcC : HasCycle C :=
        ih _ hsmallK K rfl (by simpa only [Nat.card_eq_fintype_card] using hodd.1) _ hC
      have hcB : HasCycle B :=
        ih _ hsmallQ (G ⧸ K) rfl (by simpa only [Nat.card_eq_fintype_card] using hodd.2) _ hB
      apply lift_finsets hG K.subtype Subtype.val_injective (QuotientAddGroup.mk' K)
        (fun x => (QuotientAddGroup.eq_zero_iff _).2 x.property)
        A B C e s hs he (by omega) (by omega) hcB hcC
    · exact base G hG A hA hper

/-- The remaining cases with even cardinality. -/
def H1 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G], Odd (Fintype.card G) →
    ∀ A : Finset G, 2 < A.card → Even A.card →
      (¬ ∃ (K : AddSubgroup G) (B : Finset (G ⧸ K)) (C : Finset K)
        (s : B → G) (e : C × B ≃ A),
        2 < B.card ∧ 2 < C.card ∧
        (∀ b, QuotientAddGroup.mk' K (s b) = (b : G ⧸ K)) ∧
        (∀ c b, (e (c,b) : G) = s b + (c.val : G))) →
      ∃ f : Fin A.card ≃ A, Function.Injective (fun i => (f i : G) + (f (finRotate _ i) : G))

/-- Odd-cardinality cases with neither a common-fiber decomposition nor an odd-gap cyclic image. -/
def H2 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G], Odd (Fintype.card G) →
    ∀ A : Finset G, 2 < A.card → Odd A.card →
      (¬ ∃ (K : AddSubgroup G) (B : Finset (G ⧸ K)) (C : Finset K)
        (s : B → G) (e : C × B ≃ A),
        2 < B.card ∧ 2 < C.card ∧
        (∀ b, QuotientAddGroup.mk' K (s b) = (b : G ⧸ K)) ∧
        (∀ c b, (e (c,b) : G) = s b + (c.val : G))) →
      (¬ ∃ (N : ℕ) (_ : Odd N) (π : G →+ ZMod N) (c : ZMod N)
          (f : Fin A.card ≃ A) (x : Fin A.card → ℕ),
        StrictMono x ∧ (∀ i, x i < N) ∧ (∀ i, i.val = 0 → x i = 0) ∧
        (∀ i, π (f i : G) = (x i : ZMod N) + c) ∧
        (∀ i, Odd ((if h : i.val+1 < A.card then x ⟨i.val+1,h⟩ else N)-x i))) →
      ∃ f : Fin A.card ≃ A, Function.Injective (fun i => (f i : G) + (f (finRotate _ i) : G))

theorem main : H1 → H2 → type_of% @OMA.S_mo_363834.main := by
  intro he ho
  apply reduce_rectangular
  intro G _ _ hG A hA hrect
  rcases Nat.even_or_odd A.card with hp | hp
  · exact he G hG A hA hp hrect
  · by_cases hgap : SunOddGap.HasOddGaps A
    · exact SunOddGap.oddGap_cycle A hgap
    · exact ho G hG A hA hp hrect hgap

end OMA.R_mo_363834_R4
