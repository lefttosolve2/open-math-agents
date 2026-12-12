import OMAReductions.R_OeisA160324_conjecture1_R1

-- Reduction OeisA160324.conjecture1.R1.H2.R2 of step OeisA160324.conjecture1.R1.H2
-- Credit: @vovakirdan
/-!
## A one-coordinate criterion for square, pentagonal and hexagonal sums

Put M = 6n+1. Retain the signed u congruent to 5 modulo 6 for which
4M - u^2 = 27 g^2 d and -2 is a square modulo d. A pigeonhole proof
recovers a binary norm, and removing the gcd proves the converse.
In particular the test is exact for projection onto the u-axis of
the level-27 equation. The level-27 restriction itself is sufficient,
with a cap condition, and is not claimed to be necessary for the target.

The integral cap construction is adapted from iLvoznyi, Theorem 2.2
in Zenodo 24763614. Here the moments sum over distinct u, with no
multiplicities and no real square roots. The original paper discusses
weighted sums and a conditional result under GRH. Neither GRH nor
those analytic estimates enter this proof. Both remaining arithmetic
hypotheses are open.
-/
namespace OMA.R_OeisA160324_conjecture1_R1_H2_R2

open OeisA160324 (a polygonalNumber hexagonal)
open Finset
open scoped Classical

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/OeisA160324.conjecture1.R2.lean#L53-L70 (via LTS Wiki)
private theorem polygonal_identity (k t : ℕ) :
    2 * (polygonalNumber k t : ℤ) =
      ((k - 2 : ℕ) : ℤ) * (t : ℤ) * ((t : ℤ) - 1) + 2 * (t : ℤ) := by
  have hd : 2 * (t * (t - 1) / 2) = t * (t - 1) :=
    Nat.mul_div_cancel' (Nat.two_dvd_mul_sub_one t)
  have hd' : 2 * ((t * (t - 1) / 2 : ℕ) : ℤ) = ((t * (t - 1) : ℕ) : ℤ) := by
    exact_mod_cast hd
  have hprod : ((t * (t - 1) : ℕ) : ℤ) = (t : ℤ) * ((t : ℤ) - 1) := by
    cases t with
    | zero => norm_num
    | succ t =>
      push_cast [Nat.cast_sub (Nat.succ_pos t)]
      ring
  calc
    _ = ((k - 2 : ℕ) : ℤ) * (2 * ((t * (t - 1) / 2 : ℕ) : ℤ)) + 2 * (t : ℤ) := by
      simp only [polygonalNumber, Nat.cast_add, Nat.cast_mul]
      ring
    _ = _ := by rw [hd', hprod]; ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/OeisA160324.conjecture1.R2.lean#L72-L77 (via LTS Wiki)
private theorem pentagonal_bound (t : ℕ) : t ^ 2 ≤ OeisA160324.pentagonal t := by
  have ht : (t : ℤ) ≤ (t : ℤ) ^ 2 := by
    exact_mod_cast (by simpa [pow_two] using Nat.le_mul_self t : t ≤ t ^ 2)
  have hp := polygonal_identity 5 t
  change 2 * (OeisA160324.pentagonal t : ℤ) = 3 * (t : ℤ) * ((t : ℤ) - 1) + 2 * (t : ℤ) at hp
  exact_mod_cast (show (t : ℤ) ^ 2 ≤ (OeisA160324.pentagonal t : ℤ) by nlinarith)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/OeisA160324.conjecture1.R2.lean#L79-L84 (via LTS Wiki)
private theorem hexagonal_bound (t : ℕ) : t ^ 2 ≤ hexagonal t := by
  have ht : (t : ℤ) ≤ (t : ℤ) ^ 2 := by
    exact_mod_cast (by simpa [pow_two] using Nat.le_mul_self t : t ≤ t ^ 2)
  have hp := polygonal_identity 6 t
  change 2 * (hexagonal t : ℤ) = 4 * (t : ℤ) * ((t : ℤ) - 1) + 2 * (t : ℤ) at hp
  exact_mod_cast (show (t : ℤ) ^ 2 ≤ (hexagonal t : ℤ) by nlinarith)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/OeisA160324.conjecture1.R2.lean#L86-L116 (via LTS Wiki)
private theorem of_quadrant {n : ℕ} {x y z : ℤ}
    (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hf : 24 * x ^ 2 + (6 * y - 1) ^ 2 + 3 * (4 * z - 1) ^ 2 = 24 * (n : ℤ) + 4) :
    0 < a n := by
  let X := x.natAbs
  let Y := y.toNat
  let Z := z.toNat
  have hY : (Y : ℤ) = y := Int.toNat_of_nonneg hy
  have hZ : (Z : ℤ) = z := Int.toNat_of_nonneg hz
  have hX : (X : ℤ) ^ 2 = x ^ 2 := by
    change ((x.natAbs : ℕ) : ℤ) ^ 2 = x ^ 2
    rw [Int.natCast_natAbs, sq_abs]
  have hp := polygonal_identity 5 Y
  have hh := polygonal_identity 6 Z
  change 2 * (OeisA160324.pentagonal Y : ℤ) = 3 * (Y : ℤ) * ((Y : ℤ) - 1) + 2 * (Y : ℤ) at hp
  change 2 * (hexagonal Z : ℤ) = 4 * (Z : ℤ) * ((Z : ℤ) - 1) + 2 * (Z : ℤ) at hh
  rw [hY] at hp
  rw [hZ] at hh
  have hval : X ^ 2 + OeisA160324.pentagonal Y + hexagonal Z = n := by
    exact_mod_cast (show (X : ℤ) ^ 2 + (OeisA160324.pentagonal Y : ℤ) + (hexagonal Z : ℤ) = (n : ℤ) by
      rw [hX]
      nlinarith only [hf, hp, hh])
  have hxle : X ≤ n.sqrt := Nat.le_sqrt'.mpr (by omega)
  have hyle : Y ≤ n.sqrt := Nat.le_sqrt'.mpr ((pentagonal_bound Y).trans (by omega))
  have hzle : Z ≤ n.sqrt := Nat.le_sqrt'.mpr ((hexagonal_bound Z).trans (by omega))
  unfold a
  dsimp only
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨X, Finset.mem_range.mpr (by omega), ?_⟩
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨Y, Finset.mem_range.mpr (by omega), ?_⟩
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨Z, Finset.mem_range.mpr (by omega), ?_⟩
  simp [hval]


/-- Pigeonhole in a square modulo d. A nonzero difference vector
has norm at most 3d, and all three multiples lead to norm d. -/
theorem norm_of_root {d : ℕ} (hd : 0 < d) (r : ZMod d) (hr : r^2 = -2) :
    ∃ a b : ℤ, a^2 + 2*b^2 = (d:ℤ) := by
  let _ : NeZero d := ⟨hd.ne'⟩
  let P := Fin (d.sqrt+1) × Fin (d.sqrt+1)
  let f (z : P) := (z.1.val:ZMod d) + r * z.2.val
  have more : Fintype.card (ZMod d) < Fintype.card P := by
    rw [ZMod.card]
    simpa [P] using Nat.lt_succ_sqrt d
  obtain ⟨s,t,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f more
  let x := (s.1.val:ℤ)-t.1.val
  let y := (s.2.val:ℤ)-t.2.val
  have small (i j : Fin (d.sqrt+1)) : ((i.val:ℤ)-j.val)^2 ≤ (d:ℤ) := by
    have le : |(i.val:ℤ)-j.val| ≤ d.sqrt := abs_le.mpr ⟨by omega,by omega⟩
    rw [← sq_abs]
    have h : (d.sqrt:ℤ)^2 ≤ (d:ℤ) := by exact_mod_cast (Nat.le_sqrt'.mp (le_refl d.sqrt))
    exact (pow_le_pow_left₀ (abs_nonneg _) le 2).trans h
  have sx : x^2 ≤ d := small _ _
  have sy : y^2 ≤ d := small _ _
  have nz : 0 < x^2 + 2*y^2 := by
    by_contra! h
    have hx : x = 0 := by nlinarith [sq_nonneg y]
    have hy : y = 0 := by nlinarith [sq_nonneg x]
    unfold x at hx
    unfold y at hy
    exact ne (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  have div : (d:ℤ) ∣ x^2 + 2*y^2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mp
    have rel : (x:ZMod d) = -r*(y:ZMod d) := by
      unfold x y
      push_cast
      unfold f at eq
      linear_combination eq
    push_cast
    rw [rel,mul_pow,neg_sq,hr]
    ring
  obtain ⟨k,hk⟩ := div
  have h0 : 0 < (d:ℤ) := by exact_mod_cast hd
  have low : 1 ≤ k := by
    by_contra! bad
    nlinarith [mul_nonpos_of_nonneg_of_nonpos h0.le (show k ≤ 0 by omega)]
  have up : k ≤ 3 := by nlinarith
  interval_cases k
  · exact ⟨x,y,by linarith⟩
  · have ev : (2:ℤ) ∣ x^2 := ⟨d-y^2,by linarith⟩
    obtain ⟨a,ha⟩ := Int.prime_two.dvd_of_dvd_pow ev
    rw [ha] at hk
    exact ⟨y,a,by nlinarith⟩
  · exact ⟨x,0,by nlinarith⟩

private lemma odd_square (u : ℤ) (odd : u%2 = 1) : u^2%8 = 1 := by
  rw [sq,Int.mul_emod]
  have h : u%8=1 ∨ u%8=3 ∨ u%8=5 ∨ u%8=7 := by omega
  rcases h with e|e|e|e <;> rw [e] <;> decide

private lemma to_slice {n : ℕ} {u : ℤ} (mod : u%6=5)
    (cert : ∃ (g : ℤ) (d : ℕ), 0 < d ∧
        4*(6*(n:ℤ)+1)-u^2 = 27*g^2*d ∧ ∃ r : ZMod d, r^2 = -2) :
    ∃ a b : ℤ, 0 < a ∧ a%2=1 ∧ 4*(6*(n:ℤ)+1) = u^2+27*(a^2+8*b^2) := by
  obtain ⟨g,d,hd,eq,r,hr⟩ := cert
  obtain ⟨i,j,h⟩ := norm_of_root hd r hr
  let x := g*i
  let y := g*j
  have rep : 4*(6*(n:ℤ)+1) = u^2 + 27*(x^2+2*y^2) := by
    rw [← h] at eq
    unfold x y
    linear_combination eq
  have h8 := odd_square u (by omega)
  have odd : x%2=1 := by
    by_contra! bad
    obtain ⟨z,hz⟩ := (show (2:ℤ) ∣ x by omega)
    rw [hz] at rep
    ring_nf at rep
    omega
  have x8 := odd_square x odd
  have even : y%2=0 := by
    by_contra! bad
    have := odd_square y (by omega)
    omega
  obtain ⟨z,hz⟩ := (show (2:ℤ) ∣ y by omega)
  refine ⟨|x|,z,abs_pos.mpr (by omega),?_,?_⟩
  · rcases le_total 0 x with pos|neg
    · rwa [abs_of_nonneg pos]
    rw [abs_of_nonpos neg]; omega
  rw [sq_abs]
  rw [hz] at rep
  nlinarith

private theorem decode {n : ℕ} {u v x : ℤ} (um : u%6=5) (vm : v%4=3)
    (ul : -1 ≤ u) (vl : -1 ≤ v) (eq : 4*(6*(n:ℤ)+1) = u^2+3*(v^2+8*x^2)) :
    0 < a n := by
  let y := (u+1)/6
  let z := (v+1)/4
  apply of_quadrant (x:=x) (y:=y) (z:=z) (by unfold y;omega) (by unfold z;omega)
  rw [show 6*y-1=u by unfold y;omega,show 4*z-1=v by unfold z;omega]
  linarith

/-- All four odd residues occur among signed coordinates of two
representations of nine times the binary norm. -/
private lemma select_odd {u a : ℤ} (hu : u%6=5) (ha : a%2=1) (b : ℤ) :
    ∃ v x : ℤ, (-u-v)%8=6 ∧ v^2+8*x^2=9*(a^2+8*b^2) := by
  have split : (-u-3*a)%8=6 ∨ (-u-(-3*a))%8=6 ∨
      (-u-(a+8*b))%8=6 ∨ (-u-(-(a+8*b)))%8=6 := by
    have ax : a%8=1 ∨ a%8=3 ∨ a%8=5 ∨ a%8=7 := by omega
    have ux : u%8=1 ∨ u%8=3 ∨ u%8=5 ∨ u%8=7 := by omega
    rcases ax with h|h|h|h <;> rcases ux with g|g|g|g <;> omega
  rcases split with h|h|h|h
  · exact ⟨3*a,3*b,h,by ring⟩
  · exact ⟨-3*a,3*b,h,by ring⟩
  · exact ⟨a+8*b,a-b,h,by ring⟩
  exact ⟨-(a+8*b),a-b,h,by ring⟩

/-- Integral version of the level-27 cap argument in Theorem 2.2
of iLvoznyi, Zenodo 24763614. Negative u may also be used. -/
theorem cap {n : ℕ} {u a₀ b : ℤ} (hu : u%6=5) (pos : 0 < a₀) (odd : a₀%2=1)
    (eq : 4*(6*(n:ℤ)+1) = u^2+27*(a₀^2+8*b^2))
    (ok : -1 ≤ u ∨ 3*(6*(n:ℤ)+1) < u^2) : 0 < a n := by
  by_cases up : -1 ≤ u
  · by_cases h : a₀%4=1
    · exact decode (v:=3*a₀) (x:=3*b) hu (by omega) up (by omega) (by nlinarith)
    by_cases h' : 0 ≤ b
    · exact decode (v:=a₀+8*b) (x:=a₀-b) hu (by omega) up (by omega) (by nlinarith)
    exact decode (v:=a₀-8*b) (x:=a₀+b) hu (by omega) up (by omega) (by nlinarith)
  have bd := ok.resolve_left up
  obtain ⟨v,x,hv,hx⟩ := select_odd hu odd b
  have lt : (3*v)^2 < (-u)^2 := by nlinarith [sq_nonneg x]
  have range := abs_lt.mp (show |3*v| < -u by
    rw [← abs_of_pos (by omega : 0 < -u)]
    exact sq_lt_sq.mp lt)
  let U := (-u+3*v)/2
  let V := (-u-v)/2
  have eU : 2*U = -u+3*v := by unfold U; omega
  have eV : 2*V = -u-v := by unfold V; omega
  apply decode (u:=U) (v:=V) (x:=x) (by omega) (by omega) (by omega) (by omega)
  have sqU := congrArg (fun z : ℤ => z^2) eU
  have sqV := congrArg (fun z : ℤ => z^2) eV
  nlinarith

private lemma root_certificate (a b : ℕ) (ha : 0 < a) :
    ∃ g d : ℕ, 0 < d ∧ a^2+2*b^2=g^2*d ∧ ∃ r : ZMod d, r^2 = -2 := by
  let g := a.gcd b
  let x := a/g
  let y := b/g
  let d := x^2+2*y^2
  have gp : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have cop : x.Coprime y := Nat.coprime_div_gcd_div_gcd gp
  have au : x*g = a := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have bu : y*g = b := Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
  have xp : 0 < x := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,zero_mul] at au
    omega
  have dp : 0 < d := by unfold d; positivity
  have norm : a^2+2*b^2 = g^2*d := by
    calc
      _ = (x*g)^2+2*(y*g)^2 := by rw [au,bu]
      _ = _ := by unfold d; ring
  have hc : y.Coprime d := by
    rw [show d = x^2+(2*y)*y by unfold d;ring, Nat.coprime_add_mul_right_right]
    exact cop.symm.pow_right 2
  have unit := (ZMod.isUnit_iff_coprime y d).mpr hc
  obtain ⟨v,hv⟩ := unit
  let r := (↑v⁻¹:ZMod d) * x
  have eq : (y:ZMod d)*r = x := by
    unfold r
    rw [← mul_assoc,← hv,Units.mul_inv,one_mul]
  have zero : (x:ZMod d)^2 + 2*(y:ZMod d)^2 = 0 := by
    have e : ((x^2+2*y^2:ℕ):ZMod d) = 0 := ZMod.natCast_self d
    simpa only [Nat.cast_add,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat] using e
  refine ⟨g,d,dp,norm,r,?_⟩
  apply (v.isUnit.pow 2).mul_right_inj.mp
  rw [hv,← mul_pow,eq]
  linear_combination zero

/-- The arithmetic filter is exact for each distinct u-coordinate
on the level-27 slice. Signs of a and b are unrestricted. -/
theorem coordinate_iff {n : ℕ} {u : ℤ} (mod : u%6=5) :
    (∃ (g : ℤ) (d : ℕ), 0 < d ∧
        4*(6*(n:ℤ)+1)-u^2 = 27*g^2*d ∧ ∃ r : ZMod d, r^2 = -2) ↔
    ∃ a b : ℤ, 0 < a ∧ a%2=1 ∧ 4*(6*(n:ℤ)+1) = u^2+27*(a^2+8*b^2) := by
  refine ⟨to_slice mod,?_⟩
  rintro ⟨a,b,ha,_,eq⟩
  obtain ⟨g,d,hd,hn,h⟩ := root_certificate a.natAbs (2*b).natAbs (by omega)
  have he : a^2+2*(2*b)^2=(g:ℤ)^2*d := by
    have e := congrArg (fun w : ℕ => (w:ℤ)) hn
    push_cast [Int.natCast_natAbs,sq_abs] at e
    simpa only [Int.natCast_natAbs,sq_abs] using e
  exact ⟨g,d,hd,by nlinarith,h⟩

/-- An unweighted test on distinct signed first coordinates.
If all coordinates miss both caps, the square of the second sum
is bounded by the square of the first sum times 3M. -/
theorem positive_moment {n : ℕ} (W : Finset ℤ) (ne : W.Nonempty)
    (support : ∀ u ∈ W, u%6 = 5 ∧ ∃ (g : ℤ) (d : ℕ), 0 < d ∧
        4*(6*(n:ℤ)+1)-u^2 = 27*g^2*d ∧ ∃ r : ZMod d, r^2 = -2)
    (h : (∑ u ∈ W, u) < 0 →
      3*(6*(n:ℤ)+1)*(∑ u ∈ W, u)^2 < (∑ u ∈ W, u^2)^2) :
    0 < a n := by
  by_contra fail
  have dark (u : ℤ) (hu : u ∈ W) : u < -1 ∧ u^2 ≤ 3*(6*(n:ℤ)+1) := by
    obtain ⟨mod,cert⟩ := support u hu
    obtain ⟨i,j,hi,odd,eq⟩ := to_slice mod cert
    have no : ¬ (-1 ≤ u ∨ 3*(6*(n:ℤ)+1) < u^2) := fun ok => fail (cap mod hi odd eq ok)
    omega
  let w := W.min' ne
  have mem : w ∈ W := min'_mem W ne
  have neg := sum_neg' (s := W) (f := fun u => u) (fun u hu => by
      have := (dark u hu).1; omega) ⟨w,mem,by have := (dark w mem).1; omega⟩
  have bound : (∑ u ∈ W, u^2) ≤ w * ∑ u ∈ W, u := by
    rw [mul_sum]
    apply sum_le_sum
    intro u hu
    rw [sq]
    exact mul_le_mul_of_nonpos_right (min'_le W u hu) (by have := (dark u hu).1; omega)
  have nn := sum_nonneg (s := W) (fun u _ => sq_nonneg u)
  have both := pow_le_pow_left₀ nn bound 2
  rw [mul_pow] at both
  exact (h neg).not_ge (both.trans (mul_le_mul_of_nonneg_right (dark w mem).2 (sq_nonneg _)))

/-- The arithmetic support is nonempty, with no restriction on the
sign of u. The square factor g and the root can vary with u. -/
def H1 : Prop :=
  ∀ n : ℕ, 1000000 < n →
    let L : ℤ := Nat.sqrt (24*n+4)
    ∃ u ∈ Icc (-L) L, u%6 = 5 ∧ ∃ (g : ℤ) (d : ℕ), 0 < d ∧
      4*(6*(n:ℤ)+1)-u^2 = 27*g^2*d ∧ ∃ r : ZMod d, r^2 = -2

/-- A one-sided integral inequality on distinct coordinates. Each
coordinate is counted just once, however many norm decompositions it
has. For a nonnegative coordinate sum this condition is automatic. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000000 < n →
    let L : ℤ := Nat.sqrt (24*n+4)
    let W := (Icc (-L) L).filter fun u => u%6 = 5 ∧ ∃ (g : ℤ) (d : ℕ), 0 < d ∧
      4*(6*(n:ℤ)+1)-u^2 = 27*g^2*d ∧ ∃ r : ZMod d, r^2 = -2
    (∑ u ∈ W, u) < 0 → 3*(6*(n:ℤ)+1)*(∑ u ∈ W, u)^2 < (∑ u ∈ W, u^2)^2

theorem main : H1 → H2 → OMA.R_OeisA160324_conjecture1_R1.H2 := by
  intro hit moment n hn
  let L : ℤ := Nat.sqrt (24*n+4)
  let W := (Icc (-L) L).filter fun u => u%6 = 5 ∧ ∃ (g : ℤ) (d : ℕ), 0 < d ∧
      4*(6*(n:ℤ)+1)-u^2 = 27*g^2*d ∧ ∃ r : ZMod d, r^2 = -2
  obtain ⟨u,mem,ok⟩ := hit n hn
  have ne : W.Nonempty := ⟨u,mem_filter.mpr ⟨mem,ok⟩⟩
  exact positive_moment W ne (fun _ hu => (mem_filter.mp hu).2) (moment n hn)

end OMA.R_OeisA160324_conjecture1_R1_H2_R2
